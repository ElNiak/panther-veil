import Std.Internal.Async.UDP
import Std.Internal.Async.Select
import Std.Internal.Async.Timer
import Std.Sync.Channel

/-!
# UDP runtime wrapper

The only module that touches `Std.Internal.IO.Async` (D9). One socket per tester; the receiver runs
on a dedicated thread and hands timestamped datagrams to the main loop through a
`Std.CloseableChannel` (AR-12, D19). Clock: milliseconds since `Conn.open` (diary #20).
-/

namespace Panther.Nct.Runtime

open Std.Internal.IO.Async
open Std.Net

/-- One datagram as the receiver hands it to the main loop. -/
structure Datagram where
  /-- The payload as it came off the wire. -/
  bytes : ByteArray
  /-- Who sent it. -/
  src : SocketAddressV4
  /-- Milliseconds since `Conn.open`, read by the receiver once it holds the datagram — after
  the stop-flag check, so a fraction of a millisecond after the datagram actually arrived. -/
  tMs : Nat

/-- A bound UDP socket, its run-relative clock and its stop flag. -/
structure Conn where
  /-- The bound socket; only this module touches it. -/
  sock : UDP.Socket
  -- `local` is a Lean keyword, so the field is declared escaped; it is `Conn.local` in the
  -- environment. Reading it is unescaped (`c.local`); writing it in structure-instance or `with`
  -- notation needs the escape again (`{ c with «local» := a }`).
  /-- The address the socket is actually bound to, ephemeral port resolved. -/
  «local» : SocketAddressV4
  /-- The default destination of `Conn.send`, when the caller configured one. -/
  peer : Option SocketAddressV4
  /-- `IO.monoMsNow` at `Conn.open`; every `Datagram.tMs` is relative to it. -/
  t0 : Nat
  /-- Set by `Conn.stop`; the receiver reads it after each datagram and returns when it is set. -/
  stopping : IO.Ref Bool

/-- Narrows a socket address to IPv4, which is all the tester speaks. -/
private def v4! : SocketAddress → IO SocketAddressV4
  | .v4 a => pure a
  | .v6 _ => throw <| IO.userError "IPv6 socket address; the tester is IPv4-only"

/-- Binds `bind` (port 0 = ephemeral; `local` reports the actual port). -/
def Conn.open (bind : SocketAddressV4) (peer : Option SocketAddressV4 := none) : IO Conn := do
  let sock ← UDP.Socket.mk
  sock.bind (.v4 bind)
  let bound ← v4! (← sock.getSockName)
  return { sock, «local» := bound, peer, t0 := ← IO.monoMsNow, stopping := ← IO.mkRef false }

/-- Milliseconds since this connection was opened. -/
def Conn.nowMs (c : Conn) : IO Nat := return (← IO.monoMsNow) - c.t0

/-- Sends `b` to `to`, blocking until the datagram is handed to the OS. -/
def Conn.sendTo (c : Conn) (to : SocketAddressV4) (b : ByteArray) : IO Unit :=
  (c.sock.send b (some (.v4 to))).block

/-- Sends `b` to the configured `peer`; fails when there is none. -/
def Conn.send (c : Conn) (b : ByteArray) : IO Unit := do
  let some peer := c.peer | throw <| IO.userError "Conn.send: no peer configured"
  c.sendTo peer b

/-- Where a self-addressed wake-up goes: the bound address, or loopback when bound to `0.0.0.0`. -/
def Conn.selfAddr (c : Conn) : SocketAddressV4 :=
  if c.local.addr.octets.toArray == #[0, 0, 0, 0] then
    { c.local with addr := IPv4Addr.ofParts 127 0 0 1 }
  else c.local

/-- Spawns the receiver on a dedicated thread: blocks in `recv`, timestamps each datagram and pushes
it into `ch`; returns once `stop` has set the flag, closing `ch` on the way out so the consumer sees
`none`. Errors close the channel too.

The flag is checked before the datagram is looked at, so the *first* datagram to arrive after `stop`
is discarded whatever it is: normally the wake-up, but a real peer datagram that wins that race is
the one dropped instead — silently, and the wake-up is then left unread on the abandoned socket. At
most one datagram is lost per `stop`. -/
def Conn.startReceiver (c : Conn) (ch : Std.CloseableChannel Datagram) :
    IO (Task (Except IO.Error Unit)) := do
  let push (d : Datagram) : IO Unit :=
    EIO.toIO (fun _ => IO.userError "receiver: channel closed") (ch.sync.send d)
  let close : IO Unit := EIO.toIO (fun _ => IO.userError "receiver: close failed") ch.sync.close
  let loop : IO Unit := do
    repeat
      let (bytes, from?) ← (c.sock.recv 2048).block
      if ← c.stopping.get then break
      let tMs ← c.nowMs
      match from? with
      | some (.v4 src) => push { bytes, src, tMs }
      | _ => pure ()
  IO.asTask (prio := .dedicated) (do try loop finally close)

/-- Sets the stop flag and wakes the receiver with a one-byte self-addressed datagram. -/
def Conn.stop (c : Conn) : IO Unit := do
  c.stopping.set true
  c.sendTo c.selfAddr (ByteArray.mk #[0])

end Panther.Nct.Runtime
