import Panther.Nct.Runtime.Udp
import Panther.Protocols.Minip.Serdes

/-!
A minip server on loopback whose misbehaviour is chosen per test (plan §4.4 gate 3, m1–m8 in
process). It answers every well-formed ping; the stop flag plus a self-addressed datagram end its
receive loop the way `Conn.stop` ends the tester's.
-/

namespace PantherTest.FakeServer

open Panther.Nct.Runtime Std.Internal.IO.Async Std.Net

inductive Behaviour where
  | functional (delayMs : Nat)
  | pongAsPing
  | truncated13
  | noTimestamp5
  | doublePong
  | unsolicitedAfterFirst
  | garbageByte

def pong (w : Minip.Wire) (nowMs : Nat) : Minip.Wire :=
  { tag := Minip.Wire.pongTag, data := w.data, ts := BitVec.ofNat 64 nowMs }

/-- The datagrams sent back for one ping, in order, each after its delay (ms). -/
def replies (b : Behaviour) (w : Minip.Wire) (nowMs : Nat) (first : Bool) :
    List (Nat × ByteArray) :=
  let p := (pong w nowMs).encode
  match b with
  | .functional d => [(d, p)]
  | .pongAsPing => [(0, { pong w nowMs with tag := Minip.Wire.pingTag }.encode)]
  | .truncated13 => [(0, p.extract 0 13)]
  | .noTimestamp5 => [(0, p.extract 0 5)]
  | .doublePong => [(0, p), (0, p)]
  | .unsolicitedAfterFirst => if first then [(0, p), (300, p)] else [(0, p)]
  | .garbageByte => [(0, { pong w nowMs with data := w.data ^^^ 0xFFFFFFFF }.encode)]

structure Server where
  conn : Conn
  task : Task (Except IO.Error Unit)

def start (b : Behaviour) : IO Server := do
  let conn ← Conn.open { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 }
  let first ← IO.mkRef true
  let loop : IO Unit := do
    repeat
      let (bytes, from?) ← (conn.sock.recv 64).block
      if ← conn.stopping.get then break
      let some (.v4 src) := from? | continue
      let .ok w := Minip.Wire.decode bytes | continue
      if w.tag != Minip.Wire.pingTag then continue
      let isFirst ← first.modifyGet fun f => (f, false)
      for (delay, reply) in replies b w (← conn.nowMs) isFirst do
        if delay > 0 then IO.sleep delay.toUInt32
        conn.sendTo src reply
  let task ← IO.asTask (prio := .dedicated) loop
  return { conn, task }

def Server.addr (s : Server) : SocketAddressV4 := s.conn.local
def Server.stop (s : Server) : IO Unit := s.conn.stop

end PantherTest.FakeServer
