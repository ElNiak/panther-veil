import Panther.Nct.Runtime.Udp

open Panther.Nct.Runtime Std.Internal.IO.Async Std.Net

namespace PantherTest.Udp

def loopback (port : UInt16 := 0) : SocketAddressV4 := { addr := IPv4Addr.ofParts 127 0 0 1, port }

end PantherTest.Udp

open PantherTest.Udp

/-- info: received 14 from-sender true within-200ms true stopped true -/
#guard_msgs in
#eval show IO Unit from do
  let a ← Conn.open (loopback 0)
  let b ← Conn.open (loopback 0) (some a.local)
  let ch ← Std.CloseableChannel.new (α := Datagram)
  let receiver ← a.startReceiver ch
  b.send (ByteArray.mk (Array.replicate 14 0x2a))
  let got ← (show Async (Option (Option Datagram)) from do
    let sleep ← Selector.sleep 200
    Selectable.one #[
      Selectable.case ch.recvSelector (fun d => pure (some d)),
      Selectable.case sleep (fun _ => pure none)]).block
  a.stop
  IO.sleep 50
  let stopped ← IO.hasFinished receiver
  match got with
  | some (some d) =>
    IO.println s!"received {d.bytes.size} from-sender {d.src.port == b.local.port} \
      within-200ms {decide (d.tMs < 200)} stopped {stopped}"
  | some none => IO.println "channel closed early"
  | none => IO.println "received nothing in 200 ms"
