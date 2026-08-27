import PantherTest.FakeServer
import Panther.Protocols.Minip.Tester

namespace PantherTest.Loopback

open Panther.Nct Panther.Nct.Runtime Std.Net PantherTest.FakeServer

/-- Runs the tester against a fake server; renders `tag[:procedure]`. 40 iterations ≈ 10 exchanges
(D28: enough for the double-pong race to resolve); the 8 s deadline bounds the slow case. -/
def runCase (b : Behaviour) (seed : Nat := 1) : IO String := do
  let server ← start b
  let out ← try
      Minip.Tester.run { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 } server.addr
        { seed, iterations := 40, timeoutMs := 8000 }
    finally server.stop
  let site := match out.verdict with
    | .specViolation a => ":" ++ (a.splitOn ":").headD "?"
    | .testerBug m => ":" ++ m
    | _ => ""
  return out.verdict.tag ++ site

end PantherTest.Loopback

open PantherTest.Loopback PantherTest.FakeServer

/--
info: functional pass
pongAsPing spec_violation:frame_ping_handle
truncated13 malformed_wire
noTimestamp5 malformed_wire
doublePong spec_violation:frame_pong_handle
unsolicitedAfterFirst spec_violation:frame_pong_handle
garbageByte pass
slow3500 spec_violation:frame_pong_handle
-/
#guard_msgs in
#eval show IO Unit from do
  let cases : List (String × Behaviour) :=
    [ ("functional", .functional 50), ("pongAsPing", .pongAsPing), ("truncated13", .truncated13)
    , ("noTimestamp5", .noTimestamp5), ("doublePong", .doublePong)
    , ("unsolicitedAfterFirst", .unsolicitedAfterFirst), ("garbageByte", .garbageByte)
    , ("slow3500", .functional 3500) ]
  for (name, b) in cases do
    IO.println s!"{name} {← runCase b}"
