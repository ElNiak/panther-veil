import Panther.Nct.Trace
open Lean Panther.Nct.Trace

/-!
The T3.2 gate: a two-event run written to a fresh temporary directory — never inside the
repository — and read back through `Lean.Json.parse`.

The `tester.log` markers are the point of the second line: ruling R4 fixes `>` for a generated
event and `<` for a received one, matching Ivy's `_shared.py:19`
(`PROTOCOL_ACTIVITY_PATTERN = re.compile(r"^[<>]\s", re.MULTILINE)`), so one parser reads the logs
of both testers.

`t_ms` is present but never pinned by value: it is wall-clock.
-/

/--
info: verdict spec_violation; exit_code 1; reason step:30:2; seed 42; iterations 2; events 2
log > step(v=5) | < ack(id=1)
final {"x":true}; metrics {"queries":3}; t_ms true
-/
#guard_msgs in
#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  let log ← RunLog.start
  let log ← log.logGen "step" "v=5" (Json.mkObj [("x", false)])
  let log ← log.logRecv "ack" "id=1" (Json.mkObj [("x", true)])
  log.writeArtifacts dir 42 2 (.specViolation "step:30:2") (Json.mkObj [("queries", (3 : Nat))])
  let traceText ← IO.FS.readFile (dir / "trace.json")
  let metricsText ← IO.FS.readFile (dir / "metrics.json")
  let logLines := (← IO.FS.readFile (dir / "tester.log")).splitOn "\n" |>.filter (· != "")
  IO.FS.removeDirAll dir
  let j ← IO.ofExcept (Json.parse traceText)
  let metrics ← IO.ofExcept (Json.parse metricsText)
  let verdict ← IO.ofExcept (j.getObjValAs? String "verdict")
  let code ← IO.ofExcept (j.getObjValAs? Nat "exit_code")
  let reason ← IO.ofExcept (j.getObjValAs? String "reason")
  let seed ← IO.ofExcept (j.getObjValAs? Nat "seed")
  let iterations ← IO.ofExcept (j.getObjValAs? Nat "iterations_done")
  let events ← IO.ofExcept (j.getObjValAs? (Array Json) "events")
  let finalState ← IO.ofExcept (j.getObjVal? "final_state")
  let timed := events.all fun e => (e.getObjValAs? Nat "t_ms").toOption.isSome
  IO.println <| s!"verdict {verdict}; exit_code {code}; reason {reason}; seed {seed}; " ++
    s!"iterations {iterations}; events {events.size}"
  IO.println <| "log " ++ String.intercalate " | " logLines
  IO.println <| s!"final {finalState.compress}; metrics {metrics.compress}; t_ms {timed}"
