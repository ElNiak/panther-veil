import Lean.Data.Json

/-!
# Trace log, verdicts, and run artifacts

What one tester run leaves behind on disk, and the verdict that decides its exit code.

`tester.log` follows Ivy's line convention so a single parser serves both testers: `> name(args)`
for an event the tester generated, `< name(args)` for one it received (`$IVY/_shared.py:19`,
`PROTOCOL_ACTIVITY_PATTERN = re.compile(r"^[<>]\s", re.MULTILINE)`). `trace.json` carries the same
events with their post-states and timestamps, and `metrics.json` whatever the caller measured.

`RunLog` is plain in-memory state threaded by the caller — no globals — so the main loop owns
its own log, and the artifacts are a pure function of it up to the wall clock.
-/

namespace Panther.Nct.Trace

open Lean (Json toJson)

/-- The tester's verdict on one run. -/
inductive Verdict where
  /-- The run finished without observing a violation. -/
  | pass
  /-- The implementation broke the spec; `assertion` is `NctModule.assertionInfo`'s site string. -/
  | specViolation (assertion : String)
  /-- A received packet did not deserialise; `hex` is the offending bytes. -/
  | malformedWire (hex : String)
  /-- The run hit its deadline with no verdict. -/
  | timeout
  /-- The tester itself failed — a defect in the harness, not in the implementation. -/
  | testerBug (msg : String)
deriving Repr, BEq, Inhabited

/-- The `trace.json` tag for a verdict. -/
def Verdict.tag : Verdict → String
  | .pass => "pass"
  | .specViolation _ => "spec_violation"
  | .malformedWire _ => "malformed_wire"
  | .timeout => "timeout"
  | .testerBug _ => "tester_bug"

/-- The detail a verdict carries, empty for the two that carry none. -/
def Verdict.reason : Verdict → String
  | .pass => ""
  | .specViolation assertion => assertion
  | .malformedWire hex => hex
  | .timeout => ""
  | .testerBug msg => msg

/-- The tester's process exit code: `0` clean, `1` the implementation is at fault, `2` the tester
is at fault, `3` no verdict was reached in time. A caller distinguishing "spec broken" from "tester
broken" reads the code alone; `trace.json` carries the finer tag. -/
def Verdict.exitCode : Verdict → UInt32
  | .pass => 0
  | .specViolation _ => 1
  | .malformedWire _ => 1
  | .timeout => 3
  | .testerBug _ => 2

/-- Which way across the wire an event went. -/
inductive Direction where
  /-- The tester generated and sent it. -/
  | gen
  /-- The tester received it, or a callback delivered it. -/
  | recv
deriving Repr, BEq, Inhabited

/-- The `trace.json` tag for a direction. -/
def Direction.tag : Direction → String
  | .gen => "gen"
  | .recv => "recv"

/-- The `tester.log` line prefix for a direction, per Ivy's `_shared.py:19` convention. -/
def Direction.marker : Direction → String
  | .gen => ">"
  | .recv => "<"

/-- One protocol event: what happened, the state it left behind, and when. -/
structure Event where
  /-- Which way it went. -/
  dir : Direction
  /-- The action's name. -/
  name : String
  /-- The action's arguments, already rendered (`NctModule.labelArgs`). -/
  args : String
  /-- The spec state after the event. -/
  state : Json
  /-- Milliseconds since the run started. -/
  tMs : Nat

/-- The `tester.log` rendering of one event. -/
def Event.logLine (e : Event) : String := s!"{e.dir.marker} {e.name}({e.args})"

/-- The `trace.json` rendering of one event. -/
def Event.json (e : Event) : Json :=
  Json.mkObj [("dir", e.dir.tag), ("name", e.name), ("args", e.args), ("state", e.state),
    ("t_ms", toJson e.tMs)]

/-- The in-memory trace of one run. -/
structure RunLog where
  /-- `IO.monoMsNow` when the run started; every event's `tMs` is relative to it. -/
  startMs : Nat
  /-- The events, oldest first. -/
  events : Array Event := #[]
  /-- The state the run ended in. Each logged event advances it, so a caller that logs its last
  event needs to do nothing; one that ends between events sets it directly. -/
  finalState : Json := Json.mkObj []

/-- A fresh log whose clock starts now. -/
def RunLog.start : IO RunLog := return { startMs := ← IO.monoMsNow }

/-- Appends one event at an explicit timestamp, advancing `finalState`. -/
def RunLog.logAt (log : RunLog) (dir : Direction) (name args : String) (stateJson : Json)
    (tMs : Nat) : RunLog :=
  { log with
    events := log.events.push { dir, name, args, state := stateJson, tMs }
    finalState := stateJson }

/-- Records an event the tester generated, timestamped against the log's start. -/
def RunLog.logGen (log : RunLog) (name args : String) (stateJson : Json) : IO RunLog :=
  return log.logAt .gen name args stateJson ((← IO.monoMsNow) - log.startMs)

/-- Records an event the tester received, timestamped against the log's start. -/
def RunLog.logRecv (log : RunLog) (name args : String) (stateJson : Json) : IO RunLog :=
  return log.logAt .recv name args stateJson ((← IO.monoMsNow) - log.startMs)

/-- The `tester.log` body: one newline-terminated line per event. -/
def RunLog.testerLog (log : RunLog) : String :=
  String.join (log.events.toList.map fun e => e.logLine ++ "\n")

/-- The `trace.json` document for this run. -/
def RunLog.traceJson (log : RunLog) (seed iterationsDone : Nat) (v : Verdict) : Json :=
  Json.mkObj
    [ ("verdict", v.tag)
    , ("exit_code", toJson v.exitCode.toNat)
    , ("reason", v.reason)
    , ("seed", toJson seed)
    , ("iterations_done", toJson iterationsDone)
    , ("events", Json.arr (log.events.map Event.json))
    , ("final_state", log.finalState) ]

/-- Writes `tester.log`, `trace.json`, and `metrics.json` into `dir`, creating it if needed.
`metrics` is passed through untouched: what a run measures is the caller's business. -/
def RunLog.writeArtifacts (log : RunLog) (dir : System.FilePath) (seed iterationsDone : Nat)
    (v : Verdict) (metrics : Json) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "tester.log") log.testerLog
  IO.FS.writeFile (dir / "trace.json") (log.traceJson seed iterationsDone v).pretty
  IO.FS.writeFile (dir / "metrics.json") metrics.pretty

end Panther.Nct.Trace
