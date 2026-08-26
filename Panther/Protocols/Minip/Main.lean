import Panther.Protocols.Minip.Tester

open Panther.Nct Panther.Nct.Runtime Std.Net

namespace Minip.Cli

/-- One run's command-line configuration: `server`/`client` come from the required flags, every
other field from an optional flag or its default. -/
structure Args where
  /-- The peer the tester talks to. -/
  server : SocketAddressV4
  /-- The address the tester's socket binds to (port `0` for an ephemeral port). -/
  client : SocketAddressV4
  /-- Seeds both the scheduler/sampler PRNG and every solver session. -/
  seed : Nat := 0
  /-- How many events end the run. -/
  iterations : Nat := 100
  /-- The run's deadline, in milliseconds since the socket bound. -/
  timeoutMs : Nat := 120000
  /-- Where `tester.log`, `trace.json` and `metrics.json` land. -/
  logDir : System.FilePath := "."
  /-- Per-solver-query cap in milliseconds; `0` leaves the solver uncapped. -/
  queryTimeoutMs : Nat := 0
  /-- Print every `tester.log` line as it is logged; `--quiet` turns this off. -/
  echo : Bool := true

/-- The CLI's usage line, printed on `--help` and alongside every argument error. -/
def usage : String :=
  "usage: panther_veil_minip --server A.B.C.D:PORT --client A.B.C.D:PORT [--seed N] \
   [--iterations N] [--timeout-ms N] [--log-dir PATH] [--query-timeout-ms N] [--quiet]"

/-- Parses `A.B.C.D:PORT` into a socket address, rejecting anything but four octets ≤ 255 and a
port ≤ 65535. -/
def parseAddr (s : String) : Except String SocketAddressV4 := do
  let [host, port] := s.splitOn ":" | throw s!"expected A.B.C.D:PORT, got `{s}`"
  let octets := (host.splitOn ".").map String.toNat?
  let [some a, some b, some c, some d] := octets | throw s!"bad IPv4 address `{host}`"
  if a > 255 || b > 255 || c > 255 || d > 255 then throw s!"octet out of range in `{host}`"
  let some p := port.toNat? | throw s!"bad port `{port}`"
  if p > 65535 then throw s!"port out of range `{port}`"
  return { addr := IPv4Addr.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8, port := p.toUInt16 }

/-- Parses the process argument list into `Args`: `--server`/`--client` are required, every other
flag has the default `Args` carries, and `--quiet` is the one flag that takes no value. -/
def parseArgs (args : List String) : Except String Args := do
  let mut server : Option SocketAddressV4 := none
  let mut client : Option SocketAddressV4 := none
  let mut seed := 0; let mut iterations := 100; let mut timeoutMs := 120000
  let mut logDir : System.FilePath := "."; let mut queryTimeoutMs := 0; let mut echo := true
  let mut rest := args
  repeat
    match rest with
    | [] => break
    | "--quiet" :: r => echo := false; rest := r
    | flag :: v :: r =>
      match flag with
      | "--server" => server := some (← parseAddr v)
      | "--client" => client := some (← parseAddr v)
      | "--seed" => seed ← nat flag v
      | "--iterations" => iterations ← nat flag v
      | "--timeout-ms" => timeoutMs ← nat flag v
      | "--query-timeout-ms" => queryTimeoutMs ← nat flag v
      | "--log-dir" => logDir := v
      | _ => throw s!"unknown option `{flag}`"
      rest := r
    | [flag] => throw s!"option `{flag}` needs a value"
  let some server' := server | throw "--server is required"
  let some client' := client | throw "--client is required"
  return { server := server', client := client', seed, iterations, timeoutMs, logDir,
           queryTimeoutMs, echo }
where
  /-- Parses `v` as a `Nat`, naming `flag` in the error so a bad number points at the option it
  broke. -/
  nat (flag v : String) : Except String Nat :=
    match v.toNat? with | some n => .ok n | none => .error s!"`{flag}` expects a number, got `{v}`"

/-- Runs the tester with `a`'s configuration, writes its artifacts, and returns the process exit
code `Verdict.exitCode` gives the run's verdict. -/
def run (a : Args) : IO UInt32 := do
  let out ← Minip.Tester.run a.client a.server
    { seed := a.seed, iterations := a.iterations, timeoutMs := a.timeoutMs,
      queryTimeoutMs := a.queryTimeoutMs, echo := a.echo }
  out.log.writeArtifacts a.logDir a.seed out.iterationsDone out.verdict out.metrics
  IO.println s!"verdict {out.verdict.tag} {out.verdict.reason} iterations {out.iterationsDone}"
  return out.verdict.exitCode

end Minip.Cli

/-- The `panther_veil_minip` entry point (D22): `--help` prints usage and exits 0; a parse error
prints it and the usage to stderr and exits 2; a run that throws past `Minip.Cli.run` is a tester
bug, not an uncaught exception, so it is caught, reported, best-effort logged, and exits 2. -/
def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then IO.println Minip.Cli.usage; return 0
  match Minip.Cli.parseArgs args with
  | .error e => IO.eprintln s!"{e}\n{Minip.Cli.usage}"; return 2
  | .ok a =>
    try Minip.Cli.run a
    catch e =>
      IO.eprintln s!"tester bug: {e}"
      let log ← Panther.Nct.Trace.RunLog.start
      try log.writeArtifacts a.logDir a.seed 0 (.testerBug (toString e)) (Lean.Json.mkObj [])
      catch _ => pure ()
      return (2 : UInt32)
