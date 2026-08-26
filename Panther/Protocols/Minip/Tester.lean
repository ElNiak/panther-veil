import Panther.Nct.Runtime.Loop
import Panther.Protocols.Minip.Shim

namespace Minip.Tester

open Panther.Nct Panther.Nct.Runtime Std.Net

/-- The theory for one run: the endpoints as bound/configured, the ASCII word `ping`, a four-byte
request (diary #10, #14). -/
def theoryFor (client server : SocketAddressV4) : Minip.Theory :=
  { client_ep := Shim.epOfSocket client, server_ep := Shim.epOfSocket server,
    ping_word := 0x70696e67, request_len := 4 }

/-- The `replay` argument `Loop.run` needs: decodes `bytes` and turns the frame into the labels a
datagram from `src`, addressed to `clientEp`, replays as. Partially applied over `clientEp` in
`run` below so its type matches `Loop.run`'s `replay`. -/
def replayFor (clientEp : BitVec 48) (now : BitVec 64) (src : SocketAddressV4) (bytes : ByteArray) :
    Except String (List Minip.Label) :=
  (Minip.Wire.decode bytes).map (Shim.replayLabels now (Shim.epOfSocket src) clientEp)

/-- The `outgoing` argument `Loop.run` needs: the wire bytes for `l`, or `none` when `l` never
leaves the process. -/
def outgoing (l : Minip.Label) : Option ByteArray := (Shim.outgoing l).map Minip.Wire.encode

/-- Binds `client`, runs the tester against `server`, stops the receiver. The theory's `client_ep`
is the address actually bound (`Conn.local`), so an ephemeral port works. -/
def run (client server : SocketAddressV4) (cfg : Config) :
    IO (Outcome (Minip.State Minip.FieldConcreteType)) := do
  let conn ← Conn.open client (some server)
  let th := theoryFor conn.local server
  let ch ← Std.CloseableChannel.new
  let _ ← conn.startReceiver ch
  try
    Loop.run Minip.nctModule th conn ch outgoing (replayFor th.client_ep) cfg
  finally
    conn.stop

end Minip.Tester
