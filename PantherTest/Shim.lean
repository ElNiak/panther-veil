import Panther.Protocols.Minip.Shim
import PantherTest.MinipTemplates
import PantherTest.Serdes

open Std.Net
open PantherTest.Serdes (hexNat goldenPing)

/-!
The M4b gate (task T4.4): the shim between the wire and the spec's labels.

Three claims, in the order the runtime uses them.

* **Addresses.** The spec's `client_ep` / `server_ep` are opaque 48-bit words; the shim fixes what
  they mean — the four address octets in bits 47..16, most significant octet first, then the port
  in bits 15..0. The theory values `PantherTest/MinipTemplates.lean` already commits to are the
  cross-check: `epOfSocket` must reproduce them from the sockets they stand for, or the two halves
  of the spike disagree about the wire ↔ spec boundary.
* **Replay.** A received frame becomes the three labels the spec expects, tag-dispatched: `0x01`
  goes to the PING handler and `0x02` to the PONG handler (AR-4). All three carry
  `generating := false`, because the tester did not produce them.
* **Outgoing.** Only `ping_packet_event` puts bytes on the wire; every other label is internal to
  the spec, and `outgoing` says so with `none`.

The last section closes the loop: the golden ping frame is decoded, replayed into labels, and the
labels are run through the spec itself, which accepts all three and ends with the queue cleared.
-/

namespace PantherTest.Shim

open Minip.Shim

/-- `sa` in the usual `a.b.c.d:port` form. `Std.Net.IPv4Addr.toString` is `@[extern]` and opaque,
so the octets are rendered numerically instead. -/
def showSocket (sa : SocketAddressV4) : String :=
  let octets := sa.addr.octets.toList.map (fun o => toString o.toNat)
  s!"{String.intercalate "." octets}:{sa.port.toNat}"

/-- The test endpoint: the client side of the minip exchange. -/
def clientSocket : SocketAddressV4 := { addr := IPv4Addr.ofParts 10 0 0 1, port := 4443 }

/-- `ep` as twelve zero-padded hex digits, the width of a minip endpoint, so that the guards below
read the same way the theory values are written. -/
def showEp (ep : BitVec 48) : String :=
  let digits := hexNat ep.toNat
  "0x" ++ String.ofList (List.replicate (12 - digits.length) '0') ++ digits

/-- One line naming a label's constructor and every argument the shim filled in, so the guards pin
the wiring rather than the dispatch alone. -/
def showLabel : Minip.Label → String
  | .frame_ping_handle g now d =>
    s!"frame_ping_handle gen={g} now={now.toNat} data=0x{hexNat d.toNat}"
  | .frame_pong_handle g now d =>
    s!"frame_pong_handle gen={g} now={now.toNat} data=0x{hexNat d.toNat}"
  | .frame_timestamp_handle g now t =>
    s!"frame_timestamp_handle gen={g} now={now.toNat} ts=0x{hexNat t.toNat}"
  | .ping_packet_event g now src dst tag d t =>
    s!"ping_packet_event gen={g} now={now.toNat} src={showEp src} " ++
      s!"dst={showEp dst} tag={tag.toNat} data=0x{hexNat d.toNat} ts=0x{hexNat t.toNat}"
  | .client_send_event g now src dst e =>
    s!"client_send_event gen={g} now={now.toNat} src={showEp src} " ++
      s!"dst={showEp dst} end={e.toNat}"
  | .finalize g now => s!"finalize gen={g} now={now.toNat}"

/-- `Minip.Wire.decode`'s result rendered by `showWire`, or the rejection message. -/
def showWireOpt : Option Minip.Wire → String
  | none => "none"
  | some w => PantherTest.Serdes.showWire w

/-- Replays a whole label list against the spec from `st`, stopping at the first violation. -/
def replayAll (st : Minip.State Minip.FieldConcreteType) :
    List Minip.Label → Except String (Minip.State Minip.FieldConcreteType)
  | [] => .ok st
  | l :: ls => (PantherTest.MinipTemplates.replay l st).bind fun st' => replayAll st' ls

/-- The endpoints of the replayed exchange: a frame arriving from the server at the client. -/
def serverEp : BitVec 48 := PantherTest.MinipTemplates.th.server_ep

/-- See `serverEp`. -/
def clientEp : BitVec 48 := PantherTest.MinipTemplates.th.client_ep

end PantherTest.Shim

open PantherTest.Shim
open Minip.Shim

/-!
### Endpoint encoding

The first guard pins the layout on the brief's endpoint. The next two are the cross-check against
the theory values `PantherTest/MinipTemplates.lean` already commits to: `0x0a0000014deb` is
`10.0.0.1:19947` and `0x0a000002115f` is `10.0.0.2:4447`. A layout inversion — port in the high
bits, or the octets reversed — fails these even though it would round-trip happily.
-/

/-- info: 10.0.0.1:4443 -> 0x0a000001115b#48 -> 10.0.0.1:4443 -/
#guard_msgs in
#eval IO.println <|
  let ep := epOfSocket clientSocket
  s!"{showSocket clientSocket} -> {ep} -> {showSocket (socketOfEp ep)}"

/-- info: client true; server true -/
#guard_msgs in
#eval IO.println <|
  let client := epOfSocket { addr := IPv4Addr.ofParts 10 0 0 1, port := 0x4deb }
  let server := epOfSocket { addr := IPv4Addr.ofParts 10 0 0 2, port := 0x115f }
  s!"client {client == clientEp}; server {server == serverEp}"

/-- info: socket-id true; ep-id true; broadcast 255.255.255.255:65535 -/
#guard_msgs in
#eval IO.println <|
  let broadcast : SocketAddressV4 := { addr := IPv4Addr.ofParts 255 255 255 255, port := 65535 }
  s!"socket-id {socketOfEp (epOfSocket clientSocket) == clientSocket}; " ++
    s!"ep-id {epOfSocket (socketOfEp clientEp) == clientEp}; " ++
    s!"broadcast {showSocket (socketOfEp (epOfSocket broadcast))}"

/-!
### Tag-dispatched replay (AR-4)

A `0x01` frame replays as a PING, a `0x02` frame as a PONG, and nothing else about the three labels
changes. Both lists carry `gen=false`: the tester received these, it did not generate them.
-/

/--
info: frame_ping_handle gen=false now=5 data=0x70696e67
frame_timestamp_handle gen=false now=5 ts=0x0
ping_packet_event gen=false now=5 src=0x0a000002115f dst=0x0a0000014deb tag=1 data=0x70696e67 ts=0x0
-/
#guard_msgs in
#eval IO.println <| String.intercalate "\n" <|
  (replayLabels 5 serverEp clientEp { tag := 1, data := 0x70696e67, ts := 0 }).map showLabel

/--
info: frame_pong_handle gen=false now=5 data=0x70696e67
frame_timestamp_handle gen=false now=5 ts=0x2a
ping_packet_event gen=false now=5 src=0x0a000002115f dst=0x0a0000014deb tag=2 data=0x70696e67 ts=0x2a
-/
#guard_msgs in
#eval IO.println <| String.intercalate "\n" <|
  (replayLabels 5 serverEp clientEp { tag := 2, data := 0x70696e67, ts := 0x2a }).map showLabel

/-!
### Outgoing frames

`ping_packet_event` is the one label that leaves the process. The other five are the spec's own
bookkeeping, and asking for their bytes yields `none`.
-/

/-- info: tag 01 data 0x70696e67 ts 0x2a -/
#guard_msgs in
#eval IO.println <| showWireOpt <|
  outgoing (.ping_packet_event false 5 serverEp clientEp 1 0x70696e67 0x2a)

/-- info: ping none; pong none; ts none; send none; finalize none -/
#guard_msgs in
#eval IO.println <|
  s!"ping {showWireOpt (outgoing (.frame_ping_handle true 5 0x70696e67))}; " ++
    s!"pong {showWireOpt (outgoing (.frame_pong_handle true 5 0x70696e67))}; " ++
    s!"ts {showWireOpt (outgoing (.frame_timestamp_handle true 5 42))}; " ++
    s!"send {showWireOpt (outgoing (.client_send_event true 5 clientEp serverEp 4))}; " ++
    s!"finalize {showWireOpt (outgoing (.finalize true 5))}"

/-- info: round-trip true -/
#guard_msgs in
#eval IO.println <|
  let w : Minip.Wire := { tag := 2, data := 0xdeadbeef, ts := 0x0123456789abcdef }
  let labels := replayLabels 5 serverEp clientEp w
  let back := labels.filterMap outgoing
  s!"round-trip {back == [w]}"

/-!
### The loop, end to end

Fourteen bytes off the wire become three labels, and the spec accepts all three: the ping queues a
frame, the timestamp completes it, and the packet event ships and clears it. Nothing here is
generated, so no endpoint or payload `require` guarded on `generating` is in play — what the run
establishes is that the shim's label order and argument wiring are the ones the spec's `require`s
demand.
-/

/-- info: decoded ok; replayed ok; cleared true -/
#guard_msgs in
#eval IO.println <|
  match Minip.Wire.decode goldenPing with
  | .error e => s!"decoded error {e}"
  | .ok w =>
    match replayAll PantherTest.MinipTemplates.initState (replayLabels 5 serverEp clientEp w) with
    | .error e => s!"decoded ok; replayed {e}"
    | .ok st =>
      s!"decoded ok; replayed ok; cleared {!st.queued_data_present && !st.queued_ts_present}"
