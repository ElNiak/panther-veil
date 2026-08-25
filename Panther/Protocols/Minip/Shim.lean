import Std.Net
import Panther.Protocols.Minip.Serdes
import Panther.Protocols.Minip.Spec

/-!
The shim between minip's wire bytes and the spec's labels — the only place where the two
representations meet.

It answers three questions the runtime asks on every packet.

* What is an endpoint? The spec carries `client_ep` / `server_ep` as opaque 48-bit words and never
  looks inside them, so their meaning is fixed here: the four address octets in bits 47..16, most
  significant octet first, then the port in bits 15..0. That is `addr ++ port`, the layout the Ivy
  testers' `ip.endpoint` uses, and the one the committed theory values are written in
  (`0x0a0000014deb` is `10.0.0.1:19947`).
* What did a received frame mean? `replayLabels` turns it into the three labels the spec expects to
  see, in the order its `require`s demand: the frame handler, the timestamp handler, then the
  packet event. All three carry `generating := false` — the tester received them.
* What has to leave the process? `outgoing` answers with the bytes for the one label that is a
  packet, and `none` for the five that are internal to the spec.
-/

namespace Minip.Shim

open Std.Net

/-- Packs a socket address into the 48-bit endpoint the spec's `client_ep` / `server_ep` carry:
the address in bits 47..16, most significant octet first, then the port in bits 15..0. -/
def epOfSocket (sa : SocketAddressV4) : BitVec 48 :=
  let o := sa.addr.octets
  let addr := (o[0].toNat <<< 24) ||| (o[1].toNat <<< 16) ||| (o[2].toNat <<< 8) ||| o[3].toNat
  BitVec.ofNat 32 addr ++ BitVec.ofNat 16 sa.port.toNat

/-- The inverse of `epOfSocket`: splits a 48-bit endpoint back into an address and a port. -/
def socketOfEp (ep : BitVec 48) : SocketAddressV4 :=
  { addr := IPv4Addr.ofParts (UInt8.ofBitVec (ep.extractLsb' 40 8))
      (UInt8.ofBitVec (ep.extractLsb' 32 8)) (UInt8.ofBitVec (ep.extractLsb' 24 8))
      (UInt8.ofBitVec (ep.extractLsb' 16 8)),
    port := UInt16.ofBitVec (ep.extractLsb' 0 16) }

/-- The frame `l` puts on the wire, or `none` when `l` is internal to the spec.

`ping_packet_event` is the spec's one externally visible action; the frame handlers, the client's
send event and `finalize` all move state without producing bytes.
-/
def outgoing : Minip.Label → Option Wire
  | .ping_packet_event _ _ _ _ tag data ts =>
    some { tag := UInt8.ofBitVec tag, data := data, ts := ts }
  | _ => none

/-- The labels a received frame replays as, in the order the spec's `require`s demand.

The frame's data reaches the spec through the tag's own handler first — a `0x01` frame through the
PING handler and a `0x02` frame through the PONG one — then its timestamp through the timestamp
handler, and only then does the packet event ship and clear the queue the first two filled. Every
label carries `generating := false`: these events came off the wire, so the spec's generation-side
`require`s on the payload and the endpoints do not apply to them.

`Wire.decode` admits no `type1` other than `pingTag` and `pongTag`, so the ping branch below is
reached by exactly the ping tag for any frame that came off the wire.

Args:
  now: the arrival timestamp, in milliseconds, for every label's `now_ms`.
  src: the endpoint the frame came from.
  dst: the endpoint it was addressed to.
  w: the decoded frame.
-/
def replayLabels (now : BitVec 64) (src dst : BitVec 48) (w : Wire) : List Minip.Label :=
  let frameHandler :=
    if w.tag == Wire.pongTag then Minip.Label.frame_pong_handle else Minip.Label.frame_ping_handle
  [ frameHandler false now w.data,
    .frame_timestamp_handle false now w.ts,
    .ping_packet_event false now src dst w.tag.toBitVec w.data w.ts ]

end Minip.Shim
