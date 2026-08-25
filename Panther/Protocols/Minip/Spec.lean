import Veil
import Panther.Nct.Instances
import Panther.Nct.Elab.GenTester

/-!
The Veil port of the minip client-tester specification, from the Ivy sources under
`panther_ivy/protocol-testing/minip/minip_stack/`. Each action carries the Ivy file and line range
it was ported from; `docs/panther/port-diary.md` records every construct that did not port
one-to-one.

Every exported action leads with `(generating : Bool) (now_ms : BitVec 64)` (plan decision D17):
`generating` distinguishes the tester's own generated events from received ones, as Ivy's
`_generating` does, and `now_ms` replaces Ivy's `time_api.c_timer` reads, which are host calls with
no Veil counterpart. The clock is breakpoint-relative: `last_bp_ms` holds the timestamp of the last
event, so `current_time` reproduces Ivy's `now_millis_last_bp`.

The linter suppression is file-wide, not scoped: `set_option linter.unusedVariables false in`
immediately before a `veil module` action silently drops the action from the module registry.
See `docs/panther/port-diary.md` entry #15.
-/

set_option linter.unusedVariables false

veil module Minip

immutable individual client_ep : BitVec 48
immutable individual server_ep : BitVec 48
immutable individual ping_word : BitVec 32
immutable individual request_len : BitVec 16

individual ping_frame_pending : Bool
individual timestamp_frame_pending : Bool
individual queued_data_present : Bool
individual queued_tag : BitVec 8
individual queued_data : BitVec 32
individual queued_ts_present : Bool
individual queued_ts_time : BitVec 64
individual last_bp_ms : BitVec 64
individual current_time : BitVec 64
individual estimated_latency : BitVec 64
individual ping_length : BitVec 16
individual ping_packet_end : BitVec 16
individual ping_packet_finished : Bool
individual ping_data : BitVec 32

#gen_state

after_init {
  ping_frame_pending := false
  timestamp_frame_pending := false
  queued_data_present := false
  queued_tag := (0 : BitVec 8)
  queued_data := (0 : BitVec 32)
  queued_ts_present := false
  queued_ts_time := (0 : BitVec 64)
  last_bp_ms := (0 : BitVec 64)
  current_time := (0 : BitVec 64)
  estimated_latency := (0 : BitVec 64)
  ping_length := (0 : BitVec 16)
  ping_packet_end := (0 : BitVec 16)
  ping_packet_finished := false
  ping_data := ping_word
}

-- ping_frame.ivy:68-80 (around frame.ping.handle); `f.data.end = 4` is structural for BitVec 32
action frame_ping_handle (generating : Bool) (now_ms : BitVec 64) (data : BitVec 32) {
  current_time := now_ms - last_bp_ms
  last_bp_ms := now_ms
  if generating then
    require data = ping_data
  require ¬ ping_frame_pending
  ping_frame_pending := true
  timestamp_frame_pending := true
  queued_data_present := true
  queued_tag := (0x01 : BitVec 8)
  queued_data := data
}

-- ping_frame.ivy:90-105 (around frame.pong.handle)
action frame_pong_handle (generating : Bool) (now_ms : BitVec 64) (data : BitVec 32) {
  if generating then
    require data = ping_data
  else
    current_time := now_ms - last_bp_ms
    last_bp_ms := now_ms
    require current_time < 3000
  require ping_frame_pending
  ping_frame_pending := false
  timestamp_frame_pending := true
  queued_data_present := true
  queued_tag := (0x02 : BitVec 8)
  queued_data := data
}

-- ping_frame.ivy:115-126 (around frame.timestamp.handle); Ivy's `f.time := now` when generating is
-- a write to the frame the generator is building, i.e. `require time = now_ms` on the parameter
action frame_timestamp_handle (generating : Bool) (now_ms : BitVec 64) (time : BitVec 64) {
  if generating then
    require time = now_ms
  else
    estimated_latency := now_ms - time
  require timestamp_frame_pending
  timestamp_frame_pending := false
  queued_ts_present := true
  queued_ts_time := time
}

-- prefixes in Ivy order: around ping_packet_event (ping_packet.ivy:31-40), then
-- before ping_packet_event (ivy_ping_client_behavior.ivy:51-56); the suffix clears the queue
action ping_packet_event (generating : Bool) (now_ms : BitVec 64) (src dst : BitVec 48)
    (tag : BitVec 8) (data : BitVec 32) (ts_time : BitVec 64) {
  require queued_data_present ∧ queued_ts_present
  require tag = queued_tag ∧ data = queued_data ∧ ts_time = queued_ts_time
  if generating then
    require src = client_ep
    require dst = server_ep
  queued_data_present := false
  queued_ts_present := false
}

-- ivy_ping_client_behavior.ivy:61-75 followed by `after app_send_event`
-- (ping_application.ivy:17-37), with `ping_data` a constant word rather than a growing stream
action client_send_event (generating : Bool) (now_ms : BitVec 64) (src dst : BitVec 48)
    (end_ : BitVec 16) {
  require src = client_ep
  require dst = server_ep
  require ping_length = ping_packet_end
  require ping_length < end_ ∧ end_ ≤ request_len
  require ¬ (end_ > ping_packet_end ∧ ping_packet_finished)
  ping_packet_end := end_
  ping_packet_finished := true
}

-- ping_endpoint.ivy:47-63 (the behavior loop's tail): no residual state in the scalar port
action finalize (generating : Bool) (now_ms : BitVec 64) { pure () }

invariant [queue_tags] queued_data_present → (queued_tag = 0x01 ∨ queued_tag = 0x02)

#gen_spec

-- Ruling R30 (2026-08-25): the plan's `sat trace [ping_exchange]` vacuity check is dropped here.
-- Upstream Veil's `sat trace` tactic (`veil_bmc`) cannot destruct `BitVec` state fields — see
-- `docs/panther/port-diary.md` entry #17 for the mechanism. The vacuity evidence moves to T4.2's
-- executable 3-step exchange test instead.

-- The Ivy export list is four actions, 1:1: `frame.ping.handle`, `frame.timestamp.handle`,
-- `ping_packet_event` and the client's `app_send_event` leg. `frame_pong_handle` is replay-only
-- (the server sends pongs, the tester never generates one) and `finalize` has nothing to sample.
--
-- Only two of the four are listed. `#gen_tester` REJECTS the other two, verbatim:
--   #gen_tester: template for `ping_packet_event` declares `th.client_ep`, which is neither a
--     state field nor a parameter of the action
--   #gen_tester: template for `client_send_event` declares `th.request_len`, which is neither a
--     state field nor a parameter of the action
-- Both actions guard on theory immutables (`client_ep`/`server_ep`/`request_len`), so their
-- enabledness formula names `th.<f>`, and `Panther/Nct/Elab/GenTester.lean` tracks only the
-- `st.`-prefixed mutables. This is a gap in `#gen_tester`, not in the spec: the list is NOT
-- reduced to make the spec pass. See `docs/panther/port-diary.md` entry #19; awaiting a ruling.
#gen_tester [frame_ping_handle, frame_timestamp_handle]

end Minip
