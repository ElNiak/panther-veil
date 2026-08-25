import Panther.Protocols.Minip.Serdes
import Plausible

open Panther.Nct.Serdes

/-!
The M4b gate (task T4.3): the minip wire codec, pinned on golden vectors and on a round-trip
property.

The frame is the packed struct of the IUT's `miniP.h`: `type1:u8` (`0x01` ping, `0x02` pong), four
data bytes, `type2:u8` (always `0x03`), then eight timestamp bytes — fourteen in all. Both
multi-byte fields are big-endian, which is the order the Ivy tester's `ping_packet` serializer
reads the timestamp in; that convention is kept here.

`Minip.Wire.decode` is total. Every rejection is an `.error` string and never a panic, because the
runtime hands it whatever arrived on the socket rather than a well-formed frame.

The round-trip property is phrased over a `Bool` rather than as `decode w.encode = .ok w`:
`#test`'s `Testable` search needs the proposition to be decidable, and `#synth DecidableEq (Except
String Minip.Wire)` fails — core derives no `DecidableEq` for `Except`. Deriving an orphan one for
a core type from a test module is worse than the rephrasing.
-/

namespace PantherTest.Serdes

/-- `n` in lowercase hex, unpadded. -/
def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- One line naming a `Wire`'s three fields in hex, in the order they sit on the wire. -/
def showWire (w : Minip.Wire) : String :=
  s!"tag {hexByte w.tag} data 0x{hexNat w.data.toNat} ts 0x{hexNat w.ts.toNat}"

/-- `Minip.Wire.decode`'s verdict on `b`, as one line: the fields on success, the message on
failure. `Except` carries no `Repr` instance for `Wire`'s error side, so the two cases are
rendered by hand. -/
def showDecode (b : ByteArray) : String :=
  match Minip.Wire.decode b with
  | .ok w => s!"ok {showWire w}"
  | .error e => s!"error {e}"

/-- The golden ping frame: the ASCII word `ping` as data, a zero timestamp. -/
def goldenPing : ByteArray :=
  ByteArray.mk #[0x01, 0x70, 0x69, 0x6e, 0x67, 0x03, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Wire` a `(is-ping, data, timestamp)` triple stands for. Named so that no guard or property
below has to spell a structure literal across two lines, which the term parser rejects. -/
def wireOf (isPing : Bool) (d : BitVec 32) (t : BitVec 64) : Minip.Wire :=
  { tag := if isPing then Minip.Wire.pingTag else Minip.Wire.pongTag, data := d, ts := t }

/-- The golden pong: all fourteen bytes distinct, so encoding it witnesses the order of both
multi-byte fields — which the brief's zero-timestamp ping cannot. -/
def goldenPong : Minip.Wire := wireOf false 0xdeadbeef 0x0123456789abcdef

/-- `w` survives a wire round trip: `decode` accepts `encode w` and returns it unchanged. -/
def roundTrips (w : Minip.Wire) : Bool :=
  match Minip.Wire.decode w.encode with
  | .ok w' => w' == w
  | .error _ => false

end PantherTest.Serdes

open PantherTest.Serdes

/-!
### Golden vectors

The first is the brief's: a ping carrying `ping`, with a zero timestamp. Its timestamp bytes are
all zero, so it cannot witness the byte order of the 64-bit field; the second vector exists for
that, and pins every one of the fourteen bytes to a distinct value.
-/

/-- info: 01 70 69 6e 67 03 00 00 00 00 00 00 00 00 -/
#guard_msgs in
#eval IO.println (hex (Minip.Wire.encode { tag := 1, data := 0x70696e67, ts := 0 }))

/-- info: 02 de ad be ef 03 01 23 45 67 89 ab cd ef -/
#guard_msgs in
#eval IO.println (hex (Minip.Wire.encode goldenPong))

/-- info: 14 -/
#guard_msgs in
#eval IO.println (Minip.Wire.encode { tag := 1, data := 0, ts := 0 }).size

/-!
### Decoding

The golden frames read back field for field, and each of the three rejections names what it
rejected.
-/

/-- info: ok tag 01 data 0x70696e67 ts 0x0 -/
#guard_msgs in
#eval IO.println (showDecode goldenPing)

/-- info: ok tag 02 data 0xdeadbeef ts 0x123456789abcdef -/
#guard_msgs in
#eval IO.println (showDecode (Minip.Wire.encode goldenPong))

/-- info: error expected 14 bytes, got 5 -/
#guard_msgs in
#eval IO.println (showDecode (ByteArray.mk #[1, 0x70, 0x69, 0x6e, 0x67]))

/-- info: error expected 14 bytes, got 15 -/
#guard_msgs in
#eval IO.println (showDecode (goldenPing.push 0))

/-- info: error expected 14 bytes, got 0 -/
#guard_msgs in
#eval IO.println (showDecode ByteArray.empty)

/-- info: error expected tag 0x01 or 0x02, got 0x07 -/
#guard_msgs in
#eval IO.println (showDecode (goldenPing.set! 0 0x07))

/-- info: error expected type2 0x03, got 0x09 -/
#guard_msgs in
#eval IO.println (showDecode (goldenPing.set! 5 0x09))

/-!
### The generic byte helpers

`Panther.Nct.Serdes` is protocol-agnostic: the getters return `none` rather than panicking when the
read would run past the end, which is what makes `decode` total.
-/

/-- info: 00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f -/
#guard_msgs in
#eval IO.println (hex (putBE64 (putBE64 ByteArray.empty 0x0001020304050607) 0x08090a0b0c0d0e0f))

/-- info: be32@0 some 0x00001234#32; u8@3 34; be32@1 none -/
#guard_msgs in
#eval IO.println <|
  let b := putBE32 ByteArray.empty 0x1234
  s!"be32@0 {repr (getBE32 b 0)}; u8@3 {((getU8 b 3).map hexByte).getD "none"}; " ++
    s!"be32@1 {repr (getBE32 b 1)}"

/-- info: none; none -/
#guard_msgs in
#eval IO.println s!"{repr (getBE64 goldenPing 7)}; {repr (getU8 goldenPing 14)}"

/-!
### The round-trip property

Two `Plausible` runs. The first draws small values, which is what the `Nat` sampler produces; the
second walks a single set bit across all 32 data lanes and all 64 timestamp lanes, so no byte lane
can be dropped, duplicated or swapped without a counter-example. Neither property has a
precondition, so `Testable` cannot report `gaveUp` — its warning would break the guard.
-/

/-- info: Unable to find a counter-example -/
#guard_msgs in
#test ∀ (d t : Nat) (b : Bool),
  roundTrips (wireOf b (BitVec.ofNat 32 d) (BitVec.ofNat 64 t)) = true

/-- info: Unable to find a counter-example -/
#guard_msgs in
#test ∀ (i j : Nat) (b : Bool),
  roundTrips (wireOf b (BitVec.twoPow 32 (i % 32)) (BitVec.twoPow 64 (j % 64))) = true
