import Panther.Nct.Serdes

/-!
The minip wire codec: the fourteen bytes the IUT's `miniP.h` packs, and back.

```c
struct __attribute__((packed)) miniP_packet {
    uint8_t  type1;      /* 0x01 ping, 0x02 pong */
    uint8_t  data[4];
    uint8_t  type2;      /* always 0x03 */
    uint64_t timestamp;
};
```

`type2` is a constant frame separator rather than a field with a value, so `Wire` does not carry
it: `encode` writes `0x03` and `decode` rejects anything else. Both multi-byte fields are read and
written big-endian, matching the Ivy tester's `ping_packet` deserializer.

`decode` is total. The runtime feeds it whatever the socket produced, so every rejection is an
`Except.error` naming what was wrong, and nothing panics.
-/

namespace Minip

open Panther.Nct.Serdes

/-- One minip packet, as the fourteen wire bytes carry it: the frame tag, the four data bytes as a
32-bit word, and the 64-bit timestamp. The constant `type2` separator is not a field — `encode`
writes it and `decode` checks it. -/
structure Wire where
  tag : UInt8
  data : BitVec 32
  ts : BitVec 64
  deriving BEq, Repr, Inhabited

namespace Wire

/-- The fixed on-wire length of a minip packet. -/
def size : Nat := 14

/-- `type1` for a ping. -/
def pingTag : UInt8 := 0x01

/-- `type1` for a pong. -/
def pongTag : UInt8 := 0x02

/-- `type2`, the constant separator between the data and the timestamp. -/
def tsTag : UInt8 := 0x03

/-- The fourteen wire bytes of `w`, in `miniP.h` order. -/
def encode (w : Wire) : ByteArray :=
  putBE64 (putU8 (putBE32 (putU8 ByteArray.empty w.tag) w.data) tsTag) w.ts

/-- Reads one minip packet out of `b`.

Args:
  b: the bytes as they arrived, of any length.

Returns:
  the packet, or an `Except.error` naming the first thing that disqualified `b`: a length other
  than `size`, a `type1` outside `{pingTag, pongTag}`, or a `type2` other than `tsTag`.
-/
def decode (b : ByteArray) : Except String Wire :=
  if b.size ≠ size then .error s!"expected {size} bytes, got {b.size}"
  else
    match getU8 b 0, getBE32 b 1, getU8 b 5, getBE64 b 6 with
    | some tag, some data, some type2, some ts =>
      if tag ≠ pingTag && tag ≠ pongTag then
        .error s!"expected tag 0x{hexByte pingTag} or 0x{hexByte pongTag}, got 0x{hexByte tag}"
      else if type2 ≠ tsTag then
        .error s!"expected type2 0x{hexByte tsTag}, got 0x{hexByte type2}"
      else .ok { tag := tag, data := data, ts := ts }
    | _, _, _, _ => .error s!"field read past the end of a {size}-byte frame"

end Wire

end Minip
