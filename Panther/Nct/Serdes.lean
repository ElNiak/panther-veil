/-!
Byte-level helpers for protocol codecs: the primitives every wire format built on this runtime is
assembled from, with no protocol of its own.

Two rules shape the interface. Writers are `ByteArray → … → ByteArray` so a frame is built by
threading one buffer through a chain of `put`s, in the order the bytes appear on the wire. Readers
are `ByteArray → Nat → Option _`, returning `none` rather than panicking when the read would run
past the end, so a decoder over untrusted input can stay total: whatever arrived on the socket is
rejected with a message instead of taking the process down.

Multi-byte integers are big-endian throughout. That is network byte order, and it is the order the
Ivy testers this runtime replaces read their frames in.
-/

namespace Panther.Nct.Serdes

/-- Appends the low `width` bytes of `v`, most significant byte first. -/
private def putBE (width : Nat) (b : ByteArray) (v : Nat) : ByteArray :=
  (List.range width).foldl (fun acc k => acc.push (UInt8.ofNat (v >>> (8 * (width - 1 - k))))) b

/-- Reads `width` bytes from `i`, most significant byte first, or `none` if the read runs past the
end of `b`. -/
private def getBE (width : Nat) (b : ByteArray) (i : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc k => (b[i + k]?).map fun byte => acc <<< 8 ||| byte.toNat) 0

/-- Appends `v` as one byte. -/
def putU8 (b : ByteArray) (v : UInt8) : ByteArray := b.push v

/-- Appends `v` as four big-endian bytes. -/
def putBE32 (b : ByteArray) (v : BitVec 32) : ByteArray := putBE 4 b v.toNat

/-- Appends `v` as eight big-endian bytes. -/
def putBE64 (b : ByteArray) (v : BitVec 64) : ByteArray := putBE 8 b v.toNat

/-- The byte at `i`, or `none` past the end of `b`. -/
def getU8 (b : ByteArray) (i : Nat) : Option UInt8 := b[i]?

/-- The four big-endian bytes at `i`, or `none` if fewer than four remain after `i`. -/
def getBE32 (b : ByteArray) (i : Nat) : Option (BitVec 32) := (getBE 4 b i).map (BitVec.ofNat 32)

/-- The eight big-endian bytes at `i`, or `none` if fewer than eight remain after `i`. -/
def getBE64 (b : ByteArray) (i : Nat) : Option (BitVec 64) := (getBE 8 b i).map (BitVec.ofNat 64)

/-- `v` as two lowercase hex digits. -/
def hexByte (v : UInt8) : String :=
  let digits := String.ofList (Nat.toDigits 16 v.toNat)
  if digits.length == 1 then "0" ++ digits else digits

/-- `b` as space-separated lowercase hex byte pairs, the rendering the tester's logs and the
codec guards use. -/
def hex (b : ByteArray) : String := String.intercalate " " (b.toList.map hexByte)

end Panther.Nct.Serdes
