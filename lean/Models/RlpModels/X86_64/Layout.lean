import RlpModels.X86_64.Decode
import RlpModels.X86_64.Image

namespace Rlp.X86_64

open X86

/-- An instruction range in the linked image. These ranges are validated
   against the decoder and the routine boundaries below. -/
structure Site where
  offset : Nat
  length : Nat
  deriving Repr, DecidableEq

def Site.next (site : Site) : Nat := site.offset + site.length

def Site.bytes (site : Site) : Array UInt8 :=
  Array.ofFn fun i : Fin site.length => image[site.offset + i.val]!

def Site.target (site : Site) (relative : Val) : Nat :=
  (BitVec.ofNat 64 site.next + relative).toNat
private def decode0 : List Site :=
  [⟨0x0, 1⟩, ⟨0x1, 1⟩, ⟨0x2, 2⟩, ⟨0x4, 2⟩, ⟨0x6, 2⟩, ⟨0x8, 2⟩,
   ⟨0xa, 4⟩, ⟨0xe, 3⟩, ⟨0x11, 4⟩, ⟨0x15, 5⟩, ⟨0x1a, 3⟩, ⟨0x1d, 6⟩]

private def decode1 : List Site :=
  [⟨0x23, 4⟩, ⟨0x27, 3⟩, ⟨0x2a, 2⟩, ⟨0x2c, 4⟩, ⟨0x30, 4⟩, ⟨0x34, 4⟩,
   ⟨0x38, 3⟩, ⟨0x3b, 2⟩, ⟨0x3d, 7⟩, ⟨0x44, 6⟩, ⟨0x4a, 3⟩, ⟨0x4d, 3⟩]

private def decode2 : List Site :=
  [⟨0x50, 4⟩, ⟨0x54, 5⟩, ⟨0x59, 2⟩, ⟨0x5b, 3⟩, ⟨0x5e, 2⟩, ⟨0x60, 4⟩,
   ⟨0x64, 6⟩, ⟨0x6a, 6⟩, ⟨0x70, 3⟩, ⟨0x73, 4⟩, ⟨0x77, 5⟩, ⟨0x7c, 5⟩]

private def decode3 : List Site :=
  [⟨0x81, 2⟩, ⟨0x83, 4⟩, ⟨0x87, 3⟩, ⟨0x8a, 6⟩, ⟨0x90, 3⟩, ⟨0x93, 2⟩,
   ⟨0x95, 4⟩, ⟨0x99, 3⟩, ⟨0x9c, 6⟩, ⟨0xa2, 4⟩, ⟨0xa6, 2⟩, ⟨0xa8, 6⟩]

private def decode4 : List Site :=
  [⟨0xae, 7⟩, ⟨0xb5, 6⟩, ⟨0xbb, 4⟩, ⟨0xbf, 4⟩, ⟨0xc3, 5⟩, ⟨0xc8, 5⟩,
   ⟨0xcd, 2⟩, ⟨0xcf, 7⟩, ⟨0xd6, 5⟩, ⟨0xdb, 2⟩, ⟨0xdd, 5⟩, ⟨0xe2, 2⟩]

private def decode5 : List Site :=
  [⟨0xe4, 7⟩, ⟨0xeb, 3⟩, ⟨0xee, 6⟩, ⟨0xf4, 3⟩, ⟨0xf7, 2⟩, ⟨0xf9, 4⟩,
   ⟨0xfd, 3⟩, ⟨0x100, 6⟩, ⟨0x106, 4⟩, ⟨0x10a, 5⟩, ⟨0x10f, 7⟩, ⟨0x116, 5⟩]

private def decode6 : List Site :=
  [⟨0x11b, 3⟩, ⟨0x11e, 6⟩, ⟨0x124, 4⟩, ⟨0x128, 4⟩, ⟨0x12c, 6⟩, ⟨0x132, 4⟩,
   ⟨0x136, 4⟩, ⟨0x13a, 3⟩, ⟨0x13d, 4⟩, ⟨0x141, 3⟩, ⟨0x144, 3⟩, ⟨0x147, 3⟩]

private def decode7 : List Site :=
  [⟨0x14a, 2⟩, ⟨0x14c, 3⟩, ⟨0x14f, 3⟩, ⟨0x152, 2⟩, ⟨0x154, 4⟩, ⟨0x158, 6⟩,
   ⟨0x15e, 3⟩, ⟨0x161, 4⟩, ⟨0x165, 3⟩, ⟨0x168, 3⟩, ⟨0x16b, 6⟩, ⟨0x171, 2⟩]

private def decode8 : List Site :=
  [⟨0x173, 3⟩, ⟨0x176, 6⟩, ⟨0x17c, 4⟩, ⟨0x180, 6⟩, ⟨0x186, 3⟩, ⟨0x189, 2⟩,
   ⟨0x18b, 4⟩, ⟨0x18f, 3⟩, ⟨0x192, 6⟩, ⟨0x198, 3⟩, ⟨0x19b, 4⟩, ⟨0x19f, 3⟩]

private def decode9 : List Site :=
  [⟨0x1a2, 7⟩, ⟨0x1a9, 4⟩, ⟨0x1ad, 4⟩, ⟨0x1b1, 8⟩, ⟨0x1b9, 3⟩, ⟨0x1bc, 3⟩,
   ⟨0x1bf, 2⟩, ⟨0x1c1, 3⟩, ⟨0x1c4, 6⟩, ⟨0x1ca, 3⟩, ⟨0x1cd, 4⟩, ⟨0x1d1, 3⟩]

private def decode10 : List Site :=
  [⟨0x1d4, 7⟩, ⟨0x1db, 4⟩, ⟨0x1df, 4⟩, ⟨0x1e3, 4⟩, ⟨0x1e7, 3⟩, ⟨0x1ea, 3⟩,
   ⟨0x1ed, 3⟩, ⟨0x1f0, 4⟩, ⟨0x1f4, 3⟩, ⟨0x1f7, 3⟩, ⟨0x1fa, 6⟩, ⟨0x200, 4⟩]

private def decode11 : List Site :=
  [⟨0x204, 2⟩, ⟨0x206, 3⟩, ⟨0x209, 4⟩, ⟨0x20d, 3⟩, ⟨0x210, 4⟩, ⟨0x214, 3⟩,
   ⟨0x217, 3⟩, ⟨0x21a, 4⟩, ⟨0x21e, 3⟩, ⟨0x221, 4⟩, ⟨0x225, 2⟩, ⟨0x227, 3⟩]

private def decode12 : List Site :=
  [⟨0x22a, 4⟩, ⟨0x22e, 3⟩, ⟨0x231, 4⟩, ⟨0x235, 4⟩, ⟨0x239, 2⟩, ⟨0x23b, 8⟩,
   ⟨0x243, 4⟩, ⟨0x247, 2⟩, ⟨0x249, 2⟩, ⟨0x24b, 5⟩, ⟨0x250, 2⟩, ⟨0x252, 5⟩]

private def decode13 : List Site :=
  [⟨0x257, 2⟩, ⟨0x259, 5⟩, ⟨0x25e, 2⟩, ⟨0x260, 5⟩, ⟨0x265, 2⟩, ⟨0x267, 5⟩,
   ⟨0x26c, 2⟩, ⟨0x26e, 2⟩, ⟨0x270, 2⟩, ⟨0x272, 2⟩, ⟨0x274, 1⟩, ⟨0x275, 1⟩]

private def decode14 : List Site :=
  [⟨0x276, 1⟩]

private def measure0 : List Site :=
  [⟨0x280, 4⟩, ⟨0x284, 3⟩, ⟨0x287, 4⟩, ⟨0x28b, 4⟩, ⟨0x28f, 3⟩, ⟨0x292, 8⟩,
   ⟨0x29a, 3⟩, ⟨0x29d, 6⟩, ⟨0x2a3, 4⟩, ⟨0x2a7, 3⟩, ⟨0x2aa, 6⟩, ⟨0x2b0, 3⟩]

private def measure1 : List Site :=
  [⟨0x2b3, 3⟩, ⟨0x2b6, 4⟩, ⟨0x2ba, 3⟩, ⟨0x2bd, 4⟩, ⟨0x2c1, 2⟩, ⟨0x2c3, 4⟩,
   ⟨0x2c7, 4⟩, ⟨0x2cb, 2⟩, ⟨0x2cd, 4⟩, ⟨0x2d1, 4⟩, ⟨0x2d5, 2⟩, ⟨0x2d7, 5⟩]

private def measure2 : List Site :=
  [⟨0x2dc, 2⟩, ⟨0x2de, 7⟩, ⟨0x2e5, 4⟩, ⟨0x2e9, 2⟩, ⟨0x2eb, 4⟩, ⟨0x2ef, 4⟩,
   ⟨0x2f3, 4⟩, ⟨0x2f7, 3⟩, ⟨0x2fa, 3⟩, ⟨0x2fd, 2⟩, ⟨0x2ff, 2⟩, ⟨0x301, 4⟩]

private def measure3 : List Site :=
  [⟨0x305, 3⟩, ⟨0x308, 4⟩, ⟨0x30c, 2⟩, ⟨0x30e, 3⟩, ⟨0x311, 2⟩, ⟨0x313, 4⟩,
   ⟨0x317, 2⟩, ⟨0x319, 3⟩, ⟨0x31c, 4⟩, ⟨0x320, 5⟩, ⟨0x325, 2⟩, ⟨0x327, 7⟩]

private def measure4 : List Site :=
  [⟨0x32e, 4⟩, ⟨0x332, 2⟩, ⟨0x334, 4⟩, ⟨0x338, 4⟩, ⟨0x33c, 4⟩, ⟨0x340, 3⟩,
   ⟨0x343, 2⟩, ⟨0x345, 4⟩, ⟨0x349, 5⟩, ⟨0x34e, 2⟩, ⟨0x350, 1⟩, ⟨0x351, 5⟩]

private def measure5 : List Site :=
  [⟨0x356, 1⟩, ⟨0x357, 5⟩, ⟨0x35c, 1⟩]

private def encodeSize0 : List Site :=
  [⟨0x360, 1⟩, ⟨0x361, 1⟩, ⟨0x362, 4⟩, ⟨0x366, 3⟩, ⟨0x369, 3⟩, ⟨0x36c, 5⟩,
   ⟨0x371, 3⟩, ⟨0x374, 2⟩, ⟨0x376, 4⟩, ⟨0x37a, 4⟩, ⟨0x37e, 2⟩, ⟨0x380, 4⟩]

private def encodeSize1 : List Site :=
  [⟨0x384, 2⟩, ⟨0x386, 5⟩, ⟨0x38b, 4⟩, ⟨0x38f, 1⟩, ⟨0x390, 1⟩, ⟨0x391, 1⟩]

private def encode0 : List Site :=
  [⟨0x3a0, 1⟩, ⟨0x3a1, 1⟩, ⟨0x3a2, 2⟩, ⟨0x3a4, 2⟩, ⟨0x3a6, 2⟩, ⟨0x3a8, 2⟩,
   ⟨0x3aa, 4⟩, ⟨0x3ae, 3⟩, ⟨0x3b1, 3⟩, ⟨0x3b4, 3⟩, ⟨0x3b7, 3⟩, ⟨0x3ba, 5⟩]

private def encode1 : List Site :=
  [⟨0x3bf, 3⟩, ⟨0x3c2, 6⟩, ⟨0x3c8, 4⟩, ⟨0x3cc, 3⟩, ⟨0x3cf, 4⟩, ⟨0x3d3, 6⟩,
   ⟨0x3d9, 4⟩, ⟨0x3dd, 4⟩, ⟨0x3e1, 6⟩, ⟨0x3e7, 3⟩, ⟨0x3ea, 6⟩, ⟨0x3f0, 8⟩]

private def encode2 : List Site :=
  [⟨0x3f8, 4⟩, ⟨0x3fc, 4⟩, ⟨0x400, 5⟩, ⟨0x405, 5⟩, ⟨0x40a, 3⟩, ⟨0x40d, 4⟩,
   ⟨0x411, 3⟩, ⟨0x414, 4⟩, ⟨0x418, 3⟩, ⟨0x41b, 3⟩, ⟨0x41e, 6⟩, ⟨0x424, 3⟩]

private def encode3 : List Site :=
  [⟨0x427, 4⟩, ⟨0x42b, 3⟩, ⟨0x42e, 4⟩, ⟨0x432, 6⟩, ⟨0x438, 4⟩, ⟨0x43c, 4⟩,
   ⟨0x440, 3⟩, ⟨0x443, 4⟩, ⟨0x447, 2⟩, ⟨0x449, 3⟩, ⟨0x44c, 5⟩, ⟨0x451, 2⟩]

private def encode4 : List Site :=
  [⟨0x453, 3⟩, ⟨0x456, 3⟩, ⟨0x459, 5⟩, ⟨0x45e, 4⟩, ⟨0x462, 2⟩, ⟨0x464, 7⟩,
   ⟨0x46b, 3⟩, ⟨0x46e, 3⟩, ⟨0x471, 2⟩, ⟨0x473, 4⟩, ⟨0x477, 4⟩, ⟨0x47b, 3⟩]

private def encode5 : List Site :=
  [⟨0x47e, 6⟩, ⟨0x484, 3⟩, ⟨0x487, 3⟩, ⟨0x48a, 8⟩, ⟨0x492, 4⟩, ⟨0x496, 3⟩,
   ⟨0x499, 3⟩, ⟨0x49c, 3⟩, ⟨0x49f, 3⟩, ⟨0x4a2, 3⟩, ⟨0x4a5, 2⟩, ⟨0x4a7, 4⟩]

private def encode6 : List Site :=
  [⟨0x4ab, 2⟩, ⟨0x4ad, 3⟩, ⟨0x4b0, 3⟩, ⟨0x4b3, 4⟩, ⟨0x4b7, 4⟩, ⟨0x4bb, 4⟩,
   ⟨0x4bf, 2⟩, ⟨0x4c1, 3⟩, ⟨0x4c4, 6⟩, ⟨0x4ca, 3⟩, ⟨0x4cd, 3⟩, ⟨0x4d0, 3⟩]

private def encode7 : List Site :=
  [⟨0x4d3, 3⟩, ⟨0x4d6, 3⟩, ⟨0x4d9, 2⟩, ⟨0x4db, 5⟩, ⟨0x4e0, 4⟩, ⟨0x4e4, 2⟩,
   ⟨0x4e6, 7⟩, ⟨0x4ed, 3⟩, ⟨0x4f0, 3⟩, ⟨0x4f3, 2⟩, ⟨0x4f5, 5⟩, ⟨0x4fa, 3⟩]

private def encode8 : List Site :=
  [⟨0x4fd, 4⟩, ⟨0x501, 3⟩, ⟨0x504, 4⟩, ⟨0x508, 2⟩, ⟨0x50a, 8⟩, ⟨0x512, 3⟩,
   ⟨0x515, 3⟩, ⟨0x518, 3⟩, ⟨0x51b, 2⟩, ⟨0x51d, 3⟩, ⟨0x520, 2⟩, ⟨0x522, 6⟩]

private def encode9 : List Site :=
  [⟨0x528, 3⟩, ⟨0x52b, 3⟩, ⟨0x52e, 8⟩, ⟨0x536, 4⟩, ⟨0x53a, 3⟩, ⟨0x53d, 3⟩,
   ⟨0x540, 3⟩, ⟨0x543, 3⟩, ⟨0x546, 3⟩, ⟨0x549, 2⟩, ⟨0x54b, 3⟩, ⟨0x54e, 5⟩]

private def encode10 : List Site :=
  [⟨0x553, 2⟩, ⟨0x555, 2⟩, ⟨0x557, 5⟩, ⟨0x55c, 2⟩, ⟨0x55e, 5⟩, ⟨0x563, 4⟩,
   ⟨0x567, 2⟩, ⟨0x569, 2⟩, ⟨0x56b, 2⟩, ⟨0x56d, 2⟩, ⟨0x56f, 1⟩, ⟨0x570, 1⟩]

private def encode11 : List Site :=
  [⟨0x571, 1⟩]

private def Routine.chunks : Routine → List (List Site)
  | .decode => [decode0, decode1, decode2, decode3, decode4, decode5, decode6, decode7, decode8, decode9, decode10, decode11, decode12, decode13, decode14]
  | .measure => [measure0, measure1, measure2, measure3, measure4, measure5]
  | .encodeSize => [encodeSize0, encodeSize1]
  | .encode => [encode0, encode1, encode2, encode3, encode4, encode5, encode6, encode7, encode8, encode9, encode10, encode11]

def Routine.sites (r : Routine) : List Site := r.chunks.flatten

def sites : List Site := routines.flatMap Routine.sites

def siteAt (offset : Nat) : Option Site := sites.find? (fun site => site.offset == offset)

def Routine.validEdge (r : Routine) (site : Site) (form : Form) : Bool :=
  let starts := r.sites.map Site.offset
  let fallthrough := starts.contains site.next
  match form with
  | .ret => true
  | .call relative =>
    (decide (r = .encodeSize ∨ r = .encode) && site.target relative == Routine.measure.offset) &&
      fallthrough
  | .jump relative => starts.contains (site.target relative)
  | .branch _ relative => starts.contains (site.target relative) && fallthrough
  | _ => fallthrough

private def Site.check (r : Routine) (site : Site) : Bool :=
  match decodeForm site.bytes 0 with
  | some (form, size) =>
    (decide (site.next ≤ image.size ∧ 0 < site.length ∧ size = site.length)) &&
      r.validEdge site form
  | none => false

private def consecutive : Nat → List Site → Option Nat
  | first, [] => some first
  | first, site :: later =>
    if site.offset = first then consecutive site.next later else none

/-- The listed instructions cover each complete executable routine. -/
theorem exact_layout (r : Routine) :
    consecutive r.offset r.sites = some (r.offset + r.length) := by
  cases r <;> decide +kernel

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem decode0_checked : decode0.all (Site.check .decode) = true := by decide +kernel
private theorem decode1_checked : decode1.all (Site.check .decode) = true := by decide +kernel
private theorem decode2_checked : decode2.all (Site.check .decode) = true := by decide +kernel
private theorem decode3_checked : decode3.all (Site.check .decode) = true := by decide +kernel
private theorem decode4_checked : decode4.all (Site.check .decode) = true := by decide +kernel
private theorem decode5_checked : decode5.all (Site.check .decode) = true := by decide +kernel
private theorem decode6_checked : decode6.all (Site.check .decode) = true := by decide +kernel
private theorem decode7_checked : decode7.all (Site.check .decode) = true := by decide +kernel
private theorem decode8_checked : decode8.all (Site.check .decode) = true := by decide +kernel
private theorem decode9_checked : decode9.all (Site.check .decode) = true := by decide +kernel
private theorem decode10_checked : decode10.all (Site.check .decode) = true := by decide +kernel
private theorem decode11_checked : decode11.all (Site.check .decode) = true := by decide +kernel
private theorem decode12_checked : decode12.all (Site.check .decode) = true := by decide +kernel
private theorem decode13_checked : decode13.all (Site.check .decode) = true := by decide +kernel
private theorem decode14_checked : decode14.all (Site.check .decode) = true := by decide +kernel
private theorem measure0_checked : measure0.all (Site.check .measure) = true := by decide +kernel
private theorem measure1_checked : measure1.all (Site.check .measure) = true := by decide +kernel
private theorem measure2_checked : measure2.all (Site.check .measure) = true := by decide +kernel
private theorem measure3_checked : measure3.all (Site.check .measure) = true := by decide +kernel
private theorem measure4_checked : measure4.all (Site.check .measure) = true := by decide +kernel
private theorem measure5_checked : measure5.all (Site.check .measure) = true := by decide +kernel
private theorem encodeSize0_checked : encodeSize0.all (Site.check .encodeSize) = true := by decide +kernel
private theorem encodeSize1_checked : encodeSize1.all (Site.check .encodeSize) = true := by decide +kernel
private theorem encode0_checked : encode0.all (Site.check .encode) = true := by decide +kernel
private theorem encode1_checked : encode1.all (Site.check .encode) = true := by decide +kernel
private theorem encode2_checked : encode2.all (Site.check .encode) = true := by decide +kernel
private theorem encode3_checked : encode3.all (Site.check .encode) = true := by decide +kernel
private theorem encode4_checked : encode4.all (Site.check .encode) = true := by decide +kernel
private theorem encode5_checked : encode5.all (Site.check .encode) = true := by decide +kernel
private theorem encode6_checked : encode6.all (Site.check .encode) = true := by decide +kernel
private theorem encode7_checked : encode7.all (Site.check .encode) = true := by decide +kernel
private theorem encode8_checked : encode8.all (Site.check .encode) = true := by decide +kernel
private theorem encode9_checked : encode9.all (Site.check .encode) = true := by decide +kernel
private theorem encode10_checked : encode10.all (Site.check .encode) = true := by decide +kernel
private theorem encode11_checked : encode11.all (Site.check .encode) = true := by decide +kernel

private theorem chunk_checked (r : Routine) (chunk : List Site) (member : chunk ∈ r.chunks) :
    chunk.all (Site.check r) = true := by
  cases r
  case decode =>
    simp only [Routine.chunks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact decode0_checked
    · exact decode1_checked
    · exact decode2_checked
    · exact decode3_checked
    · exact decode4_checked
    · exact decode5_checked
    · exact decode6_checked
    · exact decode7_checked
    · exact decode8_checked
    · exact decode9_checked
    · exact decode10_checked
    · exact decode11_checked
    · exact decode12_checked
    · exact decode13_checked
    · exact decode14_checked
  case measure =>
    simp only [Routine.chunks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact measure0_checked
    · exact measure1_checked
    · exact measure2_checked
    · exact measure3_checked
    · exact measure4_checked
    · exact measure5_checked
  case encodeSize =>
    simp only [Routine.chunks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact encodeSize0_checked
    · exact encodeSize1_checked
  case encode =>
    simp only [Routine.chunks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact encode0_checked
    · exact encode1_checked
    · exact encode2_checked
    · exact encode3_checked
    · exact encode4_checked
    · exact encode5_checked
    · exact encode6_checked
    · exact encode7_checked
    · exact encode8_checked
    · exact encode9_checked
    · exact encode10_checked
    · exact encode11_checked

/-- Every listed instruction decodes from its exact linked bytes, and every
   statically computed edge remains in code. Calls enter `rlp_measure`. -/
theorem site_checked {r : Routine} {site : Site} (member : site ∈ r.sites) :
    site.next ≤ image.size ∧ 0 < site.length ∧
      ∃ form, decodeForm site.bytes 0 = some (form, site.length) ∧ r.validEdge site form = true := by
  obtain ⟨chunk, inside, appear⟩ := List.mem_flatten.mp member
  have checked := List.all_eq_true.mp (chunk_checked r chunk inside) site appear
  unfold Site.check at checked
  split at checked
  · rename_i form size decode
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨checked.1.1, checked.1.2.1, form, checked.1.2.2 ▸ decode, checked.2⟩
  · contradiction

end Rlp.X86_64
