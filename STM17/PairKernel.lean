import STM17.CellEnumeration
import Std.Data.HashMap

/-!
Executable construction of the frontier and search of the antipodal cells.
Like `CellEnumeration` it depends only on Init and Std, so both form the
compiled library without Mathlib. It is a separate module so that the cell
catalog and its completeness proof do not depend on the search.
`PairSearch` proves that a passing search excludes the target.

A frontier state is stored as 16 bytes, one rotation for each label, taking
the home piece to the current one. A record is the image of a frontier state
by a frame, followed on the label side by a one- or two-turn tail.
Every lookup table and routing hint below is confirmed at run time, so no
property of the way it was built is used.
-/
namespace GodsNumber.STM17.Antipodal

/-! ### Total reads and bounded loops -/

theorem usize_lt {n : Nat} {i : USize} (h : i < n.toUSize) : i.toNat < n := by
  have h := USize.lt_iff_toNat_lt.mp h
  rw [Nat.toUSize, USize.toNat_ofNat'] at h
  exact Nat.lt_of_lt_of_le h (Nat.mod_le _ _)

@[inline] def byte (b : @& ByteArray) (i : USize) : USize :=
  if h : i < b.size.toUSize then (b.uget i (usize_lt h)).toUSize else 0

@[inline] def word (a : @& Array Nat) (i : USize) : UInt64 :=
  if h : i < a.size.toUSize then (a.uget i (usize_lt h)).toUInt64 else 0

@[inline] def put (a : Array Nat) (i : USize) (x : UInt64) : Array Nat :=
  if h : i < a.size.toUSize then a.uset i x.toNat (usize_lt h) else a

/-- Apply `f i`, ..., `f (i+n-1)` in this order. -/
@[specialize] def iter {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, a => a
  | n+1, i, a => iter f n (i+1) (f i a)

@[specialize] def every (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && every f n (i+1)

/-- Check `f 0`, ..., `f (n-1)` with one task for each block. -/
@[specialize] def everyTask (f : Nat → Bool) (block n : Nat) : Bool :=
  ((List.range (n / (block+1) + 1)).map fun c =>
    Task.spawn fun _ => every f (min (block+1) (n - c * (block+1))) (c * (block+1))).all (·.get)

/-! ### The join

Keys are pairs (hi, lo). Two records can only match if their high words
differ in exactly the color bit and their low words pass `related`. -/

structure Key where
  hi : UInt64
  lo : UInt64
deriving DecidableEq, Inhabited

def color : UInt64 := 0x2000000000000
def flip : UInt64 := 0x1000000000000

/-- Both members of a possible match have the same hash. -/
@[inline] def keyHash (hi : UInt64) : UInt64 := (hi ||| color) * 0x9e3779b97f4a7c15

@[inline] def field (x : UInt64) (j : UInt64) : UInt64 := (x >>> (6*j)) &&& (63 : UInt64)

/-- Index of the mask for low fields u and v. -/
@[inline] def maskAt (u v : UInt64) : USize :=
  let i : UInt64 := (u &&& (15 : UInt64)) ||| ((v &&& (15 : UInt64)) <<< (4 : UInt64)) |||
    (((u ^^^ v) >>> (4 : UInt64)) <<< (8 : UInt64))
  (4 * i).toUSize

/-- Is some target image compatible with all eight pairs? -/
@[inline] def related (masks : @& Array Nat) (x y : UInt64) : Bool :=
  let a0 := maskAt (field x 0) (field y 0)
  let a1 := maskAt (field x 1) (field y 1)
  let a2 := maskAt (field x 2) (field y 2)
  let a3 := maskAt (field x 3) (field y 3)
  let a4 := maskAt (field x 4) (field y 4)
  let a5 := maskAt (field x 5) (field y 5)
  let a6 := maskAt (field x 6) (field y 6)
  let a7 := maskAt (field x 7) (field y 7)
  let test (w : USize) : Bool :=
    let m := word masks (a0+w) &&& word masks (a1+w) &&& word masks (a2+w)
    if m = 0 then false else m &&& word masks (a3+w) &&& word masks (a4+w) &&&
      word masks (a5+w) &&& word masks (a6+w) &&& word masks (a7+w) != 0
  test 0 || test 1 || test 2 || test 3

/-- Record r of a bin, two words each. -/
@[inline] def recHi (b : @& Array Nat) (r : USize) : UInt64 := word b (2*r)
@[inline] def recLo (b : @& Array Nat) (r : USize) : UInt64 := word b (2*r+1)

/-- A slot holds a hash tag above one plus an index. -/
@[inline] def pack (h : UInt64) (r : UInt64) : UInt64 := ((h >>> (33 : UInt64)) <<< (32 : UInt64)) ||| (r+1)
@[inline] def sameTag (h v : UInt64) : Bool := v >>> 32 == h >>> 33
@[inline] def recordOf (v : UInt64) : USize := ((v &&& (0xffffffff : UInt64)) - 1).toUSize
@[inline] def slotOf (h : UInt64) : USize := (h >>> 20).toUSize

/-- Linear probing from i. An empty table stands for an earlier failure. -/
def insert (b : @& Array Nat) (mask : USize) (k : Key) (h r : UInt64) :
    Nat → USize → Array Nat → Array Nat
  | 0, _, _ => #[]
  | n+1, i, slots =>
    if h' : i &&& mask < slots.size.toUSize then
      let v := (slots.uget (i &&& mask) (usize_lt h')).toUInt64
      if v = 0 then slots.uset (i &&& mask) (pack h r).toNat (usize_lt h')
      else if sameTag h v && recHi b (recordOf v) == k.hi && recLo b (recordOf v) == k.lo then slots
      else insert b mask k h r n (i+1) slots
    else #[]

/-- No stored record matches the key. -/
def absent (b slots masks : @& Array Nat) (mask : USize) (k : Key) (h : UInt64) :
    Nat → USize → Bool
  | 0, _ => false
  | n+1, i =>
    if h' : i &&& mask < slots.size.toUSize then
      let v := (slots.uget (i &&& mask) (usize_lt h')).toUInt64
      if v = 0 then true
      else if sameTag h v && recHi b (recordOf v) ^^^ k.hi == color &&
          related masks (recLo b (recordOf v)) k.lo then false
      else absent b slots masks mask k h n (i+1)
    else false

/-- Store the records of color zero. -/
def insertAll (b : @& Array Nat) (mask : USize) (limit n : Nat) (slots : Array Nat) : Array Nat :=
  iter (fun r slots =>
    let hi := recHi b r.toUSize
    if hi &&& color = 0 then
      let h := keyHash hi
      insert b mask ⟨hi, recLo b r.toUSize⟩ h r.toUInt64 limit (slotOf h) slots
    else slots) n 0 slots

/-- Store the records of one color in one table by high word and look up those
of the other. It fails if a probe sequence is longer than `limit`, which
happens when many records share a high word. -/
def quickPass (masks : @& Array Nat) (b : @& Array Nat) (size limit : Nat) : Bool :=
  let n := b.size / 2
  let mask := (size - 1).toUSize
  let slots := insertAll b mask limit n (Array.replicate size 0)
  b.size < 0xffffffff && every (fun r =>
    let hi := recHi b r.toUSize
    if hi &&& color = 0 then true
    else
      let h := keyHash hi
      absent b slots masks mask ⟨hi, recLo b r.toUSize⟩ h limit (slotOf h)) n 0

/-! A bin that `quickPass` gives up on goes through `fullPass`. -/

/-- The stored records, grouped by high word. A slot holds a hash tag above
one plus a group number. Group g has high word `heads[g]`, and `members[g]`
lists the low words of its records. Empty slots stand for an earlier
failure. -/
structure Groups where
  slots : Array Nat
  heads : Array Nat
  members : Array (Array Nat)

/-- Add a low word to group k. The fields are taken apart so that each array
is updated in place, and the group is taken out of its array while it grows. -/
@[inline] def addTo (G : Groups) (k : USize) (lo : UInt64) : Groups :=
  match G with
  | ⟨slots, heads, members⟩ =>
    if h : k < members.size.toUSize then
      let m := members.uget k (usize_lt h)
      let rest := members.uset k #[] (usize_lt h)
      ⟨slots, heads, rest.uset k (m.push lo.toNat) (by
        simpa only [rest, Array.uset, Array.size_set] using usize_lt h)⟩
    else ⟨#[], heads, members⟩

/-- Store a record of color zero by linear probing from i: in the group of
its high word, or in a new group at the first vacancy. -/
def store (mask : USize) (hi lo h : UInt64) : Nat → USize → Groups → Groups
  | 0, _, ⟨_, heads, members⟩ => ⟨#[], heads, members⟩
  | n+1, i, ⟨slots, heads, members⟩ =>
    if hs : i &&& mask < slots.size.toUSize then
      let v := (slots.uget (i &&& mask) (usize_lt hs)).toUInt64
      if v = 0 then
        if heads.size + 1 < 4294967295 then
          ⟨slots.uset (i &&& mask) (pack h heads.size.toUInt64).toNat (usize_lt hs),
            heads.push hi.toNat, members.push #[lo.toNat]⟩
        else ⟨#[], heads, members⟩
      else if sameTag h v && word heads (recordOf v) == hi then addTo ⟨slots, heads, members⟩ (recordOf v) lo
      else store mask hi lo h n (i+1) ⟨slots, heads, members⟩
    else ⟨#[], heads, members⟩

/-- The longest probe sequence. Running out of it makes the check fail. -/
def fuel : Nat := 1048576

/-! The exact table holds the records of color zero by high word and fields,
for groups too large to compare member by member. For a large group, each
mask bit names at most one record that could match, which is looked up. -/

/-- Bit n of word w of the masks for (u, v). -/
@[inline] def maskBit (masks : @& Array Nat) (u v : UInt64) (w n : Nat) : Bool :=
  (word masks (maskAt u v + w.toUSize)).toNat.testBit n

@[inline] def invAt (w n v : Nat) : Nat := 64 * (64 * w + n) + v

/-- For each mask bit and low field v, the only u whose masks with v have
that bit, 64 if none does. -/
def makeInv (masks : Array Nat) : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate 16384 64)
  for w in [0:4] do
    for n in [0:64] do
      for v in [0:64] do
        let us := (List.range 64).filter fun u => maskBit masks u.toUInt64 v.toUInt64 w n
        out := out.set! (invAt w n v) (match us with | [u] => u.toUInt8 | [] => 64 | _ => 255)
  return out

/-- Every mask bit set for (u, v) names u in the inverse table. -/
def invOk (masks : Array Nat) (inv : ByteArray) : Bool :=
  (List.range 4).all fun w => (List.range 64).all fun n => (List.range 64).all fun v =>
    (List.range 64).all fun u =>
      !maskBit masks u.toUInt64 v.toUInt64 w n || (byte inv (invAt w n v).toUSize).toNat == u

/-- The eight fields of lo are given by f. -/
@[inline] def fieldsEq (lo : UInt64) (f : UInt64 → UInt64) : Bool :=
  field lo 0 == f 0 && field lo 1 == f 1 && field lo 2 == f 2 && field lo 3 == f 3 &&
    field lo 4 == f 4 && field lo 5 == f 5 && field lo 6 == f 6 && field lo 7 == f 7

/-- A hash of a high word and eight fields. -/
@[inline] def fieldHash (hi : UInt64) (f : UInt64 → UInt64) : UInt64 :=
  let p := f 0 ||| (f 1 <<< 6) ||| (f 2 <<< 12) ||| (f 3 <<< 18) ||| (f 4 <<< 24) |||
    (f 5 <<< 30) ||| (f 6 <<< 36) ||| (f 7 <<< 42)
  (hi * 0x9e3779b97f4a7c15 ^^^ p) * 0xbf58476d1ce4e5b9

/-- Linear probing from i in the exact table. Equal records are stored once.
An empty table stands for an earlier failure. -/
def putExact (b : @& Array Nat) (mask : USize) (hi lo h r : UInt64) :
    Nat → USize → Array Nat → Array Nat
  | 0, _, _ => #[]
  | n+1, i, slots =>
    if hs : i &&& mask < slots.size.toUSize then
      let v := (slots.uget (i &&& mask) (usize_lt hs)).toUInt64
      if v = 0 then slots.uset (i &&& mask) (pack h r).toNat (usize_lt hs)
      else if sameTag h v && recHi b (recordOf v) == hi && fieldsEq (recLo b (recordOf v)) (field lo) then
        slots
      else putExact b mask hi lo h r n (i+1) slots
    else #[]

/-- Put the records whose high word passes `pick` in the exact table. -/
def putAll (b : @& Array Nat) (mask : USize) (pick : UInt64 → Bool) (n : Nat) (slots : Array Nat) :
    Array Nat :=
  iter (fun r slots =>
    let hi := recHi b r.toUSize
    if pick hi then
      let lo := recLo b r.toUSize
      let h := fieldHash hi (field lo)
      putExact b mask hi lo h r.toUInt64 fuel (slotOf h) slots
    else slots) n 0 slots

/-- No record of the exact table has high word hi and fields f. -/
def missing (b slots : @& Array Nat) (mask : USize) (hi : UInt64) (f : UInt64 → UInt64) (h : UInt64) :
    Nat → USize → Bool
  | 0, _ => false
  | n+1, i =>
    if hs : i &&& mask < slots.size.toUSize then
      let v := (slots.uget (i &&& mask) (usize_lt hs)).toUInt64
      if v = 0 then true
      else if sameTag h v && recHi b (recordOf v) == hi && fieldsEq (recLo b (recordOf v)) f then false
      else missing b slots mask hi f h n (i+1)
    else false

/-- The field that mask bit (w, n) requires of a partner, given field j of lo. -/
@[inline] def wanted (inv : @& ByteArray) (w n : Nat) (lo : UInt64) (j : UInt64) : UInt64 :=
  (byte inv (invAt w n (field lo j).toNat).toUSize).toNat.toUInt64

/-- For every mask bit, the only record of color zero that it could relate
to lo is absent. -/
def imagesAbsent (b slots : @& Array Nat) (inv : @& ByteArray) (mask : USize) (hi lo : UInt64) : Bool :=
  every (fun w => every (fun n =>
    let f := wanted inv w n lo
    if f 0 < 64 && f 1 < 64 && f 2 < 64 && f 3 < 64 && f 4 < 64 && f 5 < 64 && f 6 < 64 &&
        f 7 < 64 then
      let h := fieldHash hi f
      missing b slots mask hi f h fuel (slotOf h)
    else true) 64 0) 4 0

/-- Groups up to this size are compared member by member. -/
def small : Nat := 1024

/-- No member of group k is related to lo, or the group is large and `big`
holds. -/
@[inline] def groupCheck (masks : @& Array Nat) (ms : @& Array (Array Nat)) (k : USize)
    (lo : UInt64) (big : Unit → Bool) : Bool :=
  if h : k < ms.size.toUSize then
    let m := ms.uget k (usize_lt h)
    if m.size ≤ small then m.all fun x => !related masks x.toUInt64 lo else big ()
  else false

/-- Every group met before a vacancy whose high word differs from hi in just
the color bit passes `groupCheck`. -/
def clear (G : @& Groups) (masks : @& Array Nat) (mask : USize) (hi lo h : UInt64)
    (big : Unit → Bool) : Nat → USize → Bool
  | 0, _ => false
  | n+1, i =>
    if hs : i &&& mask < G.slots.size.toUSize then
      let v := (G.slots.uget (i &&& mask) (usize_lt hs)).toUInt64
      if v = 0 then true
      else (!(sameTag h v && word G.heads (recordOf v) ^^^ hi == color) ||
          groupCheck masks G.members (recordOf v) lo big) && clear G masks mask hi lo h big n (i+1)
    else false

/-- Group the distinct records named in the exact table E. -/
def storeSlots (b E : @& Array Nat) (mask : USize) (size : Nat) (G : Groups) : Groups :=
  iter (fun k G =>
    let v := word E k.toUSize
    if v = 0 then G
    else
      let r := recordOf v
      let hi := recHi b r
      let h := keyHash hi
      store mask hi (recLo b r) h fuel (slotOf h) G) size 0 G

/-- The records of each color first go into an exact table, which drops
duplicates. The distinct records of color zero are grouped by high word, and
each distinct record of the other color is checked against its partner group:
member by member if the group is small, through the exact table otherwise. -/
def fullPass (masks : @& Array Nat) (inv : @& ByteArray) (b : @& Array Nat) (size : Nat) : Bool :=
  let n := b.size / 2
  let mask := (size - 1).toUSize
  let E := putAll b mask (fun hi => hi &&& color == 0) n (Array.replicate size 0)
  let F := putAll b mask (fun hi => hi &&& color != 0) n (Array.replicate size 0)
  let G := storeSlots b E mask E.size ⟨Array.replicate size 0, #[], #[]⟩
  b.size < 0xffffffff && E.size != 0 && F.size != 0 && every (fun k =>
    let v := word F k.toUSize
    if v = 0 then true
    else
      let r := recordOf v
      let hi := recHi b r
      let lo := recLo b r
      let h := keyHash hi
      clear G masks mask hi lo h (fun _ => imagesAbsent b E inv mask (hi ^^^ color) lo) fuel
        (slotOf h)) F.size 0

/-- The longest probe sequence of `quickPass`. -/
def quickLimit : Nat := 64

/-- No two records of the bin are related. -/
def binPass (masks : @& Array Nat) (inv : @& ByteArray) (b : @& Array Nat) (size : Nat) : Bool :=
  quickPass masks b size quickLimit || fullPass masks inv b size

/-- Records are separated by the top bits of the hash. -/
abbrev Bins := Array (Array Nat)

/-- Append a record to its bin. The bin is taken out of the outer array
while it grows, so that it is updated in place. An empty
outer array stands for an earlier failure. -/
@[inline] def emit (shift : UInt64) (bins : Bins) (k : Key) : Bins :=
  let i := (keyHash k.hi >>> shift).toUSize
  if h : i < bins.size.toUSize then
    let b := bins.uget i (usize_lt h)
    let rest := bins.uset i #[] (usize_lt h)
    rest.uset i ((b.push k.hi.toNat).push k.lo.toNat) (by
      simpa only [rest, Array.uset, Array.size_set] using usize_lt h)
  else #[]

/-! ### Keys of records -/

/-- A cell as rows of relative colors and opposite labels. -/
structure Cell where
  colors : Colors
  partners : Partners
deriving DecidableEq, Inhabited

/-- Number the pairs by their lower label. -/
def slotIn (c : Cell) (h : Label) : Nat :=
  let m := if (c.partners.get h).val < h.val then c.partners.get h else h
  (List.finRange 16).countP fun i => i.val < m.val && i.val < (c.partners.get i).val

def isLow (c : Cell) (h : Label) : Bool := h.val < (c.partners.get h).val

/-- A position with the axis of the first sticker there. -/
@[inline] def lowField (p a : Nat) : UInt64 := p.toUInt64 ||| (a.toUInt64 <<< 4)

def sign (odd : Bool) : UInt64 := if odd then flip else flip ^^^ color

/-- Contribution to the key of label h whose first two stickers go to
axes a, b of position p. -/
def part (c : Cell) (h : Label) (p : Label) (a b : Nat) : Key :=
  { hi := ((a ^^^ b).toUInt64 <<< (2*h.val).toUInt64) ^^^
      (a.toUInt64 <<< (32 + 2 * slotIn c h).toUInt64) ^^^
      (if isLow c h && decide (p.val < 8) then sign (c.colors.get h) else 0)
    lo := if isLow c h then lowField p.val a <<< (6 * slotIn c h).toUInt64 else 0 }

/-- Every slot is the slot of exactly one lower label. -/
def slotsOk (c : Cell) : Bool :=
  (List.finRange 16).all (fun h => slotIn c h < 8) &&
  (List.finRange 8).all fun j => (List.finRange 16).any fun h =>
    isLow c h && slotIn c h == j.val &&
      (List.finRange 16).all fun i => !(isLow c i && slotIn c i == j.val) || i == h

/-! ### Conditions on the target images -/

def opp (p : Label) : Label := ⟨15 - p.val, by omega⟩

def twist (r : Row) (p : Label) : Nat := (r.get ⟨4 * p.val, by omega⟩).val % 4

/-- Change of the flip bits by a pair at p. -/
def crossing (r : Row) (o : Bool) (p : Label) : UInt64 :=
  if decide ((posIdx r p).val < 8) = decide (p.val < 8) then 0 else sign (oddIdx p ^^ o)

/-- The image permutes opposite pairs, twists the axes of both members of
a pair by the same translation, and changes just the color bit. -/
def twistOk (r : Row) : Bool :=
  (List.finRange 16).all (fun p =>
    posIdx r (opp p) == opp (posIdx r p) && twist r (opp p) == twist r p &&
    (List.finRange 4).all fun a => (r.get ⟨4 * p.val + a.val, by omega⟩).val ==
      4 * (posIdx r p).val + (a.val ^^^ twist r p)) &&
  [false, true].all fun o => crossing r o 0 ^^^ crossing r o 1 ^^^ crossing r o 2 ^^^
    crossing r o 3 ^^^ crossing r o 4 ^^^ crossing r o 5 ^^^ crossing r o 6 ^^^
    crossing r o 7 == color

/-- Some bit of the masks stands for this image, in both directions. -/
def maskOk (masks : Array Nat) (r : Row) : Bool :=
  let test (index : Label → Fin 4 → USize) : Bool :=
    [0, 1, 2, 3].any fun w : USize => (List.range 64).any fun b =>
      (List.finRange 16).all fun p => (List.finRange 4).all fun a =>
        (word masks (index p a + w)).toNat.testBit b
  test (fun p a => maskAt (lowField (posIdx r p).val (a.val ^^^ twist r p)) (lowField p.val a.val)) &&
  test (fun p a => maskAt (lowField p.val a.val) (lowField (posIdx r p).val (a.val ^^^ twist r p)))

/-- Contributions indexed by label, first site and second axis. -/
def partTable (c : Cell) : Array Nat × Array Nat :=
  let t := Array.ofFn fun i : Fin 4096 =>
    part c ⟨i.val/256, by omega⟩ ⟨i.val%256/16, by omega⟩ (i.val%16/4) (i.val%4)
  (t.map (·.hi.toNat), t.map (·.lo.toNat))

/-- Fixed lookup tables. `turns` lists the image of each site by each
rotation, 256 bytes to a site, and `quotient` the index of x⁻¹ y. -/
structure Tables where
  rots : Array Row
  frames : Array FrameRow
  turns : ByteArray
  quotient : ByteArray
  product : Array Nat
  tails : Array FrameRow
  actions : Array Action
  tailActions : Array Action
  masks : Array Nat
  /-- See `makeInv`. -/
  inv : ByteArray

def rotAt (t : Tables) (u : Nat) : Row := t.rots.getD u (Vector.ofFn id)

/-- The byte tables agree with the rotation rows. -/
def turnsOk (t : Tables) : Bool :=
  (List.range 192).all fun u =>
    let r := rotAt t u
    (List.finRange 64).all fun s => (byte t.turns (256 * s.val + u).toUSize).toNat == (r.get s).val

def quotientOk (t : Tables) : Bool :=
  (List.range 192).all fun i => (List.range 192).all fun j =>
    let q := (byte t.quotient (256*i + j).toUSize).toNat
    let x := rotAt t i
    let y := rotAt t j
    let z := rotAt t q
    q < 192 && (List.finRange 64).all fun s => x.get (z.get s) == y.get s

@[inline] def siteOf (r : @& Row) (i : Nat) : Nat := if h : i < 64 then (r.get ⟨i, h⟩).val else 0

def rowBytes (r : Row) : ByteArray := ⟨r.toArray.map fun s => s.val.toUInt8⟩

/-- For each parent label and quotient, the contribution to the key of the
label it supplies. The tail takes that label's stickers to s0 and s1. -/
def routeTable (t : @& Tables) (his los : @& Array Nat) (f : @& FrameRow) (tail : @& FrameRow)
    (fwd : @& ByteArray) (tab : Array Nat) : Array Nat :=
  iter (fun b tab =>
    let h := siteOf tail.bwd (siteOf f.fwd (4*b)) / 4
    let s0 := (siteOf f.bwd (siteOf tail.fwd (4*h)) * 256).toUSize
    let s1 := (siteOf f.bwd (siteOf tail.fwd (4*h+1)) * 256).toUSize
    let base := (256*h).toUSize
    let o := (512*b).toUSize
    iter (fun u tab =>
      let u := u.toUSize
      let x := byte fwd (byte t.turns (s0 + u))
      let y := byte fwd (byte t.turns (s1 + u))
      let e := base + 4*x + (y &&& (3 : USize))
      put (put tab (o + 2*u) (word his e)) (o + 2*u + 1) (word los e)) 192 0 tab) 16 0 tab

/-- The key of the record of the parent at offset p. Label j of the parent
supplies the reference. -/
@[inline] def keyAt (data quotient : @& ByteArray) (tab : @& Array Nat) (j p : USize) : Key :=
  let row := byte data (p + j) * 256
  let o (i : USize) : USize := 512*i + 2 * byte quotient (row + byte data (p + i))
  let o0 := o 0; let o1 := o 1; let o2 := o 2; let o3 := o 3
  let o4 := o 4; let o5 := o 5; let o6 := o 6; let o7 := o 7
  let o8 := o 8; let o9 := o 9; let o10 := o 10; let o11 := o 11
  let o12 := o 12; let o13 := o 13; let o14 := o 14; let o15 := o 15
  { hi := word tab o0 ^^^ word tab o1 ^^^ word tab o2 ^^^ word tab o3 ^^^
      word tab o4 ^^^ word tab o5 ^^^ word tab o6 ^^^ word tab o7 ^^^
      word tab o8 ^^^ word tab o9 ^^^ word tab o10 ^^^ word tab o11 ^^^
      word tab o12 ^^^ word tab o13 ^^^ word tab o14 ^^^ word tab o15
    lo := word tab (o0+1) ^^^ word tab (o1+1) ^^^ word tab (o2+1) ^^^ word tab (o3+1) ^^^
      word tab (o4+1) ^^^ word tab (o5+1) ^^^ word tab (o6+1) ^^^ word tab (o7+1) ^^^
      word tab (o8+1) ^^^ word tab (o9+1) ^^^ word tab (o10+1) ^^^ word tab (o11+1) ^^^
      word tab (o12+1) ^^^ word tab (o13+1) ^^^ word tab (o14+1) ^^^ word tab (o15+1) }

/-! ### Routing -/

/-- Frontier states grouped by cell. Group e consists of `count[e]`
consecutive states starting at byte `start[e]`. -/
structure Frontier where
  data : ByteArray
  cells : Array Cell
  start : Array Nat
  count : Array Nat

def shift (a : Action) (c : Cell) : Cell := ⟨shiftColor a c.colors, shiftMate a c.partners⟩

/-- Frames preserving a cell. -/
def stabilizer (t : @& Tables) (c : Cell) : List Nat :=
  (List.range t.actions.size).filter fun g => match t.actions[g]? with
    | some a => shift a c = c
    | none => false

def emitGroup (t : @& Tables) (fr : @& Frontier) (shift : UInt64) (tab : @& Array Nat)
    (j : USize) (e : Nat) (bins : Bins) : Bins :=
  let s := (fr.start.getD e 0).toUSize
  iter (fun i bins => emit shift bins (keyAt fr.data t.quotient tab j (s + 16 * i.toUSize)))
    (fr.count.getD e 0) 0 bins

structure Progress where
  ok : Bool
  tab : Array Nat
  bins : Bins

/-- The records of group e for one frame f and tail. -/
@[inline] def addRoute (t : @& Tables) (fr : @& Frontier) (fwds : @& Array ByteArray)
    (his los : @& Array Nat) (shiftBy : UInt64) (tail : @& FrameRow) (e k : Nat)
    (st : Progress) (g : Nat) : Progress :=
  let f := t.product.getD (384*k + g) 0
  match t.frames[f]?, fwds[f]? with
  | some fr', some fwd =>
    let ⟨ok, tab, bins⟩ := st
    let tab := routeTable t his los fr' tail fwd tab
    let j := (siteOf fr'.bwd 60 / 4).toUSize
    ⟨ok, tab, emitGroup t fr shiftBy tab j e bins⟩
  | _, _ => { st with ok := false }

/-- The records of a cell with one tail. `locate` proposes the cell of the
parents and one frame from it. The other frames differ by its stabilizer. -/
@[inline] def addTail (t : @& Tables) (fr : @& Frontier) (locate : Cell → Option (Nat × Nat))
    (stabs : @& Array (List Nat)) (fwds : @& Array ByteArray) (his los : @& Array Nat)
    (shiftBy : UInt64) (c : @& Cell) (i : Nat) (st : Progress) : Progress :=
  match t.tails[i]?, t.tailActions[i]? with
  | some tail, some act =>
    let d := shift act c
    match locate d with
    | none => { st with ok := false }
    | some (e, k) =>
      match fr.cells[e]?, t.actions[k]?, stabs[e]? with
      | some source, some a, some stab =>
        if shift a source = d then
          if fr.count.getD e 0 = 0 then st else
          stab.foldl (addRoute t fr fwds his los shiftBy tail e k) st
        else { st with ok := false }
      | _, _, _ => { st with ok := false }
  | _, _ => { st with ok := false }

def records (t : @& Tables) (fr : @& Frontier) (locate : Cell → Option (Nat × Nat))
    (stabs : @& Array (List Nat)) (fwds : @& Array ByteArray) (shiftBy : UInt64) (c : @& Cell)
    (init : Progress) : Progress :=
  let (his, los) := partTable c
  iter (addTail t fr locate stabs fwds his los shiftBy c) t.tails.size 0 init

def slotsFor (n : Nat) : Nat := Id.run do
  let mut s := 1024
  for _ in [0:30] do if s < n then s := 2*s
  return s

def cellPass (t : @& Tables) (fr : @& Frontier) (locate : Cell → Option (Nat × Nat))
    (stabs : @& Array (List Nat)) (fwds : @& Array ByteArray) (logBins room : Nat) (c : @& Cell) : Bool :=
  let st := records t fr locate stabs fwds (64 - logBins).toUInt64 c
    ⟨true, Array.replicate 8192 0, Array.ofFn (n := 2^logBins) fun _ => Array.mkEmpty room⟩
  slotsOk c && st.ok && st.bins.size == 2^logBins && st.bins.all fun b => binPass t.masks t.inv b (slotsFor b.size)

/-! ### Conditions on the tables and the frontier -/

/-- Every product of two frames is listed correctly. -/
def productOk (t : Tables) : Bool :=
  (List.range t.frames.size).all fun k => (List.range t.frames.size).all fun g =>
    match t.frames[k]?, t.frames[g]?, t.frames[t.product.getD (384*k + g) 0]? with
    | some x, some y, some z => (List.finRange 64).all fun s =>
      z.fwd.get s == x.fwd.get (y.fwd.get s)
    | _, _, _ => false

def rowAction (f : FrameRow) : Action where
  forward := Vector.ofFn fun h => posIdx f.fwd h
  backward := Vector.ofFn fun h => posIdx f.bwd h

/-- The tables describe the given frames with their corner actions, and the
given tails and targets are covered. -/
def tablesOk (t : Tables) (frames : Array FrameRow) (acts : Array Action) (words targets : List Row) :
    Bool :=
  decide (t.frames = frames) && decide (t.actions = acts) &&
  decide (t.tailActions = t.tails.map rowAction) && turnsOk t && quotientOk t && productOk t &&
  (List.range 192).all (fun u => frames.any fun f => decide (f.fwd = rotAt t u)) &&
  words.all (fun r => t.tails.any fun x => decide (x.fwd = r) &&
    (List.finRange 64).all fun s => x.bwd.get (x.fwd.get s) == s) &&
  (targets.all fun r => twistOk r && maskOk t.masks r) && invOk t.masks t.inv

/-- Compare masks first. -/
def leCell (c d : Cell) : Bool :=
  let x := bits c.colors
  let y := bits d.colors
  x < y || (x == y && bytes c.partners ≤ bytes d.partners)

def canonicalOk (acts : Array Action) (c : Cell) : Bool :=
  !c.colors.get 15 && acts.all fun a => leCell c (shift a c)

def orderedOk (cells : Array Cell) : Bool :=
  (List.range cells.size).all fun e => match cells[e]?, cells[e+1]? with
    | some c, some d => !leCell d c
    | _, _ => true

/-- Every state of group e lies in cell e. -/
def groupOk (t : Tables) (fr : Frontier) (e : Nat) : Bool :=
  match fr.cells[e]? with
  | none => false
  | some c =>
    every (fun i =>
      let p := fr.start.getD e 0 + 16*i
      let code (b : Label) := (byte fr.data (p + b.val).toUSize).toNat
      let at_ (b : Label) := (byte t.turns (256 * (4*b.val) + code b).toUSize).toNat / 4
      let odd (n : Nat) := n.testBit 0 ^^ n.testBit 1 ^^ n.testBit 2 ^^ n.testBit 3
      let o := odd (at_ 15)
      (List.finRange 16).all fun b => code b < 192 && c.colors.get b == (odd (at_ b) ^^ o) &&
        at_ (c.partners.get b) == 15 - at_ b) (fr.count.getD e 0) 0

def frontierOk (t : Tables) (fr : Frontier) : Bool :=
  everyTask (fun e => match fr.cells[e]? with
    | some c => canonicalOk t.actions c
    | none => true) 255 fr.cells.size && orderedOk fr.cells &&
  everyTask (fun e => fr.count.getD e 0 == 0 || groupOk t fr e) 255 fr.count.size

/-! ### Building the tables -/

def composeRow (x y : Row) : Row := Vector.ofFn fun i => x.get (y.get i)

def inverseRow (r : Row) : Row := Id.run do
  let mut out := r
  for i in List.finRange 64 do out := out.set (r.get i).val i (r.get i).isLt
  return out

/-- Index rows by the images of three stickers of the reference piece. -/
def rowIndex (rows : Array Row) : Std.HashMap Nat Nat := Id.run do
  let mut m := Std.HashMap.emptyWithCapacity 1024
  for i in [0:rows.size] do
    if let some r := rows[i]? then m := m.insert (poseKey r) i
  return m

/-- Images with their inverses, without repetition. -/
def closeTargets (targets : List Row) : Array Row := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut out := #[]
  for r in targets do
    for v in [r, inverseRow r] do
      let k := key v.get
      unless seen.contains k do
        seen := seen.insert k ()
        out := out.push v
  return out

/-- Bit i of the masks for (u, v) tells whether image i can take the piece
with low field v to one with low field u. -/
def makeMasks (images : Array Row) : Array Nat := Id.run do
  let mut masks := Array.replicate 4096 0
  for i in [0:images.size] do
    if let some r := images[i]? then
      for p in List.finRange 16 do
        for a in [0:4] do
          let s := siteOf r (4*p.val)
          let u := s/4 + 16 * (a ^^^ (s%4))
          let at_ := (maskAt u.toUInt64 (p.val + 16*a).toUInt64).toNat + i/48
          masks := masks.modify at_ (· ||| (1 <<< (i%48)))
  return masks

def makeTables (frames rots tails : Array FrameRow) (targets : List Row) : Tables := Id.run do
  let rows := rots.map (·.fwd)
  let index := rowIndex rows
  let mut turns := ByteArray.mk (Array.replicate 16384 0)
  let mut quotient := ByteArray.mk (Array.replicate 65536 0)
  for i in [0:rots.size] do
    if let some x := rots[i]? then
      for s in List.finRange 64 do
        turns := turns.set! (256*s.val + i) (x.fwd.get s).val.toUInt8
      for j in [0:rots.size] do
        if let some y := rows[j]? then
          quotient := quotient.set! (256*i + j) (index.getD (poseKey (composeRow x.bwd y)) 0).toUInt8
  let all := rowIndex (frames.map (·.fwd))
  let mut product := Array.replicate (384*384) 0
  for i in [0:frames.size] do
    for j in [0:frames.size] do
      if let some x := frames[i]? then
        if let some y := frames[j]? then
          product := product.set! (384*i + j) (all.getD (poseKey (composeRow x.fwd y.fwd)) 0)
  let masks := makeMasks (closeTargets targets)
  return { rots := rows, frames, turns, quotient, product, tails
           actions := frames.map rowAction
           tailActions := tails.map rowAction
           masks, inv := makeInv masks }

/-! ### Hints -/

/-- For each cell and frame preserving its color mask, the image pattern. -/
structure Hints where
  /-- A frame taking each mask to its least image. -/
  frame : Array Nat
  image : Std.HashMap UInt64 (Nat × Nat)

def Cell.code (c : Cell) : Nat := bytes c.partners + 256^16 * bits c.colors

/-- A hash key. A collision could only lead to a rejected hint. -/
def Cell.hint (c : Cell) : UInt64 :=
  iter (fun i x => 16*x + (c.partners.toArray.getD i 0).val.toUInt64) 16 0 0 ^^^
    iter (fun i x => 2*x + (if c.colors.toArray.getD i false then 1 else 0)) 16 0 0 * 0x9e3779b97f4a7c15

def invIndex (t : @& Tables) : Array Nat := Id.run do
  let n := t.frames.size
  let mut one := 0
  for i in [0:n] do if t.product.getD (384*i + i) 0 = i then one := i
  let mut inv := Array.replicate n 0
  for i in [0:n] do
    for j in [0:n] do
      if t.product.getD (384*i + j) 0 = one then inv := inv.set! i j
  return inv

def maskColors (m : Nat) : Colors := Vector.ofFn fun i => m.testBit i.val

def makeHints (t : @& Tables) (cells : Array Cell) : Hints := Id.run do
  let mut frame := Array.replicate 65536 0
  for m in [0:32768] do
    let c := maskColors m
    if c.toArray.count true = 8 then
      let mut best := 65536
      for f in [0:t.actions.size] do
        if let some a := t.actions[f]? then
          let v := bits (shiftColor a c)
          if v < best then
            best := v
            frame := frame.set! m f
  let mut image : Std.HashMap UInt64 (Nat × Nat) := Std.HashMap.emptyWithCapacity 1000000
  let mut mask := 0
  let mut ties : Array (Nat × Action) := #[]
  for e in [0:cells.size] do
    let c := cells[e]!
    let m := bits c.colors
    if m ≠ mask then
      mask := m
      ties := #[]
      for f in [0:t.actions.size] do
        if let some a := t.actions[f]? then
          if bits (shiftColor a c.colors) = m then ties := ties.push (f, a)
    for (f, a) in ties do
      image := image.insertIfNew (shift a c).hint (e, f)
  return { frame, image }

def Hints.locate (h : Hints) (t : Tables) (inv : Array Nat) (d : Cell) : Option (Nat × Nat) := do
  let f := h.frame.getD (bits d.colors) 0
  let a ← t.actions[f]?
  let (e, k) ← h.image[(shift a d).hint]?
  return (e, t.product.getD (384 * inv.getD f 0 + k) 0)

/-! ### The ball of midpoints, one letter at a time

`Layers.grow` proposes the next frontier and `layerOk` checks it. A parent p
and a letter z are accepted if some normalized frame image of p z is stored.
Neither the builder nor the choice of frames and groups needs a proof. -/

structure Layers where
  /-- The identity and the letters. -/
  tails : Array FrameRow
  /-- Contribution of a label to the sort key, by its position and two axes. -/
  his : Array Nat
  los : Array Nat
  /-- The same contribution from a stored rotation, at 256*h + u. -/
  rowHi : Array Nat
  rowLo : Array Nat
  /-- For tail z and frame f, 128*k + y such that the image of x z by f is
  the image of x by k followed by y. -/
  swap : Array Nat
  /-- Hints for the group and frame of each cell after a tail. -/
  hop : Array Nat
  /-- The index of each inverse tail. -/
  back : Array Nat
  stabs : Array (List Nat)
  inverse : Array Nat

/-- The identity and letters agree with the given rows, the swaps are right
and equal contributions come from equal rotations. -/
def layersOk (t : Tables) (l : Layers) (letters rotations : List Row) : Bool :=
  letters.all (fun r => l.tails.any fun x => decide (x.fwd = r)) &&
  l.tails.all (fun x => letters.any (fun r => decide (x.fwd = r)) &&
    (List.finRange 64).all fun s => x.bwd.get (x.fwd.get s) == s) &&
  (List.range l.tails.size).all (fun z => (List.range t.frames.size).all fun f =>
    let v := l.swap.getD (384*z + f) 0
    match l.tails[z]?, t.frames[f]?, t.frames[v/128]?, l.tails[v%128]? with
    | some z, some f, some k, some y => (List.finRange 64).all fun s =>
      y.fwd.get (f.fwd.get s) == k.fwd.get (z.fwd.get s)
    | _, _, _, _ => false) &&
  rotations.all fun r => (List.finRange 16).all fun h =>
    let i := (256*h.val + 4*(r.get ⟨4*h.val, by omega⟩).val + (r.get ⟨4*h.val+1, by omega⟩).val % 4).toUSize
    let hi := word l.his i
    let lo := word l.los i
    (List.range 192).all fun u =>
      !(hi == word l.rowHi (256*h.val + u).toUSize && lo == word l.rowLo (256*h.val + u).toUSize) ||
        (List.finRange 4).all fun a =>
          (rotAt t u).get ⟨4*h.val + a.val, by omega⟩ == r.get ⟨4*h.val + a.val, by omega⟩

/-- Sort key of the stored state at q. -/
@[inline] def storedHi (data : @& ByteArray) (q : USize) : UInt64 :=
  let b (i s : USize) := (byte data (q+i) <<< s).toUInt64
  b 8 0 ||| b 9 8 ||| b 10 16 ||| b 11 24 ||| b 12 32 ||| b 13 40 ||| b 14 48 |||
    ((byte data (q+7) >>> 7) <<< 56).toUInt64

@[inline] def storedLo (data : @& ByteArray) (q : USize) : UInt64 :=
  let b (i s : USize) := (byte data (q+i) <<< s).toUInt64
  b 0 0 ||| b 1 8 ||| b 2 16 ||| b 3 24 ||| b 4 32 ||| b 5 40 ||| b 6 48 |||
    ((byte data (q+7) &&& 127) <<< 56).toUInt64

/-- The first of the sorted states from q not below the key. -/
def seek (data : @& ByteArray) (q : USize) (k : Key) : Nat → USize → USize → USize
  | 0, a, _ => a
  | n+1, a, b =>
    if a < b then
      let m := (a+b) >>> 1
      let hi := storedHi data (q + 16*m)
      if hi < k.hi || (hi == k.hi && storedLo data (q + 16*m) < k.lo) then seek data q k n (m+1) b
      else seek data q k n a m
    else a

/-- The record of the parent at p is the state stored at q. -/
def confirm (l : @& Layers) (quotient data next : @& ByteArray) (tab : @& Array Nat)
    (f tail : @& FrameRow) (j p q : USize) : Bool :=
  let row := byte data (p + j) * 256
  every (fun b =>
    let h := siteOf tail.bwd (siteOf f.fwd (4*b)) / 4
    let o := 512 * b.toUSize + 2 * byte quotient (row + byte data (p + b.toUSize))
    let v := byte next (q + h.toUSize)
    let i := (256*h).toUSize + v
    v < 192 && word tab o == word l.rowHi i && word tab (o+1) == word l.rowLo i) 16 0

/-- Every parent of group e followed by tail z has one of the images `cands`
in group e' of the next frontier. -/
def reach (t : @& Tables) (l : @& Layers) (fr new : @& Frontier) (e z e' : Nat) (cands : List Nat) : Bool :=
  let routes := cands.filterMap fun f =>
    let v := l.swap.getD (384*z + f) 0
    match t.frames[v/128]?, l.tails[v%128]? with
    | some k, some y => some (k, y,
      routeTable t l.his l.los k y (rowBytes k.fwd) (Array.replicate 8192 0))
    | _, _ => none
  let s := fr.start.getD e 0
  let s' := new.start.getD e' 0
  let n' := new.count.getD e' 0
  cands.all (· < t.frames.size) && every (fun i =>
    let p := (s + 16*i).toUSize
    routes.any fun (k, y, tab) =>
      let j := (siteOf k.bwd 60 / 4).toUSize
      let m := (seek new.data s'.toUSize (keyAt fr.data t.quotient tab j p) 40 0 n'.toUSize).toNat
      m < n' && confirm l t.quotient fr.data new.data tab k y j p (s' + 16*m).toUSize)
    (fr.count.getD e 0) 0

/-- Group and frames that should make the cell of group e after tail z canonical. -/
def Layers.aim (l : @& Layers) (t : @& Tables) (e z : Nat) : Nat × List Nat :=
  let v := l.hop.getD (128*e + l.back.getD z 0) 0
  let e' := v / 384
  (e', (l.stabs.getD e' []).map fun g => t.product.getD (384*g + l.inverse.getD (v%384) 0) 0)

/-- Check one layer, given the one before. -/
def layerOk (t : @& Tables) (l : @& Layers) (fr new : @& Frontier) : Bool :=
  everyTask (fun e => fr.count.getD e 0 == 0 ||
    (every (fun i => every (fun b => byte fr.data (fr.start.getD e 0 + 16*i + b).toUSize < 192) 16 0)
        (fr.count.getD e 0) 0 &&
      every (fun z => let (e', cands) := l.aim t e z
        reach t l fr new e z e' cands) l.tails.size 0)) 255 fr.count.size

/-- Group e starts with the solved state. -/
def startOk (t : Tables) (fr : Frontier) : Bool :=
  (List.range fr.count.size).any fun e => 0 < fr.count.getD e 0 &&
    (List.finRange 64).all fun s =>
      (rotAt t (byte fr.data (fr.start.getD e 0 + s.val/4).toUSize).toNat).get s == s

/-- Build the ball of radius n, checking every layer. -/
def climb (t : @& Tables) (l : @& Layers) (base : Frontier) (grow : Frontier → Frontier) :
    Nat → Option Frontier
  | 0 => if startOk t base then some base else none
  | n+1 => match climb t l base grow n with
    | none => none
    | some fr =>
      let new := grow fr
      if layerOk t l fr new then some new else none

/-- The frontier of radius m, once all its conditions hold. `codes` lists the
cells that must occur. -/
def prepare (t : @& Tables) (l : @& Layers) (base : Frontier) (grow : Frontier → Frontier) (m total : Nat)
    (frames : Array FrameRow) (acts : Array Action) (words targets letters rotations : List Row)
    (codes : List Nat) : Option Frontier :=
  if tablesOk t frames acts words targets && layersOk t l letters rotations then
    match climb t l base grow m with
    | none => none
    | some fr =>
      if frontierOk t fr && decide (fr.cells.size ≤ total) &&
        decide (fr.cells.toList.map (fun c => bytes c.partners + 256^16 * bits c.colors) = codes)
      then some fr else none
  else none

/-- Search the cells from lo to lo+n-1. Place i of the order is cell
lo + (i * stride) % n. Neighbouring cells are often large together, so a
stride coprime to n spreads them out.

The first `lanes` tasks search the cells marked in `heavy`, one after another
in each task, so at most `lanes` of them are in memory at once. Every other
cell has its own task. The marks affect only time and memory. -/
def rangePass (t : @& Tables) (fr : @& Frontier) (locate : Cell → Option (Nat × Nat))
    (logBins : Nat) (room : Cell → Nat) (heavy : Array Bool) (lanes stride lo n : Nat) : Bool :=
  let stabs := fr.cells.map (stabilizer t)
  let fwds := t.frames.map fun f => rowBytes f.fwd
  let place := fun i => lo + i * stride % n
  let pass := fun i => match fr.cells[place i]? with
    | some c => cellPass t fr locate stabs fwds logBins (room c) c
    | none => true
  let marked := fun i => heavy.getD (place i) false
  Nat.gcd stride n == 1 && lanes != 0 && everyTask (fun j =>
    if j < lanes then every (fun i => !(marked i && i % lanes == j) || pass i) n 0
    else marked (j - lanes) || pass (j - lanes)) 0 (lanes + n)

/-! Construction of the layers, without proofs. -/

/-- Merge sorted runs of the given width. A record is two words. -/
def mergeRuns (a : Array Nat) (n width : Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (2*n)
  let mut s := 0
  while s < n do
    let m := min (s+width) n
    let e := min (m+width) n
    let mut i := s
    let mut j := m
    while i < m || j < e do
      let left := if i < m then
          if j < e then
            let x := recHi a i.toUSize
            let y := recHi a j.toUSize
            x < y || (x == y && recLo a i.toUSize ≤ recLo a j.toUSize)
          else true
        else false
      let r := if left then i else j
      out := (out.push (recHi a r.toUSize).toNat).push (recLo a r.toUSize).toNat
      if left then i := i+1 else j := j+1
    s := e
  return out

def sortRecords (a : Array Nat) : Array Nat := Id.run do
  let n := a.size / 2
  let mut a := a
  let mut w := 1
  while w < n do
    a := mergeRuns a n w
    w := 2*w
  return a

/-- Append the sixteen codes of a record. Label 15 is at home. -/
def pushCodes (out : ByteArray) (home : UInt8) (hi lo : UInt64) : ByteArray :=
  let out := iter (fun i out => out.push (lo >>> (8*i).toUInt64).toUInt8) 7 0 out
  let out := out.push (((lo >>> (56 : UInt64)) &&& (127 : UInt64)) ||| ((hi >>> (56 : UInt64)) <<< (7 : UInt64))).toUInt8
  let out := iter (fun i out => out.push (hi >>> (8*i).toUInt64).toUInt8) 7 0 out
  out.push home

/-- Append distinct sorted records. -/
def pushRecords (out : ByteArray) (home : UInt8) (a : Array Nat) : ByteArray × Nat := Id.run do
  let mut out := out
  let mut n := 0
  for r in [0:a.size/2] do
    let hi := recHi a r.toUSize
    let lo := recLo a r.toUSize
    if r = 0 || recHi a (r-1).toUSize != hi || recLo a (r-1).toUSize != lo then
      out := pushCodes out home hi lo
      n := n+1
  return (out, n)

def homeCode (t : Tables) : Nat :=
  ((List.range 192).find? fun u => (List.finRange 64).all fun s => (rotAt t u).get s == s).getD 0

/-- The least sorted representatives of the states of cell e. -/
def growCell (t : @& Tables) (l : @& Layers) (fwds : @& Array ByteArray) (fr : @& Frontier)
    (home : UInt8) (e : Nat) : Array Nat := Id.run do
  let mut tab := Array.replicate 8192 0
  let mut raw : Array Nat := #[]
  for y in [0:l.tails.size] do
    let v := l.hop.getD (128*e + y) 0
    let s := fr.start.getD (v/384) 0
    let n := fr.count.getD (v/384) 0
    if n > 0 then
      if let some tail := l.tails[y]? then
        for g in l.stabs.getD (v/384) [] do
          let f := t.product.getD (384*(v%384) + g) 0
          if let some fr' := t.frames[f]? then
            tab := routeTable t l.his l.los fr' tail (fwds.getD f ⟨#[]⟩) tab
            let j := (siteOf fr'.bwd 60 / 4).toUSize
            raw := iter (fun i raw =>
              let k := keyAt fr.data t.quotient tab j (s + 16*i).toUSize
              (raw.push k.hi.toNat).push k.lo.toNat) n 0 raw
  let stab := l.stabs.getD e []
  if raw.size > 0 && stab.length > 1 then
    let mut data := ByteArray.emptyWithCapacity (8 * raw.size)
    for r in [0:raw.size/2] do
      data := pushCodes data home (recHi raw r.toUSize) (recLo raw r.toUSize)
    let mut keep := Array.replicate (raw.size/2) true
    for g in stab do
      if let some f := t.frames[g]? then
        if let some id := l.tails[0]? then
          tab := routeTable t l.his l.los f id (fwds.getD g ⟨#[]⟩) tab
          let j := (siteOf f.bwd 60 / 4).toUSize
          for r in [0:raw.size/2] do
            let k := keyAt data t.quotient tab j (16*r).toUSize
            let hi := recHi raw r.toUSize
            if k.hi < hi || (k.hi == hi && k.lo < recLo raw r.toUSize) then keep := keep.set! r false
    let mut least := #[]
    for r in [0:raw.size/2] do
      if keep.getD r false then
        least := (least.push (recHi raw r.toUSize).toNat).push (recLo raw r.toUSize).toNat
    raw := least
  return sortRecords raw

/-- Build the next frontier in blocks of cells. `room` is the expected number of states. -/
def Layers.grow (t : @& Tables) (l : @& Layers) (room : Nat) (fr : Frontier) : Frontier := Id.run do
  let home := (homeCode t).toUInt8
  let fwds := t.frames.map fun f => rowBytes f.fwd
  let n := fr.cells.size
  let block := 64
  let batch := 256
  let mut data := ByteArray.emptyWithCapacity (16 * room)
  let mut start := Array.mkEmpty n
  let mut count := Array.mkEmpty n
  let mut b := 0
  while b * block < n do
    let tasks := (List.range batch).map fun i => Task.spawn fun _ => Id.run do
      let mut out := ByteArray.empty
      let mut sizes := #[]
      for e in [(b+i)*block : min ((b+i+1)*block) n] do
        let (out', size) := pushRecords out home (growCell t l fwds fr home e)
        out := out'
        sizes := sizes.push size
      return (out, sizes)
    for task in tasks do
      let (out, sizes) := task.get
      let mut o := data.size
      for s in sizes do
        start := start.push o
        count := count.push s
        o := o + 16*s
      data := data ++ out
    b := b + batch
  return { data, cells := fr.cells, start, count }

/-- The ball of radius zero. -/
def baseFrontier (t : Tables) (cells : Array Cell) : Frontier :=
  let c : Cell := ⟨Vector.ofFn fun i => oddIdx i ^^ oddIdx 15, Vector.ofFn opp⟩
  { data := ⟨Array.replicate 16 (homeCode t).toUInt8⟩
    cells
    start := Array.replicate cells.size 0
    count := cells.map fun d => if d = c then 1 else 0 }

/-- Two labels at home have the same contribution only for the solved rotation. -/
def packCode (home : Nat) (h u : Nat) (stored : Bool) : Nat × Nat :=
  if h < 7 then (0, u <<< (8*h))
  else if h = 7 then ((u/128) <<< 56, (u%128) <<< 56)
  else if h < 15 then (u <<< (8*(h-8)), 0)
  else if u = home then (0, 0) else (if stored then 2^62 else 2^61, 0)

def makeLayers (t : Tables) (tails : Array FrameRow) (cells : Array Cell)
    (locate : Cell → Option (Nat × Nat)) (inverse : Array Nat) : Layers := Id.run do
  let home := homeCode t
  let mut his := Array.replicate 4096 0
  let mut los := Array.replicate 4096 0
  let mut rowHi := Array.replicate 4096 0
  let mut rowLo := Array.replicate 4096 0
  for u in [0:192] do
    let r := rotAt t u
    for h in [0:16] do
      let i := 256*h + 4 * siteOf r (4*h) + siteOf r (4*h+1) % 4
      let (a, b) := packCode home h u false
      his := his.set! i a
      los := los.set! i b
      let (a, b) := packCode home h u true
      rowHi := rowHi.set! (256*h + u) a
      rowLo := rowLo.set! (256*h + u) b
  let mut tailIndex : Std.HashMap Nat Nat := {}
  for z in [0:tails.size] do
    if let some z' := tails[z]? then tailIndex := tailIndex.insert (key z'.fwd.get) z
  let back := tails.map fun z => tailIndex.getD (key z.bwd.get) 0
  let mut swap := Array.replicate (384 * tails.size) 0
  for z in [0:tails.size] do
    if let some z' := tails[z]? then
      for f in [0:t.frames.size] do
        if let some f' := t.frames[f]? then
          -- k returns the reference piece home after f⁻¹ and z
          let u := poseKey (composeRow z'.fwd f'.bwd)
          let m := (List.range t.frames.size).findSome? fun k => do
            let k' ← t.frames[k]?
            if poseKey k'.bwd = u then some (k, k') else none
          if let some (k, k') := m then
            let y := composeRow k'.fwd (composeRow z'.fwd f'.bwd)
            swap := swap.set! (384*z + f) (128*k + tailIndex.getD (key y.get) 0)
  let acts := tails.map rowAction
  let blocks := (List.range (cells.size / 256 + 1)).map fun b => Task.spawn fun _ => Id.run do
    let mut out : Array Nat := #[]
    for e in [256*b : min (256*(b+1)) cells.size] do
      for y in [0:128] do
        let v := do
          let a ← acts[y]?
          let c ← cells[e]?
          locate (shift a c)
        out := out.push (match v with | some (e', k) => 384*e' + k | none => 0)
    return out
  let hop := blocks.foldl (fun a t => a ++ t.get) (Array.mkEmpty (128 * cells.size))
  let stabs := (List.range (cells.size / 256 + 1)).map (fun b => Task.spawn fun _ =>
    (cells.extract (256*b) (256*(b+1))).map (stabilizer t))
  return { tails, his, los, rowHi, rowLo, swap, hop, back, inverse
           stabs := stabs.foldl (fun a t => a ++ t.get) #[] }

end GodsNumber.STM17.Antipodal
