/-!
Executable enumeration of the two-stage canonical cells and frame images of
sticker rows. This module depends only on Init so that it can be compiled
without linking Mathlib. `CellCatalog` connects it to the puzzle.
-/
namespace GodsNumber.STM17

/-- The 92 turns that fix the reference piece, in the order of `ReferenceTurns`. -/
abbrev Letter := Fin 92
/-- The 64 sticker sites, numbered as in `CubieEncoding`. -/
abbrev Site := Fin 64
/-- A permutation of the sticker sites, by the image of each site. -/
abbrev Row := Vector Site 64

/-- A 63-bit hash of a row, from two stickers per corner. It is used only to
remove repetitions while building tables. -/
@[inline] def mixPair (f : Site → Site) (h : UInt64) (i j : Site) : UInt64 :=
  (h ^^^ ((UInt64.ofNat (f i).val <<< 6) ||| UInt64.ofNat (f j).val)) * 0x9e3779b97f4a7c15

@[inline] def key (f : Site → Site) : Nat :=
  let h := mixPair f 0x243f6a8885a308d3 ⟨0, by decide⟩ ⟨1, by decide⟩
  let h := mixPair f h ⟨4, by decide⟩ ⟨5, by decide⟩
  let h := mixPair f h ⟨8, by decide⟩ ⟨9, by decide⟩
  let h := mixPair f h ⟨12, by decide⟩ ⟨13, by decide⟩
  let h := mixPair f h ⟨16, by decide⟩ ⟨17, by decide⟩
  let h := mixPair f h ⟨20, by decide⟩ ⟨21, by decide⟩
  let h := mixPair f h ⟨24, by decide⟩ ⟨25, by decide⟩
  let h := mixPair f h ⟨28, by decide⟩ ⟨29, by decide⟩
  let h := mixPair f h ⟨32, by decide⟩ ⟨33, by decide⟩
  let h := mixPair f h ⟨36, by decide⟩ ⟨37, by decide⟩
  let h := mixPair f h ⟨40, by decide⟩ ⟨41, by decide⟩
  let h := mixPair f h ⟨44, by decide⟩ ⟨45, by decide⟩
  let h := mixPair f h ⟨48, by decide⟩ ⟨49, by decide⟩
  let h := mixPair f h ⟨52, by decide⟩ ⟨53, by decide⟩
  let h := mixPair f h ⟨56, by decide⟩ ⟨57, by decide⟩
  let h := mixPair f h ⟨60, by decide⟩ ⟨61, by decide⟩
  ((h ^^^ (h >>> 32)) >>> 1).toNat

end GodsNumber.STM17

namespace GodsNumber.STM17.Antipodal

abbrev Label := Fin 16
abbrev Colors := Vector Bool 16
abbrev Partners := Vector Label 16

structure Action where
  forward : Partners
  backward : Partners
deriving DecidableEq

/-- Pack the first entry in the least significant digit. -/
def digits {b : Nat} (f : Fin 16 → Fin b) : List (Fin 16) → Nat
  | [] => 0
  | i :: is => (f i).val + b * digits f is

def bits (c : Colors) : Nat :=
  digits (b := 2) (fun i => if c.get i then 1 else 0) (List.finRange 16)

def bytes (m : Partners) : Nat :=
  digits (b := 256) (fun i => (m.get i).castLE (by decide)) (List.finRange 16)

def shiftColor (f : Action) (c : Colors) : Colors :=
  let change := c.get (f.backward.get 15)
  Vector.ofFn fun i => c.get (f.backward.get i) ^^ change

def shiftMate (f : Action) (m : Partners) : Partners :=
  Vector.ofFn fun i => f.forward.get (m.get (f.backward.get i))

/-- Pair the first remaining label with each possible partner of its color. -/
def pairings (c : Colors) : Nat → List Label → List Partners
  | 0, _ => [Vector.ofFn id]
  | _+1, [] => [Vector.ofFn id]
  | n+1, a :: rest =>
    rest.flatMap fun b =>
      if c.get a = c.get b then
        (pairings c n (rest.filter (· != b))).map fun m =>
          Vector.ofFn fun i => if i = a then b else if i = b then a else m.get i
      else []

/-- A smaller color mask rules out a cell irrespective of its matching.
Only the stabilizer of a minimal mask needs to compare partner bytes. -/
def minimal (fs : List Action) (c : Colors) : Bool :=
  let mask := bits c
  fs.all fun f => mask ≤ bits (shiftColor f c)

def tied (fs : List Action) (c : Colors) : List Action :=
  let mask := bits c
  fs.filter fun f => bits (shiftColor f c) == mask

def cellsAt (fs : List Action) (c : Colors) : List Nat :=
  let ties := tied fs c
  let high := 256^16 * bits c
  (pairings c 16 (List.finRange 16)).filterMap fun m =>
    let low := bytes m
    if ties.all (fun f => low ≤ bytes (shiftMate f m)) then some (low + high) else none

def enumerate (fs : List Action) (colors : List Colors) : List Nat :=
  (colors.filter (minimal fs)).flatMap (cellsAt fs)


/-! ### Searching one cell

A state is a sticker row. A frame is given by the rows of its site
permutation and of the inverse. The pose of the reference piece is
looked up by the images of three reference stickers and confirmed on
all four. A failed lookup falls back to a scan, so the index needs
no proof. -/

structure FrameRow where
  fwd : Row
  bwd : Row
deriving Inhabited, DecidableEq

def refSite (a : Fin 4) : Site := ⟨60 + a.val, by omega⟩

def conj (f : FrameRow) (r : Row) : Row := Vector.ofFn fun i => f.fwd.get (r.get (f.bwd.get i))

def poseKey (r : Row) : Nat := (r.get (refSite 0)).val * 4096 + (r.get (refSite 1)).val * 64 +
  (r.get (refSite 2)).val

def matchesPose (r : Row) (q : FrameRow) : Bool :=
  (List.finRange 4).all fun a => q.fwd.get (refSite a) == r.get (refSite a)

structure Frames where
  rows : Array FrameRow
  index : Array Nat

def Frames.ofRows (rows : Array FrameRow) : Frames where
  rows := rows
  index := (List.range rows.size).foldl (fun t i =>
    t.set! (poseKey (rows[i]!.fwd)) (i+1)) (Array.replicate 262144 0)

def pose (fs : Frames) (r : Row) : Option FrameRow :=
  match fs.rows[fs.index[poseKey r]! - 1]? with
  | some q => if matchesPose r q then some q else fs.rows.find? (matchesPose r)
  | none => fs.rows.find? (matchesPose r)

/-- Reframe, then rotate the reference piece home. -/
def imageRow (fs : Frames) (f : FrameRow) (r : Row) : Row :=
  let s := conj f r
  match pose fs s with
  | some q => Vector.ofFn fun i => q.bwd.get (s.get i)
  | none => s

def posIdx (r : Row) (i : Label) : Label :=
  ⟨(r.get ⟨4 * i.val, by omega⟩).val / 4, by have := (r.get ⟨4 * i.val, by omega⟩).isLt; omega⟩

def oddIdx (j : Label) : Bool :=
  j.val.testBit 0 ^^ j.val.testBit 1 ^^ j.val.testBit 2 ^^ j.val.testBit 3

def colorsRow (r : Row) : Colors := Vector.ofFn fun i => oddIdx (posIdx r i) ^^ oddIdx (posIdx r 15)

def invRow (r : Row) : Vector Label 16 :=
  Vector.ofFn fun p => ((List.finRange 16).find? fun j => posIdx r j == p).getD 0

def partnersRow (r : Row) : Partners :=
  let inv := invRow r
  Vector.ofFn fun i => inv.get ⟨15 - (posIdx r i).val, by omega⟩

def rowCode (r : Row) : Nat := bytes (partnersRow r) + 256^16 * bits (colorsRow r)

end GodsNumber.STM17.Antipodal
