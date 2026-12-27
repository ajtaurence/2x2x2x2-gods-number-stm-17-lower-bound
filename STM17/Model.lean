module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Equiv.Basic

@[expose] public section

/-!
The definition of the 2×2×2×2 puzzle and the statement of its 17 STM lower bound.

`false` is the negative side and `true` is the positive side. Multiplication of
frames and sticker permutations applies the right factor first.
-/

namespace GodsNumber.Geometry

/-! ### Sticker sites and rigid motion -/

abbrev Axis := Fin 4
abbrev Corner := Axis → Bool

/-- A cubical cell is specified by an axis and a choice of side. -/
abbrev Face := Axis × Bool

/-- A sticker site is a corner together with one of its outward normal axes.
The corner supplies the sign of that normal. -/
abbrev StickerSite := Corner × Axis

/-- A signed coordinate permutation.  `flip` is indexed by the input axis. -/
@[ext] structure Frame where
  axes : Equiv.Perm Axis
  flip : Axis → Bool

namespace Frame

instance : One Frame := ⟨⟨1, fun _ => false⟩⟩
instance : Mul Frame := ⟨fun f g =>
  ⟨f.axes * g.axes, fun a => g.flip a ^^ f.flip (g.axes a)⟩⟩
instance : Inv Frame := ⟨fun f =>
  ⟨f.axes⁻¹, fun a => f.flip (f.axes.symm a)⟩⟩

@[simp] theorem one_axes : (1 : Frame).axes = 1 := rfl
@[simp] theorem one_flip (a : Axis) : (1 : Frame).flip a = false := rfl
@[simp] theorem mul_axes (f g : Frame) : (f * g).axes = f.axes * g.axes := rfl
@[simp] theorem mul_flip (f g : Frame) (a : Axis) :
    (f * g).flip a = (g.flip a ^^ f.flip (g.axes a)) := rfl
@[simp] theorem inv_axes (f : Frame) : (f⁻¹).axes = f.axes⁻¹ := rfl
@[simp] theorem inv_flip (f : Frame) (a : Axis) :
    (f⁻¹).flip a = f.flip (f.axes.symm a) := rfl

instance : Group Frame where
  mul_assoc f g h := by
    apply Frame.ext
    · exact mul_assoc _ _ _
    · funext a; simp
  one_mul f := by ext a <;> simp
  mul_one f := by ext a <;> simp
  inv_mul_cancel f := by ext a <;> simp

/-- Apply a frame to a signed coordinate face. -/
def facePerm (f : Frame) : Equiv.Perm Face where
  toFun x := (f.axes x.1, x.2 ^^ f.flip x.1)
  invFun x := (f.axes.symm x.1, x.2 ^^ f.flip (f.axes.symm x.1))
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem facePerm_apply (f : Frame) (a : Axis) (b : Bool) :
    f.facePerm (a, b) = (f.axes a, b ^^ f.flip a) := rfl

/-- The output coordinate reads the input at the inverse-permuted axis. -/
def cornerPerm (f : Frame) : Equiv.Perm Corner where
  toFun c a := c (f.axes.symm a) ^^ f.flip (f.axes.symm a)
  invFun c a := c (f.axes a) ^^ f.flip a
  left_inv c := by funext a; simp
  right_inv c := by funext a; simp

@[simp] theorem cornerPerm_apply (f : Frame) (c : Corner) (a : Axis) :
    f.cornerPerm c a = (c (f.axes.symm a) ^^ f.flip (f.axes.symm a)) := rfl

def cornerHom : Frame →* Equiv.Perm Corner where
  toFun := cornerPerm
  map_one' := by ext c a; simp [cornerPerm, ← Equiv.Perm.inv_def]
  map_mul' f g := by ext c a; simp [cornerPerm, ← Equiv.Perm.inv_def]

/-- The corner and its sticker normal undergo the same rigid motion. -/
def sitePerm (f : Frame) : Equiv.Perm StickerSite :=
  f.cornerPerm.prodCongr f.axes

@[simp] theorem sitePerm_apply (f : Frame) (c : Corner) (a : Axis) :
    f.sitePerm (c, a) = (f.cornerPerm c, f.axes a) := rfl

def siteHom : Frame →* Equiv.Perm StickerSite where
  toFun := sitePerm
  map_one' := by ext x <;> simp [sitePerm, cornerPerm, ← Equiv.Perm.inv_def]
  map_mul' f g := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · exact congrArg (fun e : Equiv.Perm Corner => e x.1) (cornerHom.map_mul f g)
    · rfl

/-- The sign of a coordinate reflection, as a unit of the integers. -/
def flipSign (b : Bool) : ℤˣ := if b then -1 else 1

@[simp] theorem flipSign_false : flipSign false = 1 := rfl
@[simp] theorem flipSign_xor (b c : Bool) :
    flipSign (b ^^ c) = flipSign b * flipSign c := by
  cases b <;> cases c <;> simp [flipSign]

/-- Determinant of the signed permutation matrix. -/
def determinant (f : Frame) : ℤˣ := f.axes.sign * ∏ a, flipSign (f.flip a)

def detHom : Frame →* ℤˣ where
  toFun := determinant
  map_one' := by simp [determinant]
  map_mul' f g := by
    simp only [determinant, mul_axes, mul_flip, Equiv.Perm.sign_mul, flipSign_xor,
      Finset.prod_mul_distrib]
    have reindex : (∏ a, flipSign (f.flip (g.axes a))) = ∏ a, flipSign (f.flip a) :=
      Equiv.prod_comp g.axes (fun a => flipSign (f.flip a))
    rw [reindex]
    ac_rfl

/-- Orientation-preserving rigid frames.  Reflections remain in `Frame`. -/
def proper : Subgroup Frame := detHom.ker

end Frame

/-- A corner lies on the selected cubical cell of the tesseract. -/
def Incident (c : Corner) (face : Face) : Prop := c face.1 = face.2

instance (c : Corner) (face : Face) : Decidable (Incident c face) :=
  inferInstanceAs (Decidable (c face.1 = face.2))

/-- Signed coordinate isometries preserve cell membership. -/
theorem incident_frame (f : Frame) (c : Corner) (face : Face) :
    Incident (f.cornerPerm c) (f.facePerm face) ↔ Incident c face := by
  simp [Incident, Frame.facePerm]

end GodsNumber.Geometry

namespace GodsNumber

variable {X : Type*}

/-- Apply `q` inside `P`; fix everything outside it. -/
def invariantPart (q : Equiv.Perm X) (P : X → Prop) [DecidablePred P]
    (h : ∀ x, P (q x) ↔ P x) : Equiv.Perm X where
  toFun x := if P x then q x else x
  invFun x := if P x then q⁻¹ x else x
  left_inv x := by
    by_cases hx : P x
    · simp [hx, (h x).mpr hx]
    · simp [hx]
  right_inv x := by
    by_cases hx : P x
    · have hix : P (q⁻¹ x) := (h (q⁻¹ x)).mp (by simpa using hx)
      simp only [Equiv.Perm.inv_def] at hix
      simp [hx, hix]
    · simp [hx]

end GodsNumber

namespace GodsNumber.Geometry

/-! ### Cell turns, free rotations and reachable states -/

structure CellTurn where
  face : Face
  spin : Frame
  proper : spin ∈ Frame.proper
  fixes : spin.facePerm face = face
  nontrivial : spin ≠ 1

namespace CellTurn

/-- The selected cell is invariant under its rigid spin. -/
theorem preserves (t : CellTurn) (x : StickerSite) :
    Incident (t.spin.sitePerm x).1 t.face ↔ Incident x.1 t.face := by
  simpa [Frame.sitePerm, t.fixes] using incident_frame t.spin x.1 t.face

/-- This is the actual action of one charged move on the 64 sticker sites. -/
def perm (t : CellTurn) : Equiv.Perm StickerSite :=
  invariantPart t.spin.sitePerm (fun x => Incident x.1 t.face) t.preserves

end CellTurn

abbrev StickerPerm := Equiv.Perm StickerSite

/-- All nontrivial rigid turns of one cell; each letter has unit STM cost. -/
def moves : Set StickerPerm := Set.range CellTurn.perm

/-- Whole-puzzle proper rotations have zero STM cost. -/
def rotations : Subgroup StickerPerm := Frame.proper.map Frame.siteHom

/-- The physical puzzle group, including its free choice of global frame. -/
def puzzleGroup : Subgroup StickerPerm := Subgroup.closure (moves ∪ (rotations : Set StickerPerm))

/-- A reachable permutation of the labelled sticker sites. -/
abbrev State := puzzleGroup

end GodsNumber.Geometry

namespace GodsNumber

variable {G : Type*} [Group G]

/-! ### The slice-turn metric -/

def WordOK (S : Set G) (w : List G) : Prop := ∀ x ∈ w, x ∈ S

def WordBound (S : Set G) (n : ℕ) (g : G) : Prop :=
  ∃ w : List G, WordOK S w ∧ w.length ≤ n ∧ w.prod = g

/-- A charged word reaches the state up to one free right rotation. -/
def FreeBound (S : Set G) (R : Subgroup G) (n : ℕ) (g : G) : Prop :=
  ∃ r ∈ R, WordBound S n (g * r)

end GodsNumber

namespace GodsNumber.Geometry

/-- At most `n` charged cell turns, up to a free whole-puzzle rotation. -/
def STMWithin (n : ℕ) (g : StickerPerm) : Prop := FreeBound moves rotations n g

end GodsNumber.Geometry

namespace GodsNumber.STM17

open Geometry

/-- Some reachable 2×2×2×2 state needs at least 17 slice turns, with
whole-puzzle proper rotations free. -/
def LowerBound : Prop := ∃ g : State, ¬STMWithin 16 g.val

end GodsNumber.STM17
