import STM17.CellEnumeration
import STM17.FrameReduction

/-!
The partition of normalized midpoints by the positions of their home labels.
Restoring the reference piece only changes the output frame. The relative
checkerboard colors and the matching of opposite positions survive that
change, so a frame acts on the cell by relabelling its inputs.
-/

namespace GodsNumber.STM17

open Geometry CubieEncoding

/-- An 18-turn word that solves the witness, as indices into `referenceTurns`.
List products act last letter first, so the first turn applied is 90. -/
def target : List Letter :=
  [14, 39, 25, 44, 74, 76, 48, 72, 8, 83, 67, 10, 15, 62, 77, 21, 9, 90]

namespace Antipodal

def opposite (c : Corner) : Corner := fun a => !(c a)

theorem opposite_frame (f : Frame) (c : Corner) :
    opposite (f.cornerPerm c) = f.cornerPerm (opposite c) := by
  funext a
  simp [opposite]

def pos (x : State) (c : Corner) : Corner := (x.val (c, 0)).1

theorem pos_axis (x : State) (c : Corner) (a : Axis) : (x.val (c, a)).1 = pos x c := by
  obtain ⟨f, _, hf⟩ := reachable_locallyRigid _ x.property c
  rw [pos, hf, hf]
  rfl

theorem pos_mul (x y : State) (c : Corner) : pos (x*y) c = pos x (pos y c) := by
  exact pos_axis x (y.val (c, 0)).1 (y.val (c, 0)).2

@[simp] theorem pos_inv (x : State) (c : Corner) : pos x⁻¹ (pos x c) = c := by
  rw [← pos_mul, inv_mul_cancel]
  rfl

@[simp] theorem inv_pos (x : State) (c : Corner) : pos x (pos x⁻¹ c) = c := by
  rw [← pos_mul, mul_inv_cancel]
  rfl

theorem pos_inj (x : State) : Function.Injective (pos x) :=
  Function.LeftInverse.injective (pos_inv x)

noncomputable def output (f : Frame) (x : State) : Frame :=
  (referencePose (reframeState f x))⁻¹ * f

theorem pos_image (f : Frame) (x : State) (c : Corner) :
    pos (image f x) c = (output f x).cornerPerm (pos x (f.cornerPerm.symm c)) := by
  have h : (output f x).sitePerm = restoreReference (reframeState f x) * f.sitePerm := by
    change Frame.siteHom (_ * _) = _ * Frame.siteHom f
    rw [map_mul, map_inv]
    rfl
  have e : (image f x).val = (output f x).sitePerm * x.val * f.sitePerm⁻¹ := by
    rw [h]
    change restoreReference _ * reframing f x.val = _
    simp [mul_assoc]
  rw [pos, e]
  exact congrArg (output f x).cornerPerm (pos_axis x (f.cornerPerm.symm c) (f.axes.symm 0))

/-- Membership in the other color relative to the reference, and the
home label whose destination is opposite the current destination. -/
@[ext] structure Pattern where
  color : Corner → Bool
  mate : Corner → Corner

def pattern (x : State) : Pattern where
  color c := decide (cornerParity (pos x c) ≠ cornerParity (pos x referenceCorner))
  mate c := pos x⁻¹ (opposite (pos x c))

theorem mate_spec (x : State) (c : Corner) :
    pos x ((pattern x).mate c) = opposite (pos x c) :=
  inv_pos x _

theorem mate_involution (x : State) (c : Corner) :
    (pattern x).mate ((pattern x).mate c) = c := by
  apply pos_inj x
  rw [mate_spec, mate_spec]
  funext a
  simp [opposite]

theorem mate_ne (x : State) (c : Corner) : (pattern x).mate c ≠ c := by
  intro e
  have h := mate_spec x c
  rw [e] at h
  have h0 := congrFun h 0
  simp [opposite] at h0

private theorem diff_iff (x y z : ℤˣ) :
    decide (x ≠ y) = (decide (x ≠ z) ^^ decide (y ≠ z)) := by
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;> decide

def relabel (f : Frame) (p : Pattern) : Pattern where
  color c := p.color (f.cornerPerm.symm c) ^^ p.color (f.cornerPerm.symm referenceCorner)
  mate c := f.cornerPerm (p.mate (f.cornerPerm.symm c))

theorem pattern_image (f : Frame) (x : State) :
    pattern (image f x) = relabel f (pattern x) := by
  apply Pattern.ext
  · funext c
    simp only [pattern, relabel, pos_image, cornerParity_frame, ne_eq, mul_left_inj]
    exact diff_iff _ _ _
  · funext c
    apply pos_inj (image f x)
    rw [mate_spec]
    simp only [relabel, pos_image, Equiv.symm_apply_apply, mate_spec, opposite_frame]

/-- A left factor that preserves opposite positions and relative colors
does not alter any cell, even when orientations are arbitrary. -/
def Preserves (x : State) : Prop :=
  (∀ c, pos x (opposite c) = opposite (pos x c)) ∧
  ∀ c d, cornerParity (pos x c) = cornerParity (pos x d) ↔ cornerParity c = cornerParity d

theorem preserves_image {x : State} (hx : Preserves x) (f : Frame) : Preserves (image f x) := by
  have h (c : Corner) : f.cornerPerm.symm (opposite c) = opposite (f.cornerPerm.symm c) := by
    apply f.cornerPerm.injective
    rw [Equiv.apply_symm_apply, ← opposite_frame, Equiv.apply_symm_apply]
  constructor
  · intro c
    rw [pos_image, h, hx.1, pos_image, opposite_frame]
  · intro c d
    rw [pos_image, pos_image, cornerParity_frame, cornerParity_frame, mul_left_inj, hx.2]
    conv_rhs => rw [← f.cornerPerm.apply_symm_apply c, ← f.cornerPerm.apply_symm_apply d,
      cornerParity_frame, cornerParity_frame, mul_left_inj]

theorem pattern_mul {x : State} (hx : Preserves x) (y : State) :
    pattern (x*y) = pattern y := by
  apply Pattern.ext
  · funext c
    simp only [pattern, pos_mul, ne_eq, hx.2]
  · funext c
    apply pos_inj (x*y)
    rw [mate_spec, pos_mul, pos_mul, mate_spec, hx.1]

/-! ### Checking the particular target on sixteen corners -/

/-- Home-to-position action. Lean checks every entry against the sticker
action of the literal word, independently of the external state encoding. -/
def destination (i : Fin 16) : Fin 16 :=
  (#[0,14,11,12,13,9,10,7,8,5,6,2,3,4,1,15] : Array (Fin 16)).getD i.val 0

def firstSite (i : Fin 16) : Site := ⟨4*i.val, by omega⟩

theorem target_sites : ∀ i : Fin 16, (siteFromIndex (wordSite target (firstSite i))).1 =
    cornerFromIndex (destination i) := by decide +kernel

theorem target_pos (i : Fin 16) :
    pos (endpoint target) (cornerFromIndex i) = cornerFromIndex (destination i) := by
  have e : siteFromIndex (firstSite i) = (cornerFromIndex i, 0) := by
    revert i
    decide +kernel
  have h := wordPerm_site target (firstSite i)
  rw [e] at h
  exact (congrArg Prod.fst h).trans (target_sites i)

theorem target_preserves : Preserves (endpoint target) := by
  have hc : ∀ i : Fin 16, cornerParity (cornerFromIndex (destination i)) =
      cornerParity (cornerFromIndex i) := by decide +kernel
  have ho : ∀ i : Fin 16, cornerFromIndex (destination (cornerToIndex
      (opposite (cornerFromIndex i)))) = opposite (cornerFromIndex (destination i)) := by
    decide +kernel
  have pos' (c : Corner) :
      pos (endpoint target) c = cornerFromIndex (destination (cornerToIndex c)) := by
    have h := target_pos (cornerToIndex c)
    have eq : cornerFromIndex (cornerToIndex c) = c := cornerIndexEquiv.apply_symm_apply c
    rwa [eq] at h
  constructor
  · intro c
    obtain ⟨i, rfl⟩ := cornerIndexEquiv.surjective c
    change pos _ (opposite (cornerFromIndex i)) = opposite (pos _ (cornerFromIndex i))
    rw [pos', target_pos, ho]
  · intro c d
    obtain ⟨i, rfl⟩ := cornerIndexEquiv.surjective c
    obtain ⟨j, rfl⟩ := cornerIndexEquiv.surjective d
    change cornerParity (pos _ (cornerFromIndex i)) = cornerParity (pos _ (cornerFromIndex j)) ↔ _
    rw [target_pos, target_pos, hc, hc]
    rfl

theorem target_stable (f : Frame) (y : State) :
    pattern (image f (endpoint target) * y) = pattern y :=
  pattern_mul (preserves_image target_preserves f) y

/-! ### Canonical cells and exact keys -/

theorem digits_lt {b : Nat} (f : Fin 16 → Fin b) (l : List (Fin 16)) :
    digits f l < b ^ l.length := by
  induction l with
  | nil => simp [digits]
  | cons i is ih =>
    rw [List.length_cons, pow_succ', digits]
    have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at h
    have := (f i).isLt
    omega

theorem digits_inj {b : Nat} {f g : Fin 16 → Fin b} (l : List (Fin 16))
    (eq : digits f l = digits g l) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [digits] at eq
    have first := congrArg (· % b) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f i).isLt,
      Nat.mod_eq_of_lt (g i).isLt] at first
    have tail := Nat.mul_left_cancel (Nat.zero_le _ |>.trans_lt (f i).isLt)
      (Nat.add_left_cancel (first ▸ eq : (g i).val + b * digits f is = _))
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Fin.ext first
    · exact ih tail j hj

def colorDigit (p : Pattern) (i : Fin 16) : Fin 2 :=
  if p.color (cornerFromIndex i) then 1 else 0

def mateDigit (p : Pattern) (i : Fin 16) : Fin 256 :=
  (cornerToIndex (p.mate (cornerFromIndex i))).castLE (by decide)

def mask (p : Pattern) := digits (colorDigit p) (List.finRange 16)
def matching (p : Pattern) := digits (mateDigit p) (List.finRange 16)

/-- Compare masks first, then the 16 little-endian partner bytes. -/
def code (p : Pattern) : Nat := matching p + 256^16 * mask p

theorem matching_lt (p : Pattern) : matching p < 256^16 := by
  simpa only [matching, List.length_finRange] using digits_lt (mateDigit p) (List.finRange 16)

theorem code_injective : Function.Injective code := by
  intro p q h
  unfold code at h
  have low := congrArg (· % 256^16) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (matching_lt p),
    Nat.mod_eq_of_lt (matching_lt q)] at low
  rw [low] at h
  have high : mask p = mask q := Nat.mul_left_cancel (by decide : 0 < 256^16)
    (Nat.add_left_cancel h)
  apply Pattern.ext
  · funext c
    obtain ⟨i, rfl⟩ := cornerIndexEquiv.surjective c
    have hc := digits_inj (f := colorDigit p) (g := colorDigit q) _
      high i (List.mem_finRange i)
    change p.color (cornerFromIndex i) = q.color (cornerFromIndex i)
    unfold colorDigit at hc
    cases hp : p.color (cornerFromIndex i) <;> cases hq : q.color (cornerFromIndex i) <;>
      simp_all
  · funext c
    obtain ⟨i, rfl⟩ := cornerIndexEquiv.surjective c
    have hm := digits_inj (f := mateDigit p) (g := mateDigit q) _
      low i (List.mem_finRange i)
    apply cornerIndexEquiv.symm.injective
    have hval := congrArg Fin.val hm
    exact Fin.ext hval

def canonical : Set Pattern := {p | ∀ f : Frame, code p ≤ code (relabel f p)}

theorem choose_image (y : State) : ∃ f, pattern (image f y) ∈ canonical := by
  classical
  have ex : ∃ n : Nat, ∃ f : Frame, code (pattern (image f y)) = n :=
    ⟨_, 1, rfl⟩
  obtain ⟨f, hf⟩ := Nat.find_spec ex
  refine ⟨f, fun g => ?_⟩
  rw [hf, ← pattern_image, image_comp]
  exact Nat.find_min' ex ⟨g*f, rfl⟩

/-- The pairwise obligation for one frontier used on both sides of the meeting.
Both representatives may be the same, and both frames range over all ties. -/
def NoMatch (s : Set State) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a b, pattern (image b y) ∈ canonical →
    code (pattern (image a x)) = code (pattern (image b y)) →
    ∀ k, image a x ≠ image k (endpoint target) * image b y

theorem exclusion_within {s : Set State} {n : Nat} (cover : Covers s n) (miss : NoMatch s) :
    ¬STMWithin (n+n) (wordPerm target) := by
  apply reduced_cells_sound cover cover pattern canonical (fun y _ => choose_image y)
    (fun k y _ => target_stable k y)
  exact fun x hx y hy a b hb he => miss x hx y hy a b hb (congrArg code he)

end Antipodal
end GodsNumber.STM17
