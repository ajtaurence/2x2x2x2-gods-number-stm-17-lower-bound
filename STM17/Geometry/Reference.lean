module

public import STM17.Geometry.Symmetry

@[expose] public section

/-!
Every reachable piece carries a proper rigid frame.  This supplies an actual
free restorer for the reference piece, rather than assuming one exists.
-/

namespace GodsNumber.Geometry

/-- Each original piece moves as one proper rigid body, including its stickers. -/
def LocallyRigid (g : StickerPerm) : Prop :=
  ∀ c : Corner, ∃ f ∈ Frame.proper, ∀ a : Axis, g (c, a) = f.sitePerm (c, a)

theorem locallyRigid_one : LocallyRigid 1 := by
  intro c
  refine ⟨1, Frame.proper.one_mem, ?_⟩
  intro a
  exact congrArg (fun p : StickerPerm => p (c, a)) Frame.siteHom.map_one.symm

theorem locallyRigid_mul (g h : StickerPerm) (hg : LocallyRigid g) (hh : LocallyRigid h) :
    LocallyRigid (g * h) := by
  intro c
  obtain ⟨f, hf, hfc⟩ := hh c
  obtain ⟨r, hr, hrc⟩ := hg (f.cornerPerm c)
  refine ⟨r * f, Frame.proper.mul_mem hr hf, ?_⟩
  intro a
  calc
    (g * h) (c, a) = g (f.sitePerm (c, a)) := by rw [Equiv.Perm.mul_apply, hfc]
    _ = r.sitePerm (f.sitePerm (c, a)) := hrc (f.axes a)
    _ = (r * f).sitePerm (c, a) :=
      (congrArg (fun p : StickerPerm => p (c, a)) (Frame.siteHom.map_mul r f)).symm

theorem locallyRigid_inv (g : StickerPerm) (hg : LocallyRigid g) : LocallyRigid g⁻¹ := by
  intro c
  let y := g⁻¹ (c, (0 : Axis))
  obtain ⟨f, hf, hfc⟩ := hg y.1
  have hy : g (y.1, y.2) = (c, (0 : Axis)) := by
    change g (g⁻¹ (c, (0 : Axis))) = _
    simp
  have hc : f.cornerPerm y.1 = c :=
    congrArg Prod.fst ((hfc y.2).symm.trans hy)
  refine ⟨f⁻¹, Frame.proper.inv_mem hf, ?_⟩
  intro a
  have hpre : g (y.1, f.axes.symm a) = (c, a) := by
    rw [hfc, Frame.sitePerm_apply, hc, Equiv.apply_symm_apply]
  have hgpre : g⁻¹ (c, a) = (y.1, f.axes.symm a) := by
    apply g.injective
    simpa using hpre.symm
  have hfpre : f.sitePerm⁻¹ (c, a) = (y.1, f.axes.symm a) := by
    apply f.sitePerm.injective
    simp [hc]
  calc
    g⁻¹ (c, a) = (y.1, f.axes.symm a) := hgpre
    _ = f.sitePerm⁻¹ (c, a) := hfpre.symm
    _ = (f⁻¹).sitePerm (c, a) :=
      (congrArg (fun p : StickerPerm => p (c, a)) (Frame.siteHom.map_inv f)).symm

theorem locallyRigid_move (t : CellTurn) : LocallyRigid t.perm := by
  intro c
  by_cases hc : Incident c t.face
  · exact ⟨t.spin, t.proper, fun a => by simp [hc]⟩
  · refine ⟨1, Frame.proper.one_mem, ?_⟩
    intro a
    rw [CellTurn.perm_apply, ite_eq_right_iff.mpr (fun h => (hc h).elim)]
    exact congrArg (fun p : StickerPerm => p (c, a)) Frame.siteHom.map_one.symm

/-- Legal turns and free rotations cannot tear apart or reflect an individual piece. -/
theorem reachable_locallyRigid (g : StickerPerm) (hg : g ∈ puzzleGroup) : LocallyRigid g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨t, rfl⟩ := hx
      exact locallyRigid_move t
    · obtain ⟨f, hf, rfl⟩ := hx
      exact fun _ => ⟨f, hf, fun _ => rfl⟩
  | one => exact locallyRigid_one
  | mul x y _ _ hx hy => exact locallyRigid_mul x y hx hy
  | inv x _ hx => exact locallyRigid_inv x hx

/-- The geometric corner (-X,-Y,-Z,+W), numbered 15 by the reference software. -/
def referenceCorner : Corner := fun a => decide (a = 3)

def FixesReference (g : StickerPerm) : Prop :=
  ∀ a : Axis, g (referenceCorner, a) = (referenceCorner, a)

/-- Select the geometric pose of the reference piece, not a table entry. -/
noncomputable def referencePose (g : State) : Frame :=
  Classical.choose (reachable_locallyRigid g g.property referenceCorner)

theorem referencePose_spec (g : State) : referencePose g ∈ Frame.proper ∧
    ∀ a, g.val (referenceCorner, a) = (referencePose g).sitePerm (referenceCorner, a) :=
  Classical.choose_spec (reachable_locallyRigid g g.property referenceCorner)

/-- Rotate the entire puzzle by the inverse of the reference piece's pose. -/
noncomputable def restoreReference (g : State) : StickerPerm := (referencePose g).sitePerm⁻¹

theorem restoreReference_mem (g : State) : restoreReference g ∈ rotations := by
  apply rotations.inv_mem
  exact ⟨referencePose g, (referencePose_spec g).1, rfl⟩

noncomputable def normalize (g : State) : State :=
  ⟨restoreReference g * g.val, puzzleGroup.mul_mem
    (Subgroup.subset_closure (Or.inr (restoreReference_mem g))) g.property⟩

theorem normalize_fixes_reference (g : State) : FixesReference (normalize g).val := by
  intro a
  change (referencePose g).sitePerm⁻¹ (g.val (referenceCorner, a)) = _
  rw [(referencePose_spec g).2 a]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

theorem referencePose_eq_one (g : State) (hg : FixesReference g.val) : referencePose g = 1 := by
  apply Frame.determined_at (referencePose g) 1 referenceCorner
  intro a
  rw [← (referencePose_spec g).2 a, hg a]
  exact congrArg (fun p : StickerPerm => p (referenceCorner, a)) Frame.siteHom.map_one.symm

/-- The geometric normalization leaves already-normalized states unchanged. -/
theorem normalize_of_fixed (g : State) (hg : FixesReference g.val) : normalize g = g := by
  apply Subtype.ext
  change (referencePose g).sitePerm⁻¹ * g.val = g.val
  rw [referencePose_eq_one g hg]
  have hi : (1 : Frame).sitePerm = 1 := Frame.siteHom.map_one
  rw [hi]
  simp

theorem normalize_idempotent (g : State) : normalize (normalize g) = normalize g :=
  normalize_of_fixed (normalize g) (normalize_fixes_reference g)

def rotateState (f : Frame) (hf : f ∈ Frame.proper) (g : State) : State :=
  ⟨f.sitePerm * g.val, puzzleGroup.mul_mem
    (Subgroup.subset_closure (Or.inr ⟨f, hf, rfl⟩)) g.property⟩

theorem referencePose_rotate (f : Frame) (hf : f ∈ Frame.proper) (g : State) :
    referencePose (rotateState f hf g) = f * referencePose g := by
  apply Frame.determined_at _ _ referenceCorner
  intro a
  rw [← (referencePose_spec (rotateState f hf g)).2 a]
  change (f.sitePerm * g.val) (referenceCorner, a) = _
  rw [Equiv.Perm.mul_apply, (referencePose_spec g).2 a]
  exact (congrArg (fun p : StickerPerm => p (referenceCorner, a))
    (Frame.siteHom.map_mul f (referencePose g))).symm

/-- All global proper orientations of one state have the same fixed-reference form. -/
theorem normalize_rotate (f : Frame) (hf : f ∈ Frame.proper) (g : State) :
    normalize (rotateState f hf g) = normalize g := by
  apply Subtype.ext
  change (referencePose (rotateState f hf g)).sitePerm⁻¹ * (f.sitePerm * g.val) =
    (referencePose g).sitePerm⁻¹ * g.val
  rw [referencePose_rotate]
  have hm : (f * referencePose g).sitePerm = f.sitePerm * (referencePose g).sitePerm :=
    Frame.siteHom.map_mul f (referencePose g)
  rw [hm]
  simp [mul_assoc]

/-- Fixing the reference piece changes no STM bound. -/
theorem stm_normalize_iff (g : State) (n : ℕ) :
    STMWithin n (normalize g).val ↔ STMWithin n g.val :=
  free_left_iff rotations_normalize_moves (restoreReference_mem g)

def reframeState (f : Frame) (g : State) : State :=
  ⟨reframing f g.val, reframing_reachable f g.val g.property⟩

/-- All signed symmetries survive fixing the reference piece and restoring it. -/
theorem stm_normalize_reframe_iff (f : Frame) (g : State) (n : ℕ) :
    STMWithin n (normalize (reframeState f g)).val ↔ STMWithin n g.val :=
  (stm_normalize_iff (reframeState f g) n).trans (stm_reframing_iff f n g.val)

/-- Inversion also survives reference restoration. -/
theorem stm_normalize_inverse_iff (g : State) (n : ℕ) :
    STMWithin n (normalize g⁻¹).val ↔ STMWithin n g.val :=
  (stm_normalize_iff g⁻¹ n).trans (stm_inverse_iff n g.val)

end GodsNumber.Geometry
