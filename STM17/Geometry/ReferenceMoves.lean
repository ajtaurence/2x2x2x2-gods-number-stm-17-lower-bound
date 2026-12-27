module

public import STM17.Geometry.Reference

@[expose] public section

/-!
Geometric justification for the fixed-reference alphabet.  A cell turn that
touches the reference piece can be replaced by the inverse turn of the
opposite cell and one free global rotation. No move table is used here.
-/

namespace GodsNumber.Geometry

def oppositeFace (f : Face) : Face := (f.1, !f.2)

theorem incident_opposite (c : Corner) (f : Face) :
    Incident c (oppositeFace f) ↔ ¬Incident c f := by
  cases h : c f.1 <;> cases hb : f.2 <;> simp [Incident, oppositeFace, h, hb]

theorem frame_opposite (s : Frame) (f : Face) :
    s.facePerm (oppositeFace f) = oppositeFace (s.facePerm f) := by
  apply Prod.ext
  · rfl
  · change ((!f.2) ^^ s.flip f.1) = !(f.2 ^^ s.flip f.1)
    exact Bool.not_xor _ _

def CellTurn.complement (t : CellTurn) : CellTurn where
  face := oppositeFace t.face
  spin := t.spin
  proper := t.proper
  fixes := by rw [frame_opposite, t.fixes]
  nontrivial := t.nontrivial

/-- Applying the inverse global spin leaves only an inverse opposite-cell turn. -/
theorem CellTurn.remove_global_spin (t : CellTurn) :
    t.spin.sitePerm⁻¹ * t.perm = t.inverse.complement.perm := by
  apply Equiv.ext
  intro x
  have hinv : (t.spin⁻¹).sitePerm = t.spin.sitePerm⁻¹ := Frame.siteHom.map_inv t.spin
  change t.spin.sitePerm⁻¹ (t.perm x) =
    (if Incident x.1 (oppositeFace t.face) then (t.spin⁻¹).sitePerm x else x)
  rw [hinv]
  by_cases hx : Incident x.1 t.face
  · simp only [CellTurn.perm_apply, hx, ite_true, incident_opposite, not_true_eq_false, ite_false]
    exact Equiv.symm_apply_apply _ _
  · simp only [CellTurn.perm_apply, hx, ite_false, incident_opposite, not_false_eq_true, ite_true]

def referenceFixers : Subgroup StickerPerm where
  carrier := FixesReference
  one_mem' := by intro a; rfl
  mul_mem' hg hh := by
    intro a
    rw [Equiv.Perm.mul_apply, hh a, hg a]
  inv_mem' := by
    intro g hg a
    have h := congrArg g.symm (hg a)
    simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h.symm

/-- The geometric charged turns that leave the reference piece's four stickers fixed. -/
def referenceMoves : Set StickerPerm := moves ∩ (referenceFixers : Set StickerPerm)

theorem CellTurn.fixes_reference_iff (t : CellTurn) :
    FixesReference t.perm ↔ ¬Incident referenceCorner t.face := by
  constructor
  · intro h hc
    apply t.nontrivial
    apply Frame.determined_at t.spin 1 referenceCorner
    intro a
    have hh : t.spin.sitePerm (referenceCorner, a) = (referenceCorner, a) := by
      simpa only [CellTurn.perm_apply, hc, ite_true] using h a
    exact hh.trans (congrArg (fun p : StickerPerm => p (referenceCorner, a))
      Frame.siteHom.map_one.symm)
  · intro hc a
    simp only [CellTurn.perm_apply, hc, ite_false]

def moveState (t : CellTurn) (g : State) : State :=
  ⟨t.perm * g.val, puzzleGroup.mul_mem (Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)) g.property⟩

/-- Any proper global rotation restoring the reference gives the canonical normal form. -/
theorem normalize_eq_of_fixed_rotation (g : State) (f : Frame) (hf : f ∈ Frame.proper)
    (hfix : FixesReference (f.sitePerm * g.val)) :
    (normalize g).val = f.sitePerm * g.val := by
  have h := normalize_of_fixed (rotateState f hf g) hfix
  rw [normalize_rotate] at h
  exact congrArg Subtype.val h

theorem normalized_fixed_move (t : CellTurn) (g : State) (hg : FixesReference g.val) :
    ∃ q ∈ referenceMoves, (normalize (moveState t g)).val = q * g.val := by
  by_cases ht : Incident referenceCorner t.face
  · let u := t.inverse.complement
    have hu : FixesReference u.perm := by
      apply u.fixes_reference_iff.mpr
      change ¬Incident referenceCorner (oppositeFace t.face)
      rw [incident_opposite]
      exact not_not.mpr ht
    refine ⟨u.perm, ⟨⟨u, rfl⟩, hu⟩, ?_⟩
    have hprod : FixesReference (u.perm * g.val) := referenceFixers.mul_mem hu hg
    have hfix : FixesReference ((t.spin⁻¹).sitePerm * (moveState t g).val) := by
      have hi : (t.spin⁻¹).sitePerm = t.spin.sitePerm⁻¹ := Frame.siteHom.map_inv t.spin
      change FixesReference ((t.spin⁻¹).sitePerm * (t.perm * g.val))
      rw [hi, ← mul_assoc, t.remove_global_spin]
      exact hprod
    rw [normalize_eq_of_fixed_rotation (moveState t g) t.spin⁻¹
      (Frame.proper.inv_mem t.proper) hfix]
    change (t.spin⁻¹).sitePerm * (t.perm * g.val) = _
    rw [show (t.spin⁻¹).sitePerm = t.spin.sitePerm⁻¹ from Frame.siteHom.map_inv t.spin,
      ← mul_assoc, t.remove_global_spin]
  · have hfix : FixesReference t.perm := t.fixes_reference_iff.mpr ht
    refine ⟨t.perm, ⟨⟨t, rfl⟩, hfix⟩, ?_⟩
    have hprod : FixesReference (moveState t g).val := referenceFixers.mul_mem hfix hg
    exact congrArg Subtype.val (normalize_of_fixed (moveState t g) hprod)

/-- One full STM move on an arbitrary state becomes one reference-preserving move
on its normalized state, after absorbing the state's current global pose. -/
theorem normalized_move (t : CellTurn) (g : State) :
    ∃ q ∈ referenceMoves, (normalize (moveState t g)).val = q * (normalize g).val := by
  let f := referencePose g
  let u := t.reframe f⁻¹
  have hf : f ∈ Frame.proper := (referencePose_spec g).1
  have he : rotateState f hf (moveState u (normalize g)) = moveState t g := by
    apply Subtype.ext
    change f.sitePerm * (u.perm * (f.sitePerm⁻¹ * g.val)) = t.perm * g.val
    rw [show u.perm = (f⁻¹).sitePerm * t.perm * (f⁻¹).sitePerm⁻¹ from t.perm_reframe f⁻¹]
    rw [show (f⁻¹).sitePerm = f.sitePerm⁻¹ from Frame.siteHom.map_inv f]
    simp [mul_assoc]
  obtain ⟨q, hq, h⟩ := normalized_fixed_move u (normalize g) (normalize_fixes_reference g)
  refine ⟨q, hq, ?_⟩
  rw [← he, normalize_rotate]
  exact h

theorem reference_word_one {q : StickerPerm} (hq : q ∈ referenceMoves) :
    WordBound referenceMoves 1 q := by
  refine ⟨[q], ?_, by simp, by simp⟩
  intro p hp
  simpa only [List.mem_singleton.mp hp] using hq

/-- Normalize a literal charged word without increasing its number of letters. -/
theorem normalized_list (w : List StickerPerm) (hw : WordOK moves w) :
    ∃ g : State, g.val = w.prod ∧ WordBound referenceMoves w.length (normalize g).val := by
  induction w with
  | nil =>
    refine ⟨1, rfl, ?_⟩
    have hfix : FixesReference (1 : State).val := referenceFixers.one_mem
    rw [normalize_of_fixed 1 hfix]
    exact WordBound.one referenceMoves 0
  | cons x xs ih =>
    have hx : x ∈ moves := hw x (by simp)
    obtain ⟨t, ht⟩ := hx
    have hxs : WordOK moves xs := fun y hy => hw y (by simp [hy])
    obtain ⟨g, hg, hword⟩ := ih hxs
    obtain ⟨q, hq, he⟩ := normalized_move t g
    refine ⟨moveState t g, ?_, ?_⟩
    · change t.perm * g.val = (x :: xs).prod
      rw [hg, ht, List.prod_cons]
    · rw [he]
      simpa [Nat.add_comm] using (reference_word_one hq).mul hword

theorem word_normalize (g : State) {n : ℕ} (hg : WordBound moves n g.val) :
    WordBound referenceMoves n (normalize g).val := by
  obtain ⟨w, hw, hlen, he⟩ := hg
  obtain ⟨s, hs, hword⟩ := normalized_list w hw
  have hsg : s = g := Subtype.ext (hs.trans he)
  rw [hsg] at hword
  exact hword.mono hlen

/-- The reference-preserving geometric alphabet has exactly the full STM metric
on normalized states, including free whole-puzzle rotations. -/
theorem reference_metric_iff (g : State) (hfix : FixesReference g.val) (n : ℕ) :
    WordBound referenceMoves n g.val ↔ STMWithin n g.val := by
  constructor
  · intro h
    exact free_of_word (h.map (MonoidHom.id _) (fun _ hx => hx.1))
  · rintro ⟨r, hr, hw⟩
    obtain ⟨f, hf, he⟩ := hr
    have hconj := hw.conj r (rotations_normalize_moves r ⟨f, hf, he⟩)
    have hword : WordBound moves n (rotateState f hf g).val := by
      change WordBound moves n (Frame.siteHom f * g.val)
      rw [he]
      simpa [mul_assoc] using hconj
    have hnorm := word_normalize (rotateState f hf g) hword
    rw [normalize_rotate, normalize_of_fixed g hfix] at hnorm
    exact hnorm

/-- Full signed symmetries retain the same word metric in fixed-reference coordinates. -/
theorem reference_reframe_metric_iff (f : Frame) (g : State)
    (hg : FixesReference g.val) (n : ℕ) :
    WordBound referenceMoves n (normalize (reframeState f g)).val ↔
      WordBound referenceMoves n g.val :=
  (reference_metric_iff _ (normalize_fixes_reference _) n).trans
    ((stm_normalize_reframe_iff f g n).trans (reference_metric_iff g hg n).symm)

theorem reference_inverse_metric_iff (g : State) (hg : FixesReference g.val) (n : ℕ) :
    WordBound referenceMoves n (normalize g⁻¹).val ↔ WordBound referenceMoves n g.val :=
  (reference_metric_iff _ (normalize_fixes_reference _) n).trans
    ((stm_normalize_inverse_iff g n).trans (reference_metric_iff g hg n).symm)

end GodsNumber.Geometry
