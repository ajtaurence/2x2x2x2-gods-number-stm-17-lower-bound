module

public import STM17.Geometry.GeometryLemmas
public import STM17.Geometry.WordBounds

@[expose] public section

/-!
Symmetry and free reference normalization for the geometry-defined STM model.
All statements concern every natural-number bound, so they imply equality of
optimal lengths whenever a minimum exists.  No distance table is an input.
-/

namespace GodsNumber.Geometry

/-- Conjugation by a geometric frame, including an orientation-reversing one. -/
def reframing (f : Frame) : StickerPerm ≃* StickerPerm where
  toFun g := f.sitePerm * g * f.sitePerm⁻¹
  invFun g := f.sitePerm⁻¹ * g * f.sitePerm
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' g h := by simp [mul_assoc]

@[simp] theorem reframing_apply (f : Frame) (g : StickerPerm) :
    reframing f g = f.sitePerm * g * f.sitePerm⁻¹ := rfl

theorem reframing_moves_iff (f : Frame) (g : StickerPerm) :
    g ∈ moves ↔ reframing f g ∈ moves := by
  constructor
  · exact moves_conjugate f g
  · intro h
    have hh := moves_conjugate f⁻¹ (reframing f g) h
    have hi : (f⁻¹).sitePerm = f.sitePerm⁻¹ := Frame.siteHom.map_inv f
    simpa [hi, mul_assoc] using hh

theorem reframing_rotations_iff (f : Frame) (g : StickerPerm) :
    g ∈ rotations ↔ reframing f g ∈ rotations := by
  constructor
  · exact rotations_conjugate f g
  · intro h
    have hh := rotations_conjugate f⁻¹ (reframing f g) h
    have hi : (f⁻¹).sitePerm = f.sitePerm⁻¹ := Frame.siteHom.map_inv f
    simpa [hi, mul_assoc] using hh

theorem rotations_normalize_moves : NormalizesMoves moves rotations := by
  intro r hr g hg
  obtain ⟨f, _, rfl⟩ := hr
  exact moves_conjugate f g hg

/-- Every hypercubic rotation or reflection preserves every solution bound. -/
theorem stm_reframing_iff (f : Frame) (n : ℕ) (g : StickerPerm) :
    STMWithin n (reframing f g) ↔ STMWithin n g :=
  free_map_iff (reframing f) (reframing_moves_iff f) (reframing_rotations_iff f)

/-- Inversion preserves every solution bound, even though it reverses products. -/
theorem stm_inverse_iff (n : ℕ) (g : StickerPerm) : STMWithin n g⁻¹ ↔ STMWithin n g :=
  free_inv_iff rotations_normalize_moves moves_inverse_closed

/-- Free rotations on either side preserve the metric. -/
theorem stm_rotations_iff (n : ℕ) (g r t : StickerPerm)
    (hr : r ∈ rotations) (ht : t ∈ rotations) :
    STMWithin n (r * g * t) ↔ STMWithin n g :=
  (free_right_iff ht).trans (free_left_iff rotations_normalize_moves hr)

/-- Restoring a chosen reference piece after reframing cannot lose symmetry.
The restorer is allowed to depend on the entire state and need not be a homomorphism. -/
theorem stm_normalized_reframing_iff (f : Frame) (restore : StickerPerm → StickerPerm)
    (hrestore : ∀ g, restore g ∈ rotations) (n : ℕ) (g : StickerPerm) :
    STMWithin n (reframing f g * restore g) ↔ STMWithin n g :=
  normalized_symmetry_iff (reframing f) (reframing_moves_iff f)
    (reframing_rotations_iff f) restore hrestore n g

/-- The same normalization is valid after inversion. -/
theorem stm_normalized_inverse_iff (restore : StickerPerm → StickerPerm)
    (hrestore : ∀ g, restore g ∈ rotations) (n : ℕ) (g : StickerPerm) :
    STMWithin n (g⁻¹ * restore g) ↔ STMWithin n g :=
  (free_right_iff (hrestore g)).trans (stm_inverse_iff n g)

/-- Rotations and reflections preserve physical reachability too. -/
theorem reframing_reachable (f : Frame) (g : StickerPerm) (hg : g ∈ puzzleGroup) :
    reframing f g ∈ puzzleGroup := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    apply Subgroup.subset_closure
    rcases hx with hx | hx
    · exact Or.inl ((reframing_moves_iff f x).mp hx)
    · exact Or.inr ((reframing_rotations_iff f x).mp hx)
  | one => simpa only [map_one] using puzzleGroup.one_mem
  | mul x y _ _ hx hy => simpa only [map_mul] using puzzleGroup.mul_mem hx hy
  | inv x _ hx => simpa only [map_inv] using puzzleGroup.inv_mem hx

/-- A formal word certificate describes a physically reachable state. -/
theorem stm_reachable (n : ℕ) (g : StickerPerm) (hg : STMWithin n g) : g ∈ puzzleGroup := by
  obtain ⟨r, hr, w, hw, _, he⟩ := hg
  have hword : w.prod ∈ puzzleGroup := by
    apply puzzleGroup.list_prod_mem
    intro x hx
    exact Subgroup.subset_closure (Or.inl (hw x hx))
  rw [he] at hword
  have hrotation : r ∈ puzzleGroup := Subgroup.subset_closure (Or.inr hr)
  simpa [mul_assoc] using puzzleGroup.mul_mem hword (puzzleGroup.inv_mem hrotation)

/-- The group definition and the finite charged-word definition agree. -/
theorem reachable_iff_exists_bound (g : StickerPerm) :
    g ∈ puzzleGroup ↔ ∃ n, STMWithin n g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · refine ⟨1, free_of_word ⟨[x], ?_, by simp, by simp⟩⟩
        intro y hy
        simpa only [List.mem_singleton.mp hy] using hx
      · refine ⟨0, x⁻¹, rotations.inv_mem hx, ?_⟩
        simpa using WordBound.one moves 0
    | one => exact ⟨0, free_of_word (WordBound.one moves 0)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨m + n, free_mul rotations_normalize_moves hm hn⟩
    | inv x _ hx =>
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, (stm_inverse_iff n x).mpr hn⟩
  · rintro ⟨n, hn⟩
    exact stm_reachable n g hn

end GodsNumber.Geometry
