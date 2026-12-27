module

public import STM17.Model
public import Mathlib.Tactic

@[expose] public section

/-! General lemmas on bounded word length and free rotations. -/

namespace GodsNumber

variable {G H : Type*} [Group G] [Group H]

namespace WordBound

theorem one (S : Set G) (n : ℕ) : WordBound S n 1 :=
  ⟨[], by simp [WordOK], by simp, by simp⟩

theorem mono {S : Set G} {m n : ℕ} {g : G}
    (h : WordBound S m g) (hmn : m ≤ n) : WordBound S n g := by
  obtain ⟨w, hw, hn, he⟩ := h
  exact ⟨w, hw, hn.trans hmn, he⟩

theorem mul {S : Set G} {m n : ℕ} {g h : G}
    (hg : WordBound S m g) (hh : WordBound S n h) : WordBound S (m + n) (g * h) := by
  obtain ⟨u, hu, hm, he⟩ := hg
  obtain ⟨v, hv, hn, hf⟩ := hh
  refine ⟨u ++ v, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hu x hx
    · exact hv x hx
  · simpa using Nat.add_le_add hm hn
  · simp [he, hf]

theorem inv {S : Set G} (hS : ∀ x ∈ S, x⁻¹ ∈ S) {n : ℕ} {g : G}
    (hg : WordBound S n g) : WordBound S n g⁻¹ := by
  obtain ⟨w, hw, hn, he⟩ := hg
  refine ⟨(w.map fun x => x⁻¹).reverse, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hS y (hw y hy)
  · simpa using hn
  · simpa [he] using (List.prod_inv_reverse w).symm

theorem map {S : Set G} {T : Set H} (f : G →* H)
    (hf : ∀ x ∈ S, f x ∈ T) {n : ℕ} {g : G}
    (hg : WordBound S n g) : WordBound T n (f g) := by
  obtain ⟨w, hw, hn, he⟩ := hg
  refine ⟨w.map f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hf y (hw y hy)
  · simpa using hn
  · simpa [he] using (map_list_prod f w).symm

def conjHom (r : G) : G →* G where
  toFun x := r * x * r⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

theorem conj {S : Set G} (r : G) (hr : ∀ x ∈ S, r * x * r⁻¹ ∈ S)
    {n : ℕ} {g : G} (hg : WordBound S n g) : WordBound S n (r * g * r⁻¹) :=
  hg.map (conjHom r) hr

end WordBound

/-- Global rotations conjugate charged generators to charged generators. -/
def NormalizesMoves (S : Set G) (R : Subgroup G) : Prop :=
  ∀ r ∈ R, ∀ x ∈ S, r * x * r⁻¹ ∈ S

theorem free_of_word {S : Set G} {R : Subgroup G} {n : ℕ} {g : G}
    (h : WordBound S n g) : FreeBound S R n g :=
  ⟨1, R.one_mem, by simpa using h⟩

theorem free_right_iff {S : Set G} {R : Subgroup G} {n : ℕ} {g r : G}
    (hr : r ∈ R) : FreeBound S R n (g * r) ↔ FreeBound S R n g := by
  constructor
  · rintro ⟨t, ht, hw⟩
    exact ⟨r * t, R.mul_mem hr ht, by simpa [mul_assoc] using hw⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨r⁻¹ * t, R.mul_mem (R.inv_mem hr) ht, by simpa [mul_assoc] using hw⟩

theorem free_left {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    {n : ℕ} {g r : G} (hr : r ∈ R) (h : FreeBound S R n g) : FreeBound S R n (r * g) := by
  obtain ⟨t, ht, hw⟩ := h
  refine ⟨t * r⁻¹, R.mul_mem ht (R.inv_mem hr), ?_⟩
  simpa [mul_assoc] using hw.conj r (hR r hr)

theorem free_left_iff {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    {n : ℕ} {g r : G} (hr : r ∈ R) : FreeBound S R n (r * g) ↔ FreeBound S R n g := by
  constructor
  · intro h
    simpa [mul_assoc] using free_left hR (R.inv_mem hr) h
  · exact free_left hR hr

theorem free_inv {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S) {n : ℕ} {g : G}
    (h : FreeBound S R n g) : FreeBound S R n g⁻¹ := by
  obtain ⟨r, hr, hw⟩ := h
  have h' : FreeBound S R n (r⁻¹ * g⁻¹) := free_of_word (by simpa using hw.inv hS)
  exact (free_left_iff hR (R.inv_mem hr)).mp h'

theorem free_inv_iff {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S) {n : ℕ} {g : G} :
    FreeBound S R n g⁻¹ ↔ FreeBound S R n g := by
  constructor
  · intro h
    simpa using free_inv hR hS h
  · exact free_inv hR hS

theorem free_map {S : Set G} {R : Subgroup G} (f : G ≃* G)
    (hS : ∀ x ∈ S, f x ∈ S) (hR : ∀ x ∈ R, f x ∈ R)
    {n : ℕ} {g : G} (h : FreeBound S R n g) : FreeBound S R n (f g) := by
  obtain ⟨r, hr, hw⟩ := h
  exact ⟨f r, hR r hr, by simpa using hw.map f.toMonoidHom hS⟩

theorem free_map_iff {S : Set G} {R : Subgroup G} (f : G ≃* G)
    (hS : ∀ x, x ∈ S ↔ f x ∈ S) (hR : ∀ x, x ∈ R ↔ f x ∈ R)
    {n : ℕ} {g : G} : FreeBound S R n (f g) ↔ FreeBound S R n g := by
  constructor
  · intro h
    have hs : ∀ x ∈ S, f.symm x ∈ S := by
      intro x hx
      exact (hS (f.symm x)).mpr (by simpa using hx)
    have hr : ∀ x ∈ R, f.symm x ∈ R := by
      intro x hx
      exact (hR (f.symm x)).mpr (by simpa using hx)
    simpa using free_map f.symm hs hr h
  · exact free_map f (fun x hx => (hS x).mp hx) (fun x hx => (hR x).mp hx)

/-- State-dependent reference restoration preserves every bounded length. -/
theorem normalized_symmetry_iff {S : Set G} {R : Subgroup G}
    (f : G ≃* G) (hS : ∀ x, x ∈ S ↔ f x ∈ S) (hR : ∀ x, x ∈ R ↔ f x ∈ R)
    (restore : G → G) (hrestore : ∀ x, restore x ∈ R) (n : ℕ) (g : G) :
    FreeBound S R n (f g * restore g) ↔ FreeBound S R n g :=
  (free_right_iff (hrestore g)).trans (free_map_iff f hS hR)

/-- Charge a real word on the right; a terminal subgroup need not be normal. -/
theorem free_mul_word {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    {m n : ℕ} {g h : G} (hg : FreeBound S R m g) (hh : WordBound S n h) :
    FreeBound S R (m + n) (g * h) := by
  obtain ⟨r, hr, hw⟩ := hg
  refine ⟨r, hr, ?_⟩
  have hconj := hh.conj r⁻¹ (hR r⁻¹ (R.inv_mem hr))
  simpa [mul_assoc] using hw.mul hconj

/-- Two words up to free rotations compose at their summed charged cost. -/
theorem free_mul {S : Set G} {R : Subgroup G} (hR : NormalizesMoves S R)
    {m n : ℕ} {g h : G} (hg : FreeBound S R m g) (hh : FreeBound S R n h) :
    FreeBound S R (m + n) (g * h) := by
  obtain ⟨r, hr, hw⟩ := hg
  obtain ⟨t, ht, hv⟩ := hh
  refine ⟨t * r, R.mul_mem ht hr, ?_⟩
  simpa [mul_assoc] using hw.mul (hv.conj r⁻¹ (hR r⁻¹ (R.inv_mem hr)))

/-- Extend a fixed-reference source proof using a left rotation decomposition. -/
theorem extend_source_family {S : Set G} {R K L : Subgroup G}
    (hR : NormalizesMoves S R)
    (decompose : ∀ l ∈ L, ∃ r ∈ R, ∃ k ∈ K, l = r * k)
    {n : ℕ} {g : G} (source : ∀ k ∈ K, FreeBound S R n (k * g)) :
    ∀ l ∈ L, ∀ t ∈ R, FreeBound S R n (l * g * t) := by
  intro l hl t ht
  obtain ⟨r, hr, k, hk, rfl⟩ := decompose l hl
  apply (free_right_iff ht).mpr
  simpa [mul_assoc] using free_left hR hr (source k hk)

/-- Inversion exchanges a left terminal fiber with a right terminal fiber. -/
theorem inverse_left_fiber {K : Subgroup G} {g x : G} :
    (∃ k ∈ K, x = k * g) ↔ (∃ k ∈ K, x⁻¹ = g⁻¹ * k) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k⁻¹, K.inv_mem hk, by simp⟩
  · rintro ⟨k, hk, he⟩
    refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
    have := congrArg (fun y : G => y⁻¹) he
    simpa using this

end GodsNumber
