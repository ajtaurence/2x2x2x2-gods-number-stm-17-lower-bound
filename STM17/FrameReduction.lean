import STM17.MeetInMiddle

/-!
Orbit reduction for the two frontiers. This step concerns the actual signed
frames and reference normalization, independently of the representation used
to enumerate representatives or compare pairs.
-/

namespace GodsNumber.STM17

open Geometry

def endpoint (w : List Letter) : State := ⟨wordPerm w, wordPerm_mem w⟩

noncomputable def image (f : Frame) (x : State) : State := normalize (reframeState f x)

private theorem normalize_eq {x y : State} (hy : FixesReference y.val)
    {r : StickerPerm} (hr : r ∈ rotations) (e : y.val = r * x.val) :
    normalize x = y := by
  obtain ⟨s, hs, rfl⟩ := hr
  have eq : rotateState s hs x = y := Subtype.ext e.symm
  rw [← normalize_rotate s hs x, eq, normalize_of_fixed _ hy]

theorem image_comp (f g : Frame) (x : State) :
    image f (image g x) = image (f * g) x := by
  symm
  refine normalize_eq (normalize_fixes_reference _) (rotations.mul_mem
    (restoreReference_mem (reframeState f (image g x)))
    ((reframing_rotations_iff f _).mp (restoreReference_mem (reframeState g x)))) ?_
  change restoreReference _ * reframing f (restoreReference (reframeState g x) *
    reframing g x.val) = _ * reframing (f * g) x.val
  have mul : (f*g).sitePerm = f.sitePerm * g.sitePerm := Frame.siteHom.map_mul f g
  rw [map_mul]
  simp [mul, mul_assoc]

/-- Applying the same normalized frame to two endpoints sends their
relative product to a normalized frame image too. The left factor needs
a correction by the pose of the right factor. -/
theorem image_mul_at (f : Frame) (x y : State) :
    image f (x*y) = image ((referencePose (reframeState f y))⁻¹ * f) x * image f y := by
  let r := (referencePose (reframeState f y))⁻¹
  let k := r * f
  have rot : r.sitePerm = restoreReference (reframeState f y) :=
    Frame.siteHom.map_inv _
  have mul : k.sitePerm = r.sitePerm * f.sitePerm := Frame.siteHom.map_mul r f
  change image f (x*y) = image k x * image f y
  refine normalize_eq (referenceFixers.mul_mem
    (normalize_fixes_reference (reframeState k x)) (normalize_fixes_reference (reframeState f y)))
    (rotations.mul_mem (restoreReference_mem (reframeState k x))
      (restoreReference_mem (reframeState f y))) ?_
  change (restoreReference _ * reframing k x.val) * (restoreReference _ * reframing f y.val) =
    _ * reframing f (x.val * y.val)
  simp [mul, rot, mul_assoc]

theorem image_mul (f : Frame) (x y : State) :
    ∃ k : Frame, image f (x*y) = image k x * image f y := ⟨_, image_mul_at f x y⟩

/-- One representative per orbit suffices. Extra representatives are harmless. -/
def Covers (s : Set State) (n : Nat) : Prop :=
  ∀ w : List Letter, w.length ≤ n → ∃ f, image f (endpoint w) ∈ s

theorem covers_zero (s : Set State) (h : 1 ∈ s) : Covers s 0 := by
  intro w hw
  have e : w = [] := by simpa using hw
  subst w
  refine ⟨1, ?_⟩
  have eq : reframeState 1 (endpoint []) = 1 := by
    apply Subtype.ext
    change reframing 1 (1 : StickerPerm) = 1
    exact map_one _
  rw [image, eq, normalize_of_fixed 1 referenceFixers.one_mem]
  exact h

/-- To verify the next ball, retain the old representatives and check
just the 92 one-turn extensions of each, allowing recanonicalization. -/
theorem covers_succ {s t : Set State} {n : Nat} (prev : Covers s n) (old : s ⊆ t)
    (step : ∀ x ∈ s, ∀ j : Letter, ∃ g, image g (endpoint [j] * x) ∈ t) :
    Covers t (n+1) := by
  intro w hw
  cases w with
  | nil =>
    obtain ⟨f, hf⟩ := prev [] (Nat.zero_le _)
    exact ⟨f, old hf⟩
  | cons j w =>
    obtain ⟨f, hf⟩ := prev w (by simpa using hw)
    have e : endpoint (j :: w) = endpoint [j] * endpoint w := by
      apply Subtype.ext
      exact wordPerm_append [j] w
    rw [e]
    obtain ⟨k, ek⟩ := image_mul f (endpoint [j]) (endpoint w)
    have short := (reference_reframe_metric_iff k (endpoint [j]) (word_fixes [j]) 1).mpr
      (by change WordBound referenceMoves 1 (wordPerm [j])
          rw [wordPerm_cons, wordPerm_nil, mul_one]
          exact reference_word_one (move_mem j))
    obtain ⟨v, hv, ev⟩ := exists_turnWord short
    have eq : image k (endpoint [j]) = endpoint v := Subtype.ext ev.symm
    rw [eq] at ek
    match v with
    | [] =>
      have one : endpoint [] = 1 := rfl
      rw [one, one_mul] at ek
      exact ⟨f, ek.symm ▸ old hf⟩
    | [i] =>
      obtain ⟨g, hg⟩ := step _ hf i
      exact ⟨g*f, by rw [← image_comp, ek]; exact hg⟩
    | _ :: _ :: _ => simp at hv

/-- Changing the frame of a representative recovers any other chosen
image of the original word. This includes all ties at a canonical cell. -/
theorem Covers.lift {s : Set State} {n : Nat} (cover : Covers s n)
    (w : List Letter) (hw : w.length ≤ n) (f : Frame) :
    ∃ x ∈ s, ∃ a, image f (endpoint w) = image a x := by
  obtain ⟨g, hg⟩ := cover w hw
  exact ⟨_, hg, f * g⁻¹, by rw [image_comp, inv_mul_cancel_right]⟩

/-- Sufficient obligations for a symmetry-reduced, partitioned search.
A canonical cell must be reachable by some frame, and every normalized
target image must preserve cell membership. The negative comparison only
needs pairs in a common canonical cell. It must retain all ties. -/
theorem reduced_cells_sound {ι : Type} {s t : Set State} {l r : Nat}
    {w : List Letter} (left : Covers s l) (right : Covers t r)
    (cell : State → ι) (canonical : Set ι)
    (choose : ∀ y : State, FixesReference y.val → ∃ f, cell (image f y) ∈ canonical)
    (stable : ∀ k y, FixesReference y.val →
      cell (image k (endpoint w) * y) = cell y)
    (miss : ∀ x ∈ s, ∀ y ∈ t, ∀ a b, cell (image b y) ∈ canonical →
      cell (image a x) = cell (image b y) →
      ∀ k, image a x ≠ image k (endpoint w) * image b y) :
    ¬STMWithin (l+r) (wordPerm w) := by
  intro h
  obtain ⟨u, v, hu, hv, meet⟩ := meeting h
  have eq : endpoint u = endpoint w * endpoint v := Subtype.ext meet
  obtain ⟨f, hf⟩ := choose (endpoint v) (word_fixes v)
  obtain ⟨k, hk⟩ := image_mul f (endpoint w) (endpoint v)
  obtain ⟨x, hx, a, ha⟩ := left.lift u hu f
  obtain ⟨y, hy, b, hb⟩ := right.lift v hv f
  rw [eq, hk, hb] at ha
  rw [hb] at hf
  exact miss x hx y hy a b hf (by rw [← ha]; exact stable k _ (normalize_fixes_reference _))
    k ha.symm

end GodsNumber.STM17
