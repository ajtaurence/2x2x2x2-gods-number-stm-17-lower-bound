import STM17.ReferenceTurns
import STM17.CellEnumeration

/-!
# Splitting a short solution

A target that fixes the reference piece and has a solution of at most l + r
slice turns factors as u = target * v with words u, v of at most l and r
reference-fixing turns. The search excludes every such factorization.
-/
namespace GodsNumber.STM17

open Geometry CubieEncoding

/-- The images of the 64 sites under the product of a word. -/
def row (w : List Letter) : Row := Vector.ofFn (wordSite w)

theorem word_fixes (w : List Letter) : FixesReference (wordPerm w) := by
  induction w with
  | nil => exact referenceFixers.one_mem
  | cons j w ih => exact referenceFixers.mul_mem (move_mem j).2 ih

theorem inverse_word (w : List Letter) (n : Nat) (h : w.length ≤ n) :
    ∃ v : List Letter, v.length ≤ n ∧ wordPerm v = (wordPerm w)⁻¹ := by
  let g : State := ⟨wordPerm w, wordPerm_mem w⟩
  have hw : WordBound referenceMoves n g.val := by
    refine ⟨w.map move, ?_, by simpa using h, rfl⟩
    intro m hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact move_mem j
  have hi := (reference_inverse_metric_iff g (word_fixes w) n).mpr hw
  rw [normalize_of_fixed g⁻¹ (referenceFixers.inv_mem (word_fixes w))] at hi
  exact exists_turnWord hi

/-- A short solution gives a meeting. Split the word after l turns and invert
the second part. -/
theorem meeting {t : List Letter} {l r : Nat}
    (h : STMWithin (l+r) (wordPerm t)) :
    ∃ u v : List Letter, u.length ≤ l ∧ v.length ≤ r ∧
      wordPerm u = wordPerm t * wordPerm v := by
  obtain ⟨w, hw, eq⟩ := exists_turnWord
    ((reference_metric_iff ⟨_, wordPerm_mem t⟩ (word_fixes t) (l+r)).mpr h)
  have split : wordPerm (w.take l) * wordPerm (w.drop l) = wordPerm t := by
    rw [← wordPerm_append, List.take_append_drop, eq]
  obtain ⟨z, hz, ez⟩ := inverse_word (w.drop l) r (by rw [List.length_drop]; omega)
  refine ⟨w.take l, z, List.length_take_le l w, hz, ?_⟩
  rw [ez, ← split, mul_inv_cancel_right]

end GodsNumber.STM17
