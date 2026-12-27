import STM17.SearchResult

/-!
# A 17-move lower bound for the 2×2×2×2 puzzle

The witness needs exactly 17 slice turns. In the notation of
<https://hypercubing.xyz/notation/>, it is reached from solved by

    RDBO UR IDBL RF IUBR RDBI UFLI RUFI IR UBLO IDFL UFLO RUBI FU2 UFRI RUBO IDFR

and undoing these turns solves it.
The compiled search shows that no solution has 16 turns or fewer. It works with
the inverse of the witness, which the search files write as the product of
the word `target`.
-/

namespace GodsNumber.STM17

open Geometry

/-- The inverse of `target`, a state that needs exactly 17 slice turns. -/
def witness : State := ⟨(wordPerm target)⁻¹, puzzleGroup.inv_mem (wordPerm_mem _)⟩

/-- A 17-turn solution of the witness, as indices into `referenceTurns`.
List products act last letter first, so the first turn applied is 41. -/
def shortest : List Letter :=
  [54, 61, 36, 47, 43, 52, 74, 55, 29, 72, 42, 71, 56, 25, 73, 59, 41]

theorem shortest_solves : wordPerm shortest = wordPerm target := by
  have sites : ∀ s, wordSite shortest s = wordSite target s := by decide +kernel
  exact perm_ext_sites fun s => by rw [wordPerm_site, wordPerm_site, sites s]

/-- The witness can be solved in 17 slice turns. This does not use the search. -/
theorem witness_within : STMWithin 17 witness.val := by
  change STMWithin 17 (wordPerm target)⁻¹
  rw [stm_inverse_iff, ← shortest_solves]
  apply (reference_metric_iff ⟨_, wordPerm_mem shortest⟩ (word_fixes shortest) 17).mp
  refine ⟨shortest.map move, ?_, by rw [List.length_map]; decide, rfl⟩
  intro m hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  exact move_mem j

/-- The witness is at distance exactly 17. -/
theorem witness_bounds : ¬STMWithin 16 witness.val ∧ STMWithin 17 witness.val := by
  refine ⟨?_, witness_within⟩
  change ¬STMWithin 16 (wordPerm target)⁻¹
  rw [stm_inverse_iff]
  exact target_exclusion

/-- Some reachable 2×2×2×2 state needs at least 17 slice turns, with
whole-puzzle proper rotations free. -/
theorem lower_bound : LowerBound := ⟨witness, witness_bounds.1⟩

end GodsNumber.STM17
