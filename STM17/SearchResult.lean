import STM17.PairSearch

/-!
# The complete search

One compiled evaluation builds and checks the ball through six turns, checks
the tables, the frontier and the cell list, and searches all 190,707 cells
with tails of up to two turns. `exclusion_of_attempts` turns its success into
the exclusion of the target within 16 turns.

The arguments of `attempt` are the radius of the ball, the tail length, the
number of cells, three allocation hints (the expected number of orbits through
six, the number of hash bins per cell as a power of two and the space reserved
in each bin), the largest cells and the number searched at once, the stride of
the cell order and the range of cells. The hints, the list of largest cells
and the stride affect only speed and memory.
-/
namespace GodsNumber.STM17

open Geometry

private theorem search_passes :
    Antipodal.attempt 6 2 190707 233003537 12 256 Antipodal.largestCells 3 7919 0 190707 = true := by
  native_decide

theorem target_exclusion : ¬STMWithin 16 (wordPerm target) :=
  Antipodal.exclusion_of_attempts (m := 6) (n := 2) (by decide)
    fun _ he => ⟨0, 190707, Nat.zero_le _, he, search_passes⟩

end GodsNumber.STM17
