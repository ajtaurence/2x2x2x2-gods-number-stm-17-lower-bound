import STM17.Geometry.ReferenceMoves
import STM17.Geometry.CubieEncoding
import STM17.Data.Turns

/-!
# The 92 reference-fixing turns

A state that fixes the reference piece is within `n` slice turns exactly when
it is a product of at most `n` turns of the four cells that avoid that piece
(`GodsNumber.Geometry.reference_metric_iff`). This file lists those turns in
a fixed order, checks that each entry is a legal cell turn and that the
list is complete, and records the action of each turn on the 64 sticker sites.
Every finite check here is reduced by the Lean kernel.
-/

namespace GodsNumber.STM17

open Geometry CubieEncoding

/-! ### Turn data -/

def turnCode (j : Fin 92) : Nat × Bool × Nat × Nat :=
  Data.turnCodes.getD j.val (0, false, 0, 0)

def turnFace (j : Fin 92) : Face :=
  (⟨(turnCode j).1 % 4, Nat.mod_lt _ (by decide)⟩, (turnCode j).2.1)

def turnFrame (j : Fin 92) : Frame :=
  ⟨Data.turnAxes.getD (turnCode j).2.2.1 1,
    fun a => (turnCode j).2.2.2.testBit a.val⟩

theorem turnFrame_determinant : ∀ j, (turnFrame j).determinant = 1 := by decide +kernel

theorem turnFrame_fixes : ∀ j, (turnFrame j).facePerm (turnFace j) = turnFace j := by
  decide +kernel

theorem turnFrame_ne_one : ∀ j, turnFrame j ≠ 1 := by decide +kernel

theorem turnFace_avoids : ∀ j, ¬Incident referenceCorner (turnFace j) := by decide +kernel

def turn (j : Fin 92) : CellTurn where
  face := turnFace j
  spin := turnFrame j
  proper := MonoidHom.mem_ker.mpr (turnFrame_determinant j)
  fixes := turnFrame_fixes j
  nontrivial := turnFrame_ne_one j

/-- The charged sticker permutation of reference-fixing turn `j`. -/
def move (j : Fin 92) : StickerPerm := (turn j).perm

theorem move_mem (j : Fin 92) : move j ∈ referenceMoves :=
  ⟨⟨turn j, rfl⟩, (turn j).fixes_reference_iff.mpr (turnFace_avoids j)⟩

/-- Whether `(face, f)` is one of the listed turns. -/
def turnListed (face : Face) (f : Frame) : Bool :=
  (List.finRange 92).any fun j => decide (turnFace j = face) && decide (turnFrame j = f)

theorem turnListed_check : ∀ (face : Face) (f : Frame), ¬Incident referenceCorner face →
    f.determinant = 1 → f.facePerm face = face → f ≠ 1 → turnListed face f = true := by
  decide +kernel

/-- Every legal turn of a cell avoiding the reference piece is in the list. -/
theorem turn_complete (face : Face) (f : Frame) (hface : ¬Incident referenceCorner face)
    (hdet : f.determinant = 1) (hfix : f.facePerm face = face) (hne : f ≠ 1) :
    ∃ j : Fin 92, turnFace j = face ∧ turnFrame j = f := by
  have h := turnListed_check face f hface hdet hfix hne
  simp only [turnListed, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h

theorem perm_congr {t u : CellTurn} (hf : t.face = u.face) (hs : t.spin = u.spin) :
    t.perm = u.perm := by
  cases t
  cases u
  subst hf
  subst hs
  rfl

theorem exists_move (q : StickerPerm) (hq : q ∈ referenceMoves) : ∃ j, move j = q := by
  obtain ⟨⟨t, rfl⟩, hfix⟩ := hq
  obtain ⟨j, hf, hs⟩ := turn_complete t.face t.spin (t.fixes_reference_iff.mp hfix)
    (MonoidHom.mem_ker.mp t.proper) t.fixes t.nontrivial
  exact ⟨j, perm_congr hf hs⟩

/-! ### Words and their action on sticker sites -/

/-- Words are evaluated as list products: the last letter acts first. -/
def wordPerm (w : List (Fin 92)) : StickerPerm := (w.map move).prod

@[simp] theorem wordPerm_nil : wordPerm [] = 1 := rfl

theorem wordPerm_cons (j : Fin 92) (w : List (Fin 92)) :
    wordPerm (j :: w) = move j * wordPerm w := rfl

theorem wordPerm_append (u v : List (Fin 92)) : wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm, List.prod_append]

theorem wordPerm_mem (w : List (Fin 92)) : wordPerm w ∈ puzzleGroup := by
  induction w with
  | nil => exact puzzleGroup.one_mem
  | cons j w ih =>
    exact puzzleGroup.mul_mem (Subgroup.subset_closure (Or.inl (move_mem j).1)) ih

/-- Bounded words in the reference-fixing turns have index words of the same length. -/
theorem exists_turnWord {n : ℕ} {g : StickerPerm} (hg : WordBound referenceMoves n g) :
    ∃ w : List (Fin 92), w.length ≤ n ∧ wordPerm w = g := by
  obtain ⟨l, hl, hlen, rfl⟩ := hg
  suffices h : ∃ w : List (Fin 92), w.length = l.length ∧ wordPerm w = l.prod by
    obtain ⟨w, hw, he⟩ := h
    exact ⟨w, hw ▸ hlen, he⟩
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons q l ih =>
    obtain ⟨j, rfl⟩ := exists_move q (hl q (by simp))
    obtain ⟨w, hw, he⟩ := ih (fun x hx => hl x (by simp [hx])) (by simp at hlen; omega)
    exact ⟨j :: w, by simp [hw], by rw [wordPerm_cons, he, List.prod_cons]⟩

/-- Site `s` of turn `j`, read from base-64 digit `s` of its row. -/
def siteImage (j : Fin 92) (s : Fin 64) : Fin 64 :=
  ⟨Data.siteRows.getD j.val 0 / 64 ^ s.val % 64, Nat.mod_lt _ (by decide)⟩

theorem move_site : ∀ j s, move j (siteFromIndex s) = siteFromIndex (siteImage j s) := by
  decide +kernel

def wordSite (w : List (Fin 92)) (s : Fin 64) : Fin 64 := w.foldr siteImage s

theorem wordPerm_site (w : List (Fin 92)) (s : Fin 64) :
    wordPerm w (siteFromIndex s) = siteFromIndex (wordSite w s) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih, move_site]
    rfl

theorem perm_ext_sites {f g : StickerPerm}
    (h : ∀ s, f (siteFromIndex s) = g (siteFromIndex s)) : f = g := by
  apply Equiv.ext
  intro x
  have hx : siteFromIndex (siteToIndex x) = x := siteIndexEquiv.right_inv x
  rw [← hx]
  exact h _

theorem wordPerm_eq_of_sites {u v : List (Fin 92)} (h : ∀ s, wordSite u s = wordSite v s) :
    wordPerm u = wordPerm v :=
  perm_ext_sites fun s => by rw [wordPerm_site, wordPerm_site, h]

end GodsNumber.STM17
