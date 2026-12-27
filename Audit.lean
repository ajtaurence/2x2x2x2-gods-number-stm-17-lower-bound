import STM17
import Lean.Util.CollectAxioms

open GodsNumber GodsNumber.Geometry

/-! The public statement, spelled out, and its exact axiom dependencies. -/

example : ∃ g : State, ¬∃ r ∈ rotations, ∃ w : List StickerPerm,
    (∀ turn ∈ w, turn ∈ moves) ∧ w.length ≤ 16 ∧ w.prod = g.val * r :=
  GodsNumber.STM17.lower_bound

open Lean Elab Command in
run_cmd do
  let standard := ["propext", "Classical.choice", "Quot.sound"]
  let check (decl : Name) (expected : List String) : CommandElabM Unit := do
    let actual := (← collectAxioms decl).toList.map Name.toString
    unless actual.all expected.contains && expected.all actual.contains do
      throwError "Unexpected axiom dependencies of {decl}: {actual}"
    logInfo m!"'{decl}' depends on axioms: {actual}"
  -- The reduction from passing checks to the bound uses no compiled code, nor does the solution.
  for decl in [``GodsNumber.STM17.Antipodal.exclusion_of_attempts, ``GodsNumber.STM17.Antipodal.exclusion_of_ranges,
      ``GodsNumber.STM17.Antipodal.climb_covers, ``GodsNumber.STM17.Antipodal.exclusion_of_pass, ``GodsNumber.STM17.Antipodal.catalog_complete,
      ``GodsNumber.STM17.witness_within] do
    check decl standard
  -- The theorem adds exactly one axiom: the compiled evaluation of the search.
  let decl := ``GodsNumber.STM17.lower_bound
  let axioms := (← collectAxioms decl).toList
  let extra := axioms.filter fun name => !standard.contains name.toString
  let [search] := extra | throwError "Unexpected axiom dependencies of {decl}: {axioms}"
  unless standard.all (axioms.map Name.toString).contains do
    throwError "Unexpected axiom dependencies of {decl}: {axioms}"
  -- Its statement is that this search returned `true`, and nothing else.
  let expected ← liftTermElabM do
    let e ← Term.elabTerm (← `(decide (STM17.Antipodal.attempt 6 2 190707 233003537 12 256
      STM17.Antipodal.largestCells 3 7919 0 190707 = true) = true)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let stated := (← getConstInfo search).type
  unless stated == expected do
    throwError "The search axiom {search} has an unexpected statement: {stated}"
  logInfo m!"'{decl}' depends on axioms: {axioms}"
  logInfo m!"The search axiom states: {stated}"
