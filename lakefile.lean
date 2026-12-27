import Lake

open Lake DSL

package stm17 where
  version := v!"0.1.0"
  weakLeanArgs := #["-j1", "-M8000"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "56a005855ea17e0b0958f73ec801ae140b0a1679"

/-- The search code compiled for the finite check. It depends only on Init. -/
target searchKernels pkg : Dynlib := do
  let objects ← #[`STM17.CellEnumeration, `STM17.PairKernel].mapM fun name => do
    let some mod := pkg.findModule? name
      | error s!"Missing native kernel module {name}"
    mod.oExport.fetch
  buildSharedLib "searchKernels" (pkg.sharedLibDir / nameToSharedLib "searchKernels") objects #[]
    (traceArgs := #["-fuse-ld=bfd"]) (linker := "cc")

private def workers : Nat :=
  max 1 (((get_config? proofThreads).getD "4").toNat?.getD 4)

/-- Lean's task pool has one thread per `-j` worker. Lean stops with an error
when its memory use passes the `-M` limit, also during the search.
`-KproofMemory` (in MB) replaces the default of 48 GiB. -/
private def proofArgs : Array String :=
  let memory := ((get_config? proofMemory).bind String.toNat?).getD 49152
  #[s!"-j{workers}", s!"-M{memory}"]

/-- The theorem, its audit and every proof that needs no compiled search. -/
@[default_target]
lean_lib STM17 where
  roots := #[`STM17, `Audit]

/-- The complete search for the 17 bound. `STM17` imports it. -/
lean_lib SearchCheck where
  roots := #[`STM17.SearchResult]
  dynlibs := #[searchKernels]
  weakLeanArgs := proofArgs

