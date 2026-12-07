import Lean

/-!
Helpers used by the card-graph verifier and by the assembled end-to-end tree.

* `cg_exact_reverting e` — revert every hypothesis and close the goal with `e`.
  The assembled `Theorems/Thm_*.lean` files use it to link a card's statement
  to its (namespaced) proof term without restating binders.
* `#cg_check sol tgt prove|disprove` — fail unless `sol`'s type is defeq to the
  target's type (or to its negation), with the target's universes held rigid
  so an under-general proof is rejected.
* `#cg_assert_axioms n` — fail unless `n` uses only propext, Classical.choice
  and Quot.sound.

`cg_exact_reverting` and the universe handling in `#cg_check` follow `p2m_exact_reverting` and
`#p2m_type_eq` in `P2M/Util.lean` of https://github.com/anthropics/fermats-last-theorem
(Copyright 2026 Anthropic, PBC; Apache License 2.0).
-/

open Lean Elab Tactic Meta in
elab "cg_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "cg_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []

open Lean Elab Command Meta in
elab "#cg_check " sol:ident tgt:ident mode:ident : command => liftTermElabM do
  let env ← getEnv
  let some is := env.find? sol.getId
    | throwError m!"CG_NO_SOLUTION: no top-level constant `{sol.getId}`"
  let some it := env.find? tgt.getId
    | throwError m!"CG_NO_TARGET: unknown constant {tgt.getId}"
  match is with
  | .thmInfo _ | .defnInfo _ => pure ()
  | _ => throwError m!"CG_BAD_KIND: `{sol.getId}` must be a theorem"
  let ls ← is.levelParams.mapM fun _ => mkFreshLevelMVar
  let ts := is.type.instantiateLevelParams is.levelParams ls
  let want ← match mode.getId with
    | `prove => pure it.type
    | `disprove => pure (mkNot it.type)
    | m => throwError m!"CG_BAD_MODE: {m}"
  if ← isDefEq ts want then
    logInfo m!"CG_TYPE_EQ"
  else
    throwError m!"CG_TYPE_MISMATCH\n  solution : {ts}\n  expected : {want}"

open Lean Elab Command in
elab "#cg_assert_axioms " n:ident : command => do
  let some _ := (← getEnv).find? n.getId
    | throwError m!"unknown constant {n.getId}"
  let axs ← liftCoreM <| Lean.collectAxioms n.getId
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.toList.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"CG_AXIOMS_OK {axs.toList}"
  else
    throwError m!"CG_BAD_AXIOMS {bad}"

/- `#cg_not_restatement child parent` fails with CG_RESTATEMENT if the child card's
statement is definitionally the parent's: a "decomposition" that just renames the goal
(the offloading failure seen in LEAP and AlphaProof Nexus). -/
open Lean Elab Command Meta in
elab "#cg_not_restatement " child:ident parent:ident : command => liftTermElabM do
  let env ← getEnv
  let some ic := env.find? child.getId | throwError m!"unknown constant {child.getId}"
  let some ip := env.find? parent.getId | throwError m!"unknown constant {parent.getId}"
  let lc ← ic.levelParams.mapM fun _ => mkFreshLevelMVar
  let tc := ic.type.instantiateLevelParams ic.levelParams lc
  if ← isDefEq tc ip.type then
    throwError m!"CG_RESTATEMENT: `{child.getId}` states exactly `{parent.getId}`"
  else
    logInfo m!"CG_NOT_RESTATEMENT {child.getId}"

/- `#cg_module_attrs M` lists the instances and simp lemmas declared in the imported module `M`
(as CG_INSTANCES [...] / CG_SIMPS [...]). Assembly uses it to switch off, in each proof file,
the instances and simp lemmas of modules that file did not see when it was verified. -/
open Lean Elab Command Meta in
elab "#cg_module_attrs " m:ident : command => liftTermElabM do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId | throwError m!"module {m.getId} is not imported"
  let simps ← getSimpTheorems
  let mut insts : Array Name := #[]
  let mut ss : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx && !n.isInternal then
      if ← isInstance n then insts := insts.push n
      if simps.isLemma (.decl n) then ss := ss.push n
  logInfo m!"CG_INSTANCES {insts.toList}"
  logInfo m!"CG_SIMPS {ss.toList}"
