/-
Adapted from BorelDet/Basic/meta.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Mathlib.Tactic
public meta import Mathlib.Tactic

/-!
# Simplification sets and tactics for lengths and positions

The simp sets `simp_lengths`, `simp_fixing` and `simp_isPosition` and the tactics that use them.
-/

public section

register_simp_attr simp_lengths
register_simp_attr simp_fixing
register_simp_attr simp_isPosition

end

public meta section

open Lean Meta Elab Tactic Term

section simpAtStar

def Lean.MVarId.getPropHyps (mvarId : MVarId) : MetaM (Array FVarId) := do
  mvarId.withContext do
  let mut result := #[]
  for ldecl in ← getLCtx do
    if !ldecl.isImplementationDetail && (← isProp ldecl.type) && !ldecl.hasValue then
      result := result.push ldecl.fvarId
  return result

def simpLocationAtStar (ctx : Simp.Context)
  (simprocs : Simp.SimprocsArray)
  (discharge? : Option Simp.Discharge := none) :
  Tactic.TacticM Simp.Stats := do
    Tactic.withMainContext do
      go (← (← Tactic.getMainGoal).getPropHyps) (simplifyTarget := true)
where
  go (fvarIdsToSimp : Array FVarId) (simplifyTarget : Bool) :
    TacticM Simp.Stats := do
    let mvarId ← getMainGoal
    let (result?, stats) ← simpGoal mvarId ctx (simprocs := simprocs)
      (simplifyTarget := simplifyTarget) (discharge? := discharge?) (fvarIdsToSimp := fvarIdsToSimp)
    match result? with
    | none => replaceMainGoal []
    | some (_, mvarId) => replaceMainGoal [mvarId]
    return stats

syntax (name := simpAtStar) "simpAtStar" (Parser.Tactic.config)?
  (Parser.Tactic.discharger)? (&" only")?
  (" [" withoutPosition((Parser.Tactic.simpStar
    <|> Lean.Parser.Tactic.simpErase <|> Parser.Tactic.simpLemma),*,?) "]")? : tactic
set_option linter.unusedVariables false in
@[tactic simpAtStar] def evalSimpAtStar : Tactic :=
  fun stx => withMainContext do withSimpDiagnostics do
  let { ctx, simprocs, dischargeWrapper, simpArgs } ←
    mkSimpContext stx (eraseLocal := false)
  let stats ← dischargeWrapper.with fun discharge? =>
    simpLocationAtStar ctx simprocs discharge?
  return stats.diag
end simpAtStar
