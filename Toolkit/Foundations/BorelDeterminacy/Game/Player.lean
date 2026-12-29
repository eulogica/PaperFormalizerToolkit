/-
Adapted from BorelDet/Game/player.lean of Sven Manthe's formalization of
Borel determinacy,
https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean, at commit
42bc874b2357ca7e7573b31854a0d09761e11e41, Apache License 2.0 (see BorelDeterminacy/LICENSE.txt).
Changed: ported to the Lean and Mathlib versions of this repository and to the module system.
-/
module

public import Toolkit.Foundations.BorelDeterminacy.Basic.General

/-!
# Players and positions

The two players of a Gale–Stewart game and the positions at which a player has to move.
-/

@[expose] public section

namespace GaleStewartGame

/-- a player in a Gale-Stewart game -/
inductive Player
  | zero
  | one

section
open Lean Meta Elab Tactic Term Qq
elab "casesPlayer" : tactic => withMainContext do
  for hyp in ← getLCtx do
    if ← isDefEq (← instantiateMVars hyp.type) q(Player) then
      let syn ← exprToSyntax hyp.toExpr
      evalTactic (← `(tactic | cases $syn:term))
      return
  throwError "no variable of type player"
macro "casesPlayers" : tactic => `(tactic | focus repeat all_goals casesPlayer)
attribute [simp_isPosition]
  iff_true iff_false true_iff false_iff
  and_true true_and and_false false_and
  or_true true_or or_false false_or

  ite_eq_iff eq_ite_iff ite_prop_iff_or

macro "synth_isPosition" : tactic =>
  `(tactic | first | done |
  (casesPlayers <;> (try apply_fun List.length at *) <;>
    simpAtStar (config := {failIfUnchanged := false}) only [simp_isPosition, simp_lengths,
      reduceCtorEq] <;>

    omega))
end

variable {A : Type*} (x : List A) (p q : Player)
namespace Player
def toNat : Player → ℕ
  | zero => 0
  | one => 1
@[simp_isPosition] def apply_ite_toNat := apply_ite toNat
@[simp, simp_isPosition] lemma zero_toNat : zero.toNat = 0 := rfl
@[simp, simp_isPosition] lemma one_toNat : one.toNat = 1 := rfl
@[ext] lemma ext (h : p.toNat = q.toNat) : p = q := by synth_isPosition

def swap : Player → Player
  | zero => one
  | one => zero
@[simp_isPosition] def apply_ite_swap := apply_ite swap
@[simp, simp_isPosition] lemma swap_zero : zero.swap = one := rfl
@[simp, simp_isPosition] lemma swap_one : one.swap = zero := rfl

/-- if `p` moves in position `[]`, then `p.residual x` moves in position `x` -/
@[simp_isPosition] def residual := if x.length % 2 = 0 then p else p.swap
end Player

/-- is player `p` to move in position `x`? -/
@[simp_isPosition] def IsPosition (x : List A) (p : Player) : Prop := x.length % 2 = p.toNat

namespace Player
@[simp] lemma residual_swap :
  (p.residual x).swap = p.swap.residual x := by synth_isPosition
@[simp] lemma residual_residual {x y : List A} :
  (p.residual x).residual y = p.residual (x ++ y) := by synth_isPosition
@[simp] lemma residual_even (h : x.length % 2 = 0) :
  p.residual x = p := by synth_isPosition
@[simp] lemma residual_odd (h : x.length % 2 = 1) :
  p.residual x = p.swap := by synth_isPosition
@[simp] lemma residual_append_both {y} : (p.residual (x ++ (y ++ x))) = p.residual y := by
  synth_isPosition
@[simp] lemma residual_cons {a} : (p.residual (a :: x)) = (p.residual x).swap := by
  synth_isPosition
@[simp] lemma residual_append_cons {a} {y} :
  (p.residual (x ++ a :: y)) = (p.residual (x ++ y)).swap := by synth_isPosition
@[simp] lemma residual_concat {a} : (p.residual (x ++ [a])) = (p.residual x).swap := by
  synth_isPosition
@[simp] lemma residual_concat2 {a b} : (p.residual (x ++ [a, b])) = p.residual x := by
  synth_isPosition
end Player

end GaleStewartGame
