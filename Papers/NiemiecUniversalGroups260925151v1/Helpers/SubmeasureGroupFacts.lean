module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.SubmeasurePrimitives

/-! Countability of the step functions and completeness of the submeasure group. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace

-- @node: booleanSteps_countable
/-- [The group of Boolean step functions with values modulo a nonzero integer on a countable
Boolean algebra is countable](goal). -/
lemma booleanSteps_countable {B : Type u} [BooleanAlgebra B] [Countable B]
    (N : ℕ) [NeZero N] : Countable (booleanSteps B N) := by
  classical
  have cells (s : booleanSteps B N) (c : ZMod N) :
      ∃ b : B, ∀ χ, s.val χ = c ↔ χ b = true := by
    obtain ⟨t, ht, hp⟩ := booleanSteps_finite_partition N s
    exact hp (fun x ↦ x = c)
  let code (s : booleanSteps B N) (c : ZMod N) : B := Classical.choose (cells s c)
  apply Function.Injective.countable (f := code)
  intro s t hst
  apply Subtype.ext
  funext χ
  have hs := (Classical.choose_spec (cells s (s.val χ)) χ).mp rfl
  have he : code s (s.val χ) = code t (s.val χ) := congrFun hst (s.val χ)
  rw [show Classical.choose (cells s (s.val χ)) =
    Classical.choose (cells t (s.val χ)) from he] at hs
  exact ((Classical.choose_spec (cells t (s.val χ)) χ).mpr hs).symm

-- @node: submeasureGroup_complete_separable
/-- If [the submeasure is nonzero and pathological on a countable Boolean algebra](hyp:hφ) and
[the exponent parameter is at least two](hyp:hN),
[the submeasure group is completely metrizable and separable](goal). -/
lemma submeasureGroup_complete_separable {B : Type u} [BooleanAlgebra B]
    (φ : BooleanSubmeasure B) (hφ : NonzeroPathologicalSubmeasure φ)
    (N : ℕ) (hN : SubmeasureExponentParameter N) :
    IsCompletelyMetrizableSpace (submeasureGroup φ N) ∧
      SeparableSpace (submeasureGroup φ N) := by
  have : NeZero N := ⟨by unfold SubmeasureExponentParameter at hN; omega⟩
  have : Countable B := hφ.1
  have : Countable (SubmeasureSteps φ N) := booleanSteps_countable N
  haveI : Countable (SeparationQuotient (SubmeasureSteps φ N)) := by
    change Countable (Quotient _)
    infer_instance
  change IsCompletelyMetrizableSpace
      (UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N))) ∧
    SeparableSpace (UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N)))
  exact ⟨inferInstance, inferInstance⟩

end Papers.NiemiecUniversalGroups260925151v1
