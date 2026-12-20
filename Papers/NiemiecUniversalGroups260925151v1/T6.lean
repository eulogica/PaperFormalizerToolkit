module

public import Papers.NiemiecUniversalGroups260925151v1.T4
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueTruncation

/-! Generic bounded completions are extremely amenable under the algebraic regime. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: thm:generic-bounded-completion-is-extremely-amenable
/-- Assume [the generic extreme-amenability criterion for unbounded
values](hyp:genericExtremeAmenabilityCriterion_of_gate). For [an abelian group](hyp:G)
that [is countable](hyp:hcountable) and [either has no finite exponent or has finite exponent
satisfying the cyclic-multiplicity condition](hyp:hexponent), [the invariant values bounded
by one whose completions are extremely amenable form a dense set that is a countable
intersection of open sets](goal). -/
theorem genericBoundedCompletionExtremelyAmenable
    (genericExtremeAmenabilityCriterion_of_gate : genericExtremeAmenabilityCriterion.{u, v})
    (G : Type u) [AddCommGroup G]
    (hcountable : BoundedCompletionCountableAbelian G)
    (hexponent : BoundedCompletionExponentAlternative G) :
    Dense (ExtremelyAmenableCompletionValues.{u, v} G 1) ∧
      IsGδ (ExtremelyAmenableCompletionValues.{u, v} G 1) := by
  have hcriterion : CriterionExponentAlternative G := by
    rcases hexponent with hunbounded | ⟨⟨n, hn, hann⟩, hcondition⟩
    · left
      rintro ⟨n, hn, hann⟩
      obtain ⟨x, hx⟩ := hunbounded n hn
      exact hx (hann x)
    · exact Or.inr ⟨⟨n, hn, hann⟩, hcondition⟩
  obtain ⟨hdense, hdelta⟩ := genericExtremeAmenabilityCriterion_of_gate G hcountable hcriterion
  constructor
  · have hsurj : Function.Surjective (valueTruncate (G := G)) :=
      fun lam ↦ ⟨valueForgetBound lam, valueTruncate_forget lam⟩
    apply (hsurj.denseRange.dense_image continuous_valueTruncate hdense).mono
    rintro lam ⟨mu, hmu, rfl⟩
    exact extremelyAmenable_truncateValue mu.val hmu
  · exact hdelta.preimage continuous_valueForgetBound

end Papers.NiemiecUniversalGroups260925151v1
