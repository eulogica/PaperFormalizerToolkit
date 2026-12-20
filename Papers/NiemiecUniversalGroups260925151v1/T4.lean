module

public import Papers.NiemiecUniversalGroups260925151v1.Basic
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueDynamics

/-! The cited generic extreme-amenability criterion in the two algebraic exponent regimes. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: thm:criterion-for-extreme-amenability
/-- The [generic extreme-amenability criterion](goal) asserts that, for every countable abelian
group with either no finite exponent or a finite exponent satisfying the cyclic-multiplicity
condition, the invariant group values whose completions are extremely amenable form
[a dense set](step:1) that is [a countable intersection of open sets](step:2), with no diameter
bound imposed.

Julien Melleray and Todor Tsankov (2013), Generic representations of abelian groups
and extreme amenability, Theorem 6.4. Handle: cite:melleray2013generic-theorem-6-4;
https://arxiv.org/abs/1107.1698. -/
def genericExtremeAmenabilityCriterion : Sort 0 :=
  ∀ (G : Type u) [AddCommGroup G], CriterionCountableAbelian G →
    CriterionExponentAlternative G →
      Dense (ExtremelyAmenableCompletionValues.{u, v} G ∞) ∧
        IsGδ (ExtremelyAmenableCompletionValues.{u, v} G ∞)

end Papers.NiemiecUniversalGroups260925151v1
