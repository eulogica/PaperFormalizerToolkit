module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorAdjointCriterionModel
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorAdjointCriterionSource

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace CanonicalModels WeakStarDerivative
open scoped Uniformity

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [SeparableSpace F]

/-- The Banach adjoint part of the operator criterion, conditional only on the published
scalar classification of actual range functionals. -/
theorem operator_inverse_iff_adjointDerived_eq_univ_of_scalar_classification
    (A : E →L[ℝ] F) (hA : Function.Injective A) (a : CountableOrdinal)
    (hSource : SaintRaymondCorollary42RangeStatement A hA) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    InverseBorelClassLE (modelRangeInverse (A : E → F)) a ↔
      transfinite (adjointImage A) a = univ := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let _ : BanachTree.FrechetSpace E := realBanachFrechet E
  exact ⟨adjointDerived_eq_univ_of_inverse_of_saintRaymondCorollary42 A hA a hSource,
    inverse_of_full_adjointDerived_via_canonical_model A hA a⟩

end Papers.ComplexityPolishSubgroups20261115
