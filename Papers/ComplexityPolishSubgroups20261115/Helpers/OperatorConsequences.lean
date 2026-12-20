module

public import Papers.ComplexityPolishSubgroups20261115.Literature.OperatorScalarPublishedInput
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorAdjointCriterionAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImagesFromAdjoint

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels BidualImages
open scoped Ordinal Uniformity

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]

omit [CompleteSpace E] [SeparableSpace F] in
/-- The finite-dimensional branch uses continuity of the inverse on its actual range
and surjectivity of the adjoint from Hahn–Banach. -/
theorem finite_dimensional_range_adjoint_criterion [FiniteDimensional ℝ E]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (a : CountableOrdinal) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    InverseBorelClassLE (modelRangeInverse (A : E → F)) a ↔
      WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) a = univ := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have hFull := WeakStarDerivative.adjointImage_transfinite_univ A hA a
  obtain ⟨B, _, hInverse, hClass⟩ := finiteDimensional_inverse_borel_at_most A hA a
  have hEqual : B = modelRangeInverse (A : E → F) := by
    apply modelRangeInverse_unique _ hA
    rintro ⟨_, x, rfl⟩
    exact congrArg (A : E → F) (hInverse x)
  rw [hEqual] at hClass
  exact iff_of_true hClass hFull

-- @node: lem:range-adjoint-derived-set-criterion
lemma range_adjoint_derived_set_criterion [SeparableSpace E]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (a : CountableOrdinal) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    InverseBorelClassLE (modelRangeInverse (A : E → F)) a ↔
      WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) a = univ := by
  classical
  by_cases hFinite : FiniteDimensional ℝ E
  · let _ := hFinite
    exact finite_dimensional_range_adjoint_criterion A hA a
  · exact operator_inverse_iff_adjointDerived_eq_univ_of_scalar_classification A hA a
      (Literature.saintRaymondScalarClassification A hA)

-- @node: lem:inverse-class-one-closed-sum
lemma inverse_class_one_closed_sum [SeparableSpace E] (A : E →L[ℝ] F)
    (hA : Function.Injective A)
    (hInv : InverseBorelClassLE (modelRangeInverse (A : E → F)) CountableOrdinal.one) :
    IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint A).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E)) := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  have hFull := (range_adjoint_derived_set_criterion A hA CountableOrdinal.one).mp hInv
  have hOne : CountableOrdinal.one = CountableOrdinal.zero.succ := by
    apply Subtype.ext
    simp [CountableOrdinal.one, CountableOrdinal.zero]
  rw [hOne, WeakStarDerivative.transfinite_succ_eq_first] at hFull
  have hFirst : WeakStarDerivative.first (WeakStarDerivative.adjointImage A) = univ := by
    rw [WeakStarDerivative.transfinite_eq (WeakStarDerivative.adjointImage A) CountableOrdinal.zero,
      if_pos (show CountableOrdinal.zero.val = 0 from rfl)] at hFull
    exact hFull
  let M := strongTransposeRange A
  have hTotal : MTotal M := (MTotal_strongTransposeRange_iff A).mpr hA
  have hFirstM : WeakStarDerivative.first (pMWeakSubspace M) = univ := by
    change WeakStarDerivative.first (pMWeakSubspace (strongTransposeRange A)) = univ
    rw [pMWeakSubspace_strongTransposeRange]
    exact hFirst
  rw [strongBidualAdjoint_ker_eq_MPerp]
  exact isClosed_doubleDual_range_sup_annihilator_of_first_eq_univ M hTotal hFirstM

-- @node: lem:add-lem-bounded-images
lemma add_lem_bounded_images [SeparableSpace (StrongBidual E)]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (θ : CountableOrdinal) (hθ : 1 ≤ θ.val)
    (hPi : IsPi F (1 + θ.val + 1) (range A))
    {C : Set E} (hC : IsClosed C) (hBound : Bornology.IsBounded C) :
    IsPi F (1 + θ.val) (A '' C) := by
  let _ : SeparableSpace E := separableSpace_of_separable_bidual E
  exact isPi_bounded_image_of_saintRaymondCorollary42 A hA
    (Literature.saintRaymondScalarClassification A hA) θ hθ hPi hC hBound

end Papers.ComplexityPolishSubgroups20261115
