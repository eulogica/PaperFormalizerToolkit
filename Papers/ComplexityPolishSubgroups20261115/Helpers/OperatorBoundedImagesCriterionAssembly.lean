module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRangeInverseCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order Topology TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal Uniformity

universe u

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

attribute [local instance] boundedImages_model_isTopologicalAddGroup boundedImages_model_continuousSMul
  boundedImages_model_t2Space boundedImages_model_polynormableSpace

theorem boundedImages_model_polishSpace (X : SeparableFrechetSpace.{u}) :
    @PolishSpace X.Carrier X.instTopologicalSpace := by
  rw [X.topology_eq_uniform]
  let _ : UniformSpace X.Carrier := X.instUniformSpace
  let _ : TopologicalSpace X.Carrier := X.instUniformSpace.toTopologicalSpace
  let _ : AddCommGroup X.Carrier := X.instAddCommGroup
  let _ : IsUniformAddGroup X.Carrier := X.instFrechetSpace.toIsUniformAddGroup
  let _ : CompleteSpace X.Carrier := X.instFrechetSpace.toCompleteSpace
  let _ : MetrizableSpace X.Carrier := X.instFrechetSpace.toMetrizableSpace
  have hSep : @SeparableSpace X.Carrier X.instUniformSpace.toTopologicalSpace := by
    rw [← X.topology_eq_uniform]
    exact X.instSeparableSpace
  let _ : SeparableSpace X.Carrier := hSep
  let _ : (𝓤 X.Carrier).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstance

attribute [local instance] boundedImages_model_polishSpace boundedImages_operator_range_metrizable
  CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [TopologicalSpace.SeparableSpace F]

/-- The bounded-image classification assembled from the actual canonical model and the
proved range–inverse criterion. The full-derived consequence and the first-derived-set
bounded-image implication are explicit interfaces in this assembly. -/
theorem isPi_bounded_image_of_adjoint_and_first_derived
    [TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E))]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (θ : CountableOrdinal) (hθ : 1 ≤ θ.val)
    (hPi : IsPi F (1 + θ.val + 1) (range A)) {C : Set E} (hC : IsClosed C) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    (WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) θ = univ) →
    (∀ (X : SeparableFrechetSpace.{u}) (r : DomainToModelCLM (E := E) X),
      Function.Injective r → WeakStarDerivative.first (ModelTransposeRange X r) = univ →
        IsGδ (r '' C)) →
    IsPi F (1 + θ.val) (A '' C) := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let _ : TopologicalSpace.SeparableSpace E := separableSpace_of_separable_bidual E
  let _ : BanachTree.FrechetSpace E := realBanachFrechet E
  let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : PolishSpace F := inferInstance
  let _ : PolishSpace E := inferInstance
  dsimp only
  intro hDerived hFirstImage
  rcases Ordinal.zero_or_succ_or_isSuccLimit θ.val with hZero | ⟨γ, hγ⟩ | hLim
  · exact (not_le_of_gt zero_lt_one (hZero ▸ hθ)).elim
  · have hγlt : γ < θ.val := by rw [← hγ]; exact Order.lt_succ γ
    let δ : CountableOrdinal := ⟨γ, hγlt.trans θ.property⟩
    have hδ : δ.succ = θ := by
      apply Subtype.ext
      simpa only [δ, CountableOrdinal.succ_val, ← Order.succ_eq_add_one] using hγ
    let _ : MetrizableSpace (LinearMap.range A.toLinearMap) := boundedImages_operator_range_metrizable A
    let M := canonicalModel A hA
    let X := M.model31.N δ
    let r := M.model31.r δ
    let v := operatorModelToAmbient A hA M δ
    have hv := operatorModelToAmbient_injective A hA M δ
    have hInverse := operatorModelToAmbient_inverseBorelClassLE A hA M δ
    have hVRange : IsPi F (1 + δ.val + 1) (range v) :=
      (operator_range_inverse_criterion v hv δ).1.mpr hInverse
    rw [← hδ]
    refine isPi_bounded_image_successor_of_model_range_and_first A hA M δ (hδ ▸ hDerived) hVRange ?_
    intro hFirst
    apply hFirstImage X r (M.model31.r_injective δ)
    rw [modelTransposeRange_eq_ordinary_adjoint X r]
    exact hFirst
  · have hCriterion := operator_range_inverse_criterion A hA θ
    have hInv := hCriterion.1.mp hPi
    have hRange := hCriterion.2 (Or.inr hLim) hPi
    exact isPi_image_of_closed_inverse_and_range hA θ hInv hRange hC

end Papers.ComplexityPolishSubgroups20261115
