module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImagesCriterionAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImagesLimit
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedFirstStage
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorAdjointCriterionSource
public import Papers.ComplexityPolishSubgroups20261115.TAddLemGdelta

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels BidualImages
open scoped Ordinal Uniformity

universe u

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace (StrongBidual E)]

/-- Apply the closed-sum result and the saturation lemma to the same canonical
model operator. The model's stored topology is rewritten to its actual uniform topology. -/
theorem isGδ_bounded_image_of_full_first_model_transpose
    (X : SeparableFrechetSpace.{u}) (r : DomainToModelCLM (E := E) X)
    (hr : Function.Injective r) (hFirst : WeakStarDerivative.first (ModelTransposeRange X r) = univ)
    {C : Set E} (hC : IsClosed C) (hBound : Bornology.IsBounded C) : IsGδ (r '' C) := by
  let _ : TopologicalSpace.SeparableSpace E := separableSpace_of_separable_bidual E
  have hClosed := isClosed_model_bidual_sum_of_full_first_transpose X r hr hFirst
  rcases X with @⟨V, iAdd, iModule, iUniform, _, iFrechet, _, _⟩
  subst_vars
  let _ : AddCommGroup V := iAdd
  let _ : Module ℝ V := iModule
  let _ : UniformSpace V := iUniform
  let _ : BanachTree.FrechetSpace V := iFrechet
  exact BorelHierarchy.isGδ_of_isPi_two (add_lem_gdelta r hr hClosed hC hBound)

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]

/-- The full bounded-image proof once the original operator is known to have reached
the whole dual at `θ`. This leaves exactly the adjoint criterion as an explicit argument. -/
theorem isPi_bounded_image_of_full_adjoint_derivation
    (A : E →L[ℝ] F) (hA : Function.Injective A) (θ : CountableOrdinal) (hθ : 1 ≤ θ.val)
    (hPi : IsPi F (1 + θ.val + 1) (range A)) {C : Set E} (hC : IsClosed C)
    (hBound : Bornology.IsBounded C) :
    let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    (WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage A) θ = univ) →
    IsPi F (1 + θ.val) (A '' C) := by
  let _ : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  dsimp only
  intro hDerived
  apply isPi_bounded_image_of_adjoint_and_first_derived A hA θ hθ hPi hC hDerived
  intro X r hr hFirst
  exact isGδ_bounded_image_of_full_first_model_transpose X r hr hFirst hC hBound

/-- The full bounded-image statement with the exact scalar operator-range
classification from Saint-Raymond's Corollary 42 supplied explicitly. -/
theorem isPi_bounded_image_of_saintRaymondCorollary42
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (hSource : SaintRaymondCorollary42RangeStatement A hA)
    (θ : CountableOrdinal) (hθ : 1 ≤ θ.val)
    (hPi : IsPi F (1 + θ.val + 1) (range A))
    {C : Set E} (hC : IsClosed C) (hBound : Bornology.IsBounded C) :
    IsPi F (1 + θ.val) (A '' C) := by
  by_cases hLim : Order.IsSuccLimit θ.val
  · exact isPi_bounded_image_limit A hA θ hLim hPi hC
  · let _ : TopologicalSpace.SeparableSpace E := separableSpace_of_separable_bidual E
    let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let _ : PolishSpace F := inferInstance
    let _ : PolishSpace E := inferInstance
    have hInv := (operator_range_inverse_criterion A hA θ).1.mp hPi
    exact isPi_bounded_image_of_full_adjoint_derivation A hA θ hθ hPi hC hBound
      (adjointDerived_eq_univ_of_inverse_of_saintRaymondCorollary42 A hA θ hSource hInv)

end Papers.ComplexityPolishSubgroups20261115
