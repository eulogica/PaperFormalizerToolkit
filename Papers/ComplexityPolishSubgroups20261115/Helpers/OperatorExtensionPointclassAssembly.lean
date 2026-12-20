module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionConstruction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualOperatorBallTraces
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionSeparableBidual

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels BidualImages
open scoped Ordinal Uniformity

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm
attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace
attribute [local instance] boundedImages_model_continuousSMul boundedImages_operator_range_metrizable

variable {E Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

/-- The data and exact complexity conclusions of the compact additive extension. -/
structure CompactOperatorAdditiveExtension (A : E →L[ℝ] Y) (η : CountableOrdinal) where
  Carrier : Type u
  [instNormedAddCommGroup : NormedAddCommGroup Carrier]
  [instNormedSpace : NormedSpace ℝ Carrier]
  [instCompleteSpace : CompleteSpace Carrier]
  separable_bidual : SeparableSpace (StrongBidual Carrier)
  inclusion : E →L[ℝ] Carrier
  map : Carrier →L[ℝ] Y
  inclusion_closedEmbedding : IsClosedEmbedding inclusion
  map_injective : Function.Injective map
  map_compact : IsCompactOperator map
  extends_map : map.comp inclusion = A
  range_additive : IsSigma Y (1 + η.val + 1) (range map)
  range_not_multiplicative : ¬ IsPi Y (1 + η.val + 1) (range map)

/-- The quotient proof over the actual model from the original factorization. -/
theorem compactOperatorAdditiveExtension_of_model
    [SeparableSpace (StrongBidual (StrongBidual E))]
    (A : E →L[ℝ] Y) (η : CountableOrdinal) (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) (v : ModelToAmbientCLM X Y)
    (hr : Function.Injective r) (hv : Function.Injective v) (hFactor : v.comp r = A)
    (hCompact : IsCompactOperator A)
    (hW : IsClosed (((NormedSpace.inclusionInDoubleDual ℝ E).range ⊔
      (strongBidualAdjoint r).ker : Submodule ℝ (StrongBidual E)) : Set (StrongBidual E)))
    (hSlices : ∀ b : ℝ, IsPi Y (1 + η.val) (v '' bidualBallTrace r b))
    (hLow : ¬ IsPi Y (1 + η.val + 1) (range A)) :
    Nonempty (CompactOperatorAdditiveExtension A η) := by
  rcases X with @⟨N, iAdd, iModule, iUniform, iTopology, iFrechet, iSep, _⟩
  subst iTopology
  let _ : AddCommGroup N := iAdd
  let _ : Module ℝ N := iModule
  let _ : UniformSpace N := iUniform
  let _ : BanachTree.FrechetSpace N := iFrechet
  let _ : SeparableSpace N := iSep
  let Q := OperatorExtensionQuotient r
  let i := operatorExtensionInclusion r
  let S := operatorExtensionMap r v
  let _ : SeparableSpace (StrongBidual Q) := BidualSeparability.extensionQuotient_separable_bidual
    (operatorExtensionDomain r (canonicalStrongBidual N)) (operatorExtensionKernel r)
  let _ : SeparableSpace Q := separableSpace_of_separable_bidual Q
  let _ : CompleteSpace Q := completeSpace_operatorExtensionQuotient r
  let _ : PolishSpace Q := inferInstance
  have hi := isClosedEmbedding_operatorExtensionInclusion r hr hW
  have hS := injective_operatorExtensionMap r v hv
  have hc : IsCompactOperator S := isCompactOperator_operatorExtensionMap r v (hFactor.symm ▸ hCompact)
  have hExt := (operatorExtensionMap_comp_inclusion r v).trans hFactor
  have hTrace : canonicalStrongBidual N ⁻¹' range (strongBidualAdjoint r) =
      ⋃ n : ℕ, bidualBallTrace r (n + 1) := by
    rw [iUnion_bidualBallTrace_eq]
    ext y
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨strongBidualAdjoint r z, mem_range_self z,
        (congrArg StrongDual.toWeakDual hz).trans (canonicalStrongBidual_toWeakDual y)⟩
    · rintro ⟨_, ⟨z, rfl⟩, hEq⟩
      exact ⟨z, StrongDual.toWeakDual.injective (hEq.trans (canonicalStrongBidual_toWeakDual y).symm)⟩
  have hCover : range S = ⋃ n : ℕ, v '' bidualBallTrace r (n + 1) := by
    change range (operatorExtensionMap r v) = ⋃ n : ℕ, v '' bidualBallTrace r (n + 1)
    rw [range_operatorExtensionMap, hTrace, image_iUnion]
  obtain ⟨hSigma, hNotPi⟩ := extension_range_additive_and_not_multiplicative η A i S hS hExt
    hi.isClosed_range hLow _ hCover (fun n ↦ hSlices (n + 1))
  exact ⟨{ Carrier := Q
           instNormedAddCommGroup := inferInstance
           instNormedSpace := inferInstance
           instCompleteSpace := inferInstance
           separable_bidual := inferInstance
           inclusion := i
           map := S
           inclusion_closedEmbedding := hi
           map_injective := hS
           map_compact := hc
           extends_map := hExt
           range_additive := hSigma
           range_not_multiplicative := hNotPi }⟩

end Papers.ComplexityPolishSubgroups20261115
