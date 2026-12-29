module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionModelSlices
public import Papers.ComplexityPolishSubgroups20261115.TAddCorSuccessorBidual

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
attribute [local instance] boundedImages_model_isTopologicalAddGroup boundedImages_model_continuousSMul
  boundedImages_model_polishSpace boundedImages_operator_range_metrizable

variable {E Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

local instance : BanachTree.FrechetSpace E := realBanachFrechet E
local instance : BanachTree.FrechetSpace Y := realBanachFrechet Y
local instance : PolynormableSpace ℝ Y := LocallyConvexSpace.toPolynormableSpace

/-- The first derived transpose range of the canonical model is the full dual
under the original upper bound in the extension theorem. -/
theorem operatorExtension_first_canonical_transpose_eq_univ
    (A : E →L[ℝ] Y) (hA : Function.Injective A) (η : CountableOrdinal)
    (hPi : IsPi Y (1 + η.val + 2) (range A)) :
    let M := canonicalModel A hA
    WeakStarDerivative.first (ModelTransposeRange (M.model31.N η) (M.model31.r η)) = univ := by
  let M := canonicalModel A hA
  have hPiSucc : IsPi Y (1 + η.succ.val + 1) (range A) := by
    simpa only [CountableOrdinal.succ_val, add_assoc, one_add_one_eq_two] using hPi
  have hAdjoint := (range_inverse_adjoint_criterion.2 A hA η.succ).1.mp hPiSucc
  change WeakStarDerivative.first (ModelTransposeRange (M.model31.N η) (M.model31.r η)) = univ
  rw [operatorModelTransposeRange_eq_adjointDerived A hA M η,
    ← WeakStarDerivative.transfinite_succ_eq_first]
  exact hAdjoint

/-- The image of every actual ball trace at the canonical stage has the required
multiplicative bound in the original target. -/
theorem operatorExtension_canonical_slice_isPi
    (A : E →L[ℝ] Y) (hA : Function.Injective A) (η : CountableOrdinal) (hη : 1 ≤ η.val)
    (hE4 : SeparableSpace (StrongBidual (StrongBidual E))) (b : ℝ) :
    let M := canonicalModel A hA
    IsPi Y (1 + η.val) ((operatorModelToAmbient A hA M η) '' bidualBallTrace (M.model31.r η) b) := by
  let M := canonicalModel A hA
  dsimp only
  rcases Ordinal.zero_or_succ_or_isSuccLimit η.val with hZero | ⟨γ, hγ⟩ | hLim
  · exact (not_le_of_gt zero_lt_one (hZero ▸ hη)).elim
  · have hγlt : γ < η.val := by rw [← hγ]; exact Order.lt_succ γ
    let δ : CountableOrdinal := ⟨γ, hγlt.trans η.property⟩
    have hδ : δ.succ = η := by
      apply Subtype.ext
      simpa only [δ, CountableOrdinal.succ_val, ← Order.succ_eq_add_one] using hγ
    rw [← hδ] at hη ⊢
    let r := M.model31.r δ.succ
    let v := operatorModelToAmbient A hA M δ.succ
    have hv := operatorModelToAmbient_injective A hA M δ.succ
    have hInv := operatorModelToAmbient_inverseBorelClassLE A hA M δ.succ
    have hRange := (operator_range_inverse_criterion v hv δ.succ).1.mpr hInv
    obtain ⟨B, hB⟩ := Cor125SuccessorBidual.add_cor_successor_bidual A hA δ hE4
    let _ : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
    let _ : NormedSpace ℝ B.Carrier := B.instNormedSpace
    let _ : CompleteSpace B.Carrier := B.instCompleteSpace
    let _ : SeparableSpace (StrongBidual B.Carrier) := hB
    exact isPi_bidualBallTrace_image_of_banachPresentation r v hv B.linearEquiv δ.succ hη hRange b
  · exact isPi_bidualBallTrace_image_of_limit (M.model31.r η) (operatorModelToAmbient A hA M η)
      (operatorModelToAmbient_injective A hA M η) η hLim
      (operatorModelToAmbient_inverseBorelClassLE A hA M η) b

end Papers.ComplexityPolishSubgroups20261115
