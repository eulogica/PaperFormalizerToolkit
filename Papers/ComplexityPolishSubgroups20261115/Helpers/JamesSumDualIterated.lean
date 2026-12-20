module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDual
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualCountable
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesPublishedInputs

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.JamesSumDual

open TopologicalSpace
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
attribute [local instance] dualFamilyNormedAddCommGroup dualFamilyNormedSpace
attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- Transport of the actual dual across a linear isometry is isometric, by
precomposition with the inverse. -/
noncomputable def strongDualIsometryCongr {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) :
    StrongDual ℝ A ≃ₗᵢ[ℝ] StrongDual ℝ B where
  toLinearEquiv := (James.strongDualCongr e.toContinuousLinearEquiv).toLinearEquiv
  norm_map' f := by
    change ‖f.comp (e.symm : B →L[ℝ] A)‖ = ‖f‖
    exact f.opNorm_comp_linearIsometryEquiv e.symm

open James

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
/-- The first dual of the literal James sum, with every coordinate pairing exposed by
`lpTwoDualLinearIsometryEquiv_apply`. -/
noncomputable def jamesDirectSumFirstDualIsometry :
    lp (fun _ : ℕ+ ↦ StrongDual ℝ JamesSpace) 2 ≃ₗᵢ[ℝ] StrongDual ℝ jamesDirectSum :=
  lpTwoDualLinearIsometryEquiv (X := fun _ : ℕ+ ↦ JamesSpace)

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def jamesDirectSumBidualIsometry :
    lp (fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ JamesSpace)) 2 ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ jamesDirectSum) :=
  (lpTwoDualLinearIsometryEquiv (X := fun _ : ℕ+ ↦ StrongDual ℝ JamesSpace)).trans
    (strongDualIsometryCongr jamesDirectSumFirstDualIsometry)

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def jamesDirectSumThirdDualIsometry :
    lp (fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace))) 2 ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum)) :=
  (lpTwoDualLinearIsometryEquiv (X := fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ JamesSpace))).trans
    (strongDualIsometryCongr jamesDirectSumBidualIsometry)

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
noncomputable def jamesDirectSumFourthDualIsometry :
    lp (fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) 2 ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum))) :=
  (lpTwoDualLinearIsometryEquiv
    (X := fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))).trans
    (strongDualIsometryCongr jamesDirectSumThirdDualIsometry)

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
theorem jamesDirectSum_separable_firstDual : SeparableSpace (StrongDual ℝ jamesDirectSum) := by
  let : ∀ _ : ℕ+, SeparableSpace (StrongDual ℝ JamesSpace) := fun _ ↦ James.james_duals_separable.2.1
  let : SeparableSpace (lp (fun _ : ℕ+ ↦ StrongDual ℝ JamesSpace) 2) := separableSpace_lpTwo
  exact jamesDirectSumFirstDualIsometry.surjective.denseRange.separableSpace
    jamesDirectSumFirstDualIsometry.continuous

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual fourth strong dual of the original `ℓ₂` sum of James spaces is
separable in its operator norm. -/
theorem jamesDirectSum_separable_fourthDual :
    SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum)))) := by
  let : ∀ _ : ℕ+, SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) :=
    fun _ ↦ James.james_duals_separable.2.2.2.2
  let : SeparableSpace (lp (fun _ : ℕ+ ↦ StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) 2) :=
    separableSpace_lpTwo
  exact jamesDirectSumFourthDualIsometry.surjective.denseRange.separableSpace
    jamesDirectSumFourthDualIsometry.continuous

end Papers.ComplexityPolishSubgroups20261115.JamesSumDual
