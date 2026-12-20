module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Rescaling a unitary by a unit complex scalar gives another unitary. -/
def phaseMultiply (c : ℂ) (hc : ‖c‖ = 1) (U : H ≃ₗᵢ[ℂ] H) : H ≃ₗᵢ[ℂ] H := by
  have hc0 : c ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hc
    norm_num at hc
  refine
    { toLinearEquiv :=
        { toFun := fun x => c • U x
          invFun := fun x => c⁻¹ • U.symm x
          left_inv := by
            intro x
            change c⁻¹ • U.symm (c • U x) = x
            rw [map_smul, U.symm_apply_apply, smul_smul,
              inv_mul_cancel₀ hc0, one_smul]
          right_inv := by
            intro x
            change c • U (c⁻¹ • U.symm x) = x
            rw [map_smul, U.apply_symm_apply, smul_smul,
              mul_inv_cancel₀ hc0, one_smul]
          map_add' := by
            intro x y
            change c • U (x + y) = c • U x + c • U y
            rw [map_add, smul_add]
          map_smul' := by
            intro d x
            change c • U (d • x) = d • (c • U x)
            rw [U.map_smul]
            simp only [smul_smul]
            exact congrArg (fun a : ℂ => a • U x) (mul_comm c d) }
      norm_map' := by
        intro x
        change ‖c • U x‖ = ‖x‖
        rw [norm_smul, hc, one_mul, U.norm_map] }

@[simp] theorem unitaryOperator_phaseMultiply_apply (c : ℂ) (hc : ‖c‖ = 1)
    (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    unitaryOperator (phaseMultiply c hc U) x = c • unitaryOperator U x := by
  simp [unitaryOperator, phaseMultiply]

@[simp] theorem unitaryOperator_phaseMultiply_symm_apply (c : ℂ) (hc : ‖c‖ = 1)
    (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    unitaryOperator (phaseMultiply c hc U).symm x = c⁻¹ • unitaryOperator U.symm x := by
  change (phaseMultiply c hc U).symm x = c⁻¹ • U.symm x
  have hc0 : c ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hc
    norm_num at hc
  apply (phaseMultiply c hc U).injective
  calc
    phaseMultiply c hc U ((phaseMultiply c hc U).symm x) = x :=
      (phaseMultiply c hc U).apply_symm_apply x
    _ = phaseMultiply c hc U (c⁻¹ • U.symm x) := by
      change x = c • U (c⁻¹ • U.symm x)
      rw [U.map_smul, U.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hc0, one_smul]

theorem conjugationLinear_phaseMultiply (hs : HilbertSchmidtIdeal H)
    (c : ℂ) (hc : ‖c‖ = 1) (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    conjugationLinear hs (phaseMultiply c hc U) x = conjugationLinear hs U x := by
  apply hs.injective
  ext z
  have hc0 : c ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hc
    norm_num at hc
  simp only [conjugationLinear_apply, unitaryOperator_phaseMultiply_apply,
    unitaryOperator_phaseMultiply_symm_apply, hs.leftMultiply_operator,
    hs.rightMultiply_operator, ContinuousLinearMap.comp_apply]
  simp only [map_smul, smul_smul]
  rw [mul_inv_cancel₀ hc0, one_smul]

@[simp] theorem unitaryOperator_trans_apply (U V : H ≃ₗᵢ[ℂ] H) (x : H) :
    unitaryOperator (U.trans V) x = unitaryOperator V (unitaryOperator U x) := by
  change V (U x) = V (U x)
  rfl

theorem unitaryOperator_trans_symm_apply (U V : H ≃ₗᵢ[ℂ] H) (x : H) :
    unitaryOperator (U.trans V).symm x =
      unitaryOperator U.symm (unitaryOperator V.symm x) := by
  change (U.trans V).symm x = U.symm (V.symm x)
  apply (U.trans V).injective
  calc
    (U.trans V) ((U.trans V).symm x) = x := (U.trans V).apply_symm_apply x
    _ = (U.trans V) (U.symm (V.symm x)) := by
      change x = V (U (U.symm (V.symm x)))
      simp

theorem conjugationLinear_trans (hs : HilbertSchmidtIdeal H)
    (U V : H ≃ₗᵢ[ℂ] H) :
    conjugationLinear hs (U.trans V) =
      (conjugationLinear hs V).comp (conjugationLinear hs U) := by
  ext x
  apply hs.injective
  ext z
  simp only [LinearMap.comp_apply, conjugationLinear_apply,
    hs.leftMultiply_operator, hs.rightMultiply_operator,
    ContinuousLinearMap.comp_apply, unitaryOperator_trans_apply,
    unitaryOperator_trans_symm_apply]

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction

end
