module

public import Toolkit.Foundations.Operator.HilbertWordIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordDecomposition

/-!
# Word-length phases on the word Hilbert sum

Multiplying the coordinate of a word of length n by z to the power n
gives a unitary for each scalar of norm one. Creation gains a factor of z
under this unitary, and the empty-word coordinate is fixed.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped ENNReal BigOperators

variable {I H : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "W" => WordHilbertSum I H

def wordGaugeVector (z : ℂ) (hz : ‖z‖ = 1) (v : W) : W :=
  ⟨fun w => z ^ w.length • v w, memℓp_gen <| by
    simpa only [norm_smul, norm_pow, hz, one_pow, one_mul] using
      (lp.memℓp v).summable l2Exponent_pos⟩

@[simp]
theorem wordGaugeVector_apply (z : ℂ) (hz : ‖z‖ = 1) (v : W) (w : List I) :
    wordGaugeVector z hz v w = z ^ w.length • v w :=
  rfl

theorem norm_wordGaugeVector (z : ℂ) (hz : ‖z‖ = 1) (v : W) :
    ‖wordGaugeVector z hz v‖ = ‖v‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) l2Exponent_pos.ne').mp
  calc
    ‖wordGaugeVector z hz v‖ ^ ENNReal.toReal (2 : ℝ≥0∞) =
        ∑' w : List I, ‖wordGaugeVector z hz v w‖ ^ ENNReal.toReal (2 : ℝ≥0∞) :=
      lp.norm_rpow_eq_tsum l2Exponent_pos _
    _ = ∑' w : List I, ‖v w‖ ^ ENNReal.toReal (2 : ℝ≥0∞) := by
      apply tsum_congr
      intro w
      rw [wordGaugeVector_apply, norm_smul, norm_pow, hz, one_pow, one_mul]
    _ = _ := (lp.norm_rpow_eq_tsum l2Exponent_pos v).symm
def wordGaugeIsometry (z : ℂ) (hz : ‖z‖ = 1) : W →ₗᵢ[ℂ] W where
  toFun := wordGaugeVector z hz
  map_add' v w := by
    apply lp.ext
    funext i
    simp only [wordGaugeVector_apply, lp.coeFn_add, Pi.add_apply, smul_add]
  map_smul' c v := by
    apply lp.ext
    funext i
    simp only [wordGaugeVector_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_smul]
    rw [mul_comm]
  norm_map' := norm_wordGaugeVector z hz

theorem wordGaugeIsometry_surjective (z : ℂ) (hz : ‖z‖ = 1) :
    Function.Surjective (wordGaugeIsometry (I := I) (H := H) z hz) := by
  have hz₀ : z ≠ 0 := by
    intro h
    exact zero_ne_one (by simpa only [h, norm_zero] using hz)
  have hInv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  intro v
  refine ⟨wordGaugeVector z⁻¹ hInv v, ?_⟩
  apply lp.ext
  funext w
  change z ^ w.length • (z⁻¹ ^ w.length • v w) = v w
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hz₀, one_pow, one_smul]

def wordGaugeEquiv (z : ℂ) (hz : ‖z‖ = 1) : W ≃ₗᵢ[ℂ] W :=
  LinearIsometryEquiv.ofSurjective (wordGaugeIsometry z hz) (wordGaugeIsometry_surjective z hz)

theorem wordGaugeEquiv_apply (z : ℂ) (hz : ‖z‖ = 1) (v : W) (w : List I) :
    wordGaugeEquiv z hz v w = z ^ w.length • v w := by
  rw [wordGaugeEquiv, LinearIsometryEquiv.coe_ofSurjective] <;> rfl

theorem wordGaugeEquiv_single (z : ℂ) (hz : ‖z‖ = 1) (w : List I) (x : H) :
    wordGaugeEquiv z hz (lp.single (E := fun _ : List I => H) 2 w x) =
      lp.single 2 w (z ^ w.length • x) := by
  apply lp.ext
  funext k
  by_cases h : k = w
  · subst k
    simp only [wordGaugeEquiv_apply, lp.single_apply_self]
  · simp only [wordGaugeEquiv_apply,
      lp.single_apply_ne (E := fun _ : List I => H) 2 w x h,
      lp.single_apply_ne (E := fun _ : List I => H) 2 w (z ^ w.length • x) h, smul_zero]

theorem wordGaugeEquiv_creation (z : ℂ) (hz : ‖z‖ = 1) (i : I) (v : W) :
    wordGaugeEquiv z hz (wordCreation i v) = z • wordCreation i (wordGaugeEquiv z hz v) := by
  let U := wordGaugeEquiv (I := I) (H := H) z hz
  let T := U.toLinearIsometry.toContinuousLinearMap
  have hT : T.comp (wordCreation i) = z • (wordCreation i).comp T := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro w
    apply ContinuousLinearMap.ext
    intro x
    change U (wordCreation i (lp.single (E := fun _ : List I => H) 2 w x)) =
      z • wordCreation i (U (lp.single (E := fun _ : List I => H) 2 w x))
    simp only [U, wordCreation_apply_single, wordGaugeEquiv_single]
    rw [← lp.single_smul, smul_smul, List.length_cons, pow_succ']
  exact DFunLike.congr_fun hT v

theorem wordGaugeEquiv_empty (z : ℂ) (hz : ‖z‖ = 1) (x : H) :
    wordGaugeEquiv z hz (wordEmptyEmbedding (I := I) x) = wordEmptyEmbedding x := by
  simp only [wordEmptyEmbedding, lp.singleContinuousLinearMap_apply, wordGaugeEquiv_single,
    List.length_nil, pow_zero, one_smul]

#print axioms wordGaugeEquiv
#print axioms wordGaugeEquiv_creation
#print axioms wordGaugeEquiv_empty

end Toolkit.Foundations.Operator