module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseNaturalAverageFields
import Mathlib.Tactic.Abel

/-!
# Rank-one trace-class estimates for finite-dimensional averaging

The norm estimate is derived from the named Palmer trace pairing and
duality results. The unit-vector case gives the modulus used in the
coalescence proof for the CAR averaging operators.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter InnerProductSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The S₂-product estimate in the source-selected S₁ norm. -/
theorem norm_traceProduct_adjoint_le (x y : Schatten2 H) :
    ‖(traceData H).product ((hsData H).adjoint x) y‖ ≤ ‖x‖ * ‖y‖ := by
  let P := (palmer_theorem_9_1_39 H).pairing
  refine NormedSpace.norm_le_dual_bound ℂ _ (mul_nonneg (norm_nonneg x) (norm_nonneg y)) ?_
  intro f
  obtain ⟨A, rfl⟩ := (palmer_theorem_9_1_39 H).pairing_surjective f
  have hProduct :
      (traceData H).rightMultiply ((traceData H).product ((hsData H).adjoint x) y) A =
        (traceData H).product ((hsData H).adjoint x) ((hsData H).rightMultiply y A) := by
    apply (traceData H).injective
    rw [(traceData H).rightMultiply_operator, (traceData H).product_operator,
      (traceData H).product_operator, (hsData H).rightMultiply_operator] <;>
      exact ContinuousLinearMap.comp_assoc _ _ _
  change ‖(P A) ((traceData H).product ((hsData H).adjoint x) y)‖ ≤
    ‖x‖ * ‖y‖ * ‖P A‖
  rw [show ∀ T, P A T = (traceData H).trace ((traceData H).rightMultiply T A) from
    (palmer_theorem_9_1_39 H).pairing_eq A, hProduct,
    ← (traceData H).hilbertSchmidt_inner_trace, P.norm_map]
  calc
    ‖inner ℂ x ((hsData H).rightMultiply y A)‖ ≤
        ‖x‖ * ‖(hsData H).rightMultiply y A‖ := norm_inner_le_norm x _
    _ ≤ ‖x‖ * (‖y‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left ((hsData H).rightMultiply_bound y A) (norm_nonneg x)
    _ = _ := (mul_assoc _ _ _).symm

/-- Realize a rank-one operator in S₁ using a fixed unit reference vector. -/
noncomputable def traceRankOne (e x y : H) : Schatten1 H :=
  (traceData H).product ((hsData H).adjoint (hsRankOne (hsData H) e x))
    (hsRankOne (hsData H) e y)

private theorem traceRankOne_comp_formula (a b c d : H) :
    (rankOne ℂ a b).comp (rankOne ℂ c d) = inner ℂ b c • rankOne ℂ a d := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    rankOne_apply, inner_smul_right, smul_smul, mul_comm]

theorem traceRankOne_operator {e : H} (he : ‖e‖ = 1) (x y : H) :
    (traceData H).toOperator (traceRankOne e x y) = rankOne ℂ x y := by
  rw [traceRankOne, (traceData H).product_operator, (hsData H).adjoint_operator,
    hsRankOne_operator, hsRankOne_operator, ContinuousLinearMap.star_eq_adjoint,
    adjoint_rankOne, traceRankOne_comp_formula, inner_self_eq_norm_sq_to_K, he] <;> simp

theorem norm_traceRankOne_le {e : H} (he : ‖e‖ = 1) (x y : H) :
    ‖traceRankOne e x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold traceRankOne
  exact (norm_traceProduct_adjoint_le _ _).trans
    (by simp only [hsRankOne_norm, he, one_mul] <;> exact le_rfl)

theorem trace_traceRankOne {e : H} (he : ‖e‖ = 1) (x y : H) :
    (traceData H).trace (traceRankOne e x y) = inner ℂ y x := by
  have hRev :
      (traceData H).product (hsRankOne (hsData H) e y)
          ((hsData H).adjoint (hsRankOne (hsData H) e x)) =
        inner ℂ y x • collapseRankOneDensity e := by
    apply (traceData H).injective
    rw [(traceData H).product_operator, (hsData H).adjoint_operator,
      hsRankOne_operator, hsRankOne_operator, ContinuousLinearMap.star_eq_adjoint,
      adjoint_rankOne, traceRankOne_comp_formula, map_smul,
      collapseRankOneDensity_operator he]
  rw [traceRankOne, (traceData H).trace_product_cyclic, hRev, map_smul,
    collapseRankOneDensity_trace he, smul_eq_mul, mul_one]

theorem traceRankOne_sub_sub {e : H} (he : ‖e‖ = 1) (x y η ζ : H) :
    traceRankOne e x η - traceRankOne e y ζ =
      traceRankOne e (x - y) η + traceRankOne e y (η - ζ) := by
  apply (traceData H).injective
  simp only [map_sub, map_add, traceRankOne_operator he]
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, rankOne_apply,
    inner_sub_left, smul_sub, sub_smul] <;> abel

theorem norm_traceRankOne_sub_sub_le {e : H} (he : ‖e‖ = 1) (x y η ζ : H) :
    ‖traceRankOne e x η - traceRankOne e y ζ‖ ≤
      ‖x - y‖ * ‖η‖ + ‖y‖ * ‖η - ζ‖ := by
  rw [traceRankOne_sub_sub he]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_traceRankOne_le he (x - y) η) (norm_traceRankOne_le he y (η - ζ)))

theorem continuous_traceRankOne {e : H} (he : ‖e‖ = 1) :
    Continuous (fun p : H × H => traceRankOne e p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x, y⟩
  apply (tendsto_iff_dist_tendsto_zero).2
  have hleft : Continuous (fun p : H × H => ‖p.1 - x‖) :=
    (continuous_fst.sub continuous_const).norm
  have hright : Continuous (fun p : H × H => ‖p.2 - y‖) :=
    (continuous_snd.sub continuous_const).norm
  have hConst : Continuous (fun _ : H × H => ‖x‖) := continuous_const
  have hContinuous :
      Continuous (fun p : H × H => ‖p.1 - x‖ * ‖p.2‖ + ‖x‖ * ‖p.2 - y‖) :=
    (hleft.mul continuous_snd.norm).add (hConst.mul hright)
  have hBound : Tendsto (fun p : H × H => ‖p.1 - x‖ * ‖p.2‖ + ‖x‖ * ‖p.2 - y‖)
      (𝓝 (x, y)) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using hContinuous.tendsto (x, y)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hBound
  rw [dist_eq_norm]
  exact norm_traceRankOne_sub_sub_le he p.1 x p.2 y

/-- The estimate on unit-vector densities used in the AF coalescence proof. -/
theorem norm_collapseRankOneDensity_sub_le {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖collapseRankOneDensity x - collapseRankOneDensity y‖ ≤ 2 * ‖x - y‖ := by
  have hEq (z : H) (hz : ‖z‖ = 1) : collapseRankOneDensity z = traceRankOne x z z := by
    apply (traceData H).injective
    rw [collapseRankOneDensity_operator hz, traceRankOne_operator hx]
  rw [hEq x hx, hEq y hy]
  have h := norm_traceRankOne_sub_sub_le hx x y x y
  rw [hx, hy, one_mul, mul_one, ← two_mul] at h
  exact h

end Papers.DixmierSpectra260926319v2.Certificate
