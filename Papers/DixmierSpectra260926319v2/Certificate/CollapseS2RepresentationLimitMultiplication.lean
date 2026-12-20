module
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

/-!
PF-046 continuation: multiplication is preserved by strong limits of representations.

The analytic core is a composition-limit lemma: if `Aₙ` and `Bₙ` converge pointwise strongly,
and the `Aₙ` have a common linear norm bound, then `Aₙ(Bₙ x)` converges to `A(B x)`. Applying
this to `πₙ(a)` and `πₙ(b)`, with the representation contractivity bound, shows that any
all-coordinate pointwise strong limit of representations preserves multiplication.

The module assumes the all-coordinate limits are already supplied. PF-046's dense-coordinate
Cauchy bridge constructs those limits point by point; the remaining algebraic limit laws are
additivity, scalar compatibility, preservation of one, and the adjoint identity for `star`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitMultiplication

open Filter
open scoped Topology
open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v

variable {K : Type u}
  [NormedAddCommGroup K] [NormedSpace ℂ K] [T2Space K]

/-- Pointwise strong convergence is compatible with composition when the left operators have a
uniform linear bound. -/
theorem tendsto_apply_apply_of_pointwise_tendsto
    (A B : ℕ → K →L[ℂ] K) (A_limit B_limit : K →L[ℂ] K) (C : ℝ)
    (hA : ∀ y, Tendsto (fun n => A n y) atTop (𝓝 (A_limit y)))
    (hB : ∀ y, Tendsto (fun n => B n y) atTop (𝓝 (B_limit y)))
    (hBound : ∀ n y, ‖A n y‖ ≤ C * ‖y‖) (hC : 0 ≤ C) (x : K) :
    Tendsto (fun n => A n (B n x)) atTop (𝓝 (A_limit (B_limit x))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η : ℝ := ε / (2 * (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hBEventually : ∀ᶠ n in atTop, dist (B n x) (B_limit x) < η :=
    (Metric.tendsto_nhds.1 (hB x)) η hη
  have hAEventually : ∀ᶠ n in atTop,
      dist (A n (B_limit x)) (A_limit (B_limit x)) < ε / 2 :=
    (Metric.tendsto_nhds.1 (hA (B_limit x))) (ε / 2) (by linarith)
  filter_upwards [hBEventually, hAEventually] with n hBnear hAnear
  have hFirst : dist (A n (B n x)) (A n (B_limit x)) ≤
      C * dist (B n x) (B_limit x) := by
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖A n (B n x) - A n (B_limit x)‖ = ‖A n (B n x - B_limit x)‖ := by rw [map_sub]
      _ ≤ C * ‖B n x - B_limit x‖ := hBound n _
  have hFirstBound : C * dist (B n x) (B_limit x) ≤ ε / 2 := by
    calc
      C * dist (B n x) (B_limit x) ≤ C * η :=
        mul_le_mul_of_nonneg_left hBnear.le hC
      _ ≤ (C + 1) * η := by nlinarith [mul_nonneg hη.le hC]
      _ = ε / 2 := by dsimp [η]; field_simp [ne_of_gt hC1]
  have hFirstSmall : dist (A n (B n x)) (A n (B_limit x)) ≤ ε / 2 :=
    hFirst.trans hFirstBound
  calc
    dist (A n (B n x)) (A_limit (B_limit x)) ≤
        dist (A n (B n x)) (A n (B_limit x)) +
          dist (A n (B_limit x)) (A_limit (B_limit x)) := dist_triangle _ _ _
    _ ≤ ε / 2 + dist (A n (B_limit x)) (A_limit (B_limit x)) :=
      add_le_add hFirstSmall le_rfl
    _ < ε := by linarith

variable {D : Type v} [CStarAlgebra D]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any all-coordinate pointwise strong limit of fixed-H representations preserves products.
This is the multiplication component needed to show that the strong limit is again a
representation. -/
theorem pointwise_limit_map_mul
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (a b : D) (x : H) :
    T (a * b) x = T a (T b x) := by
  have hA : ∀ y, Tendsto (fun n => π n a y) atTop (𝓝 (T a y)) := hT a
  have hB : ∀ y, Tendsto (fun n => π n b y) atTop (𝓝 (T b y)) := hT b
  have hBound : ∀ n y, ‖π n a y‖ ≤ ‖a‖ * ‖y‖ := by
    intro n y
    calc
      ‖π n a y‖ ≤ ‖π n a‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖a‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le (π n).toNonUnitalStarAlgHom a)
          (norm_nonneg _)
  have hComp := tendsto_apply_apply_of_pointwise_tendsto
    (fun n => π n a) (fun n => π n b) (T a) (T b) ‖a‖ hA hB hBound (norm_nonneg _) x
  have hMulSeq : (fun n => π n (a * b) x) = fun n => π n a (π n b x) := by
    funext n
    rw [map_mul]
    exact mul_apply_eq_comp _ _ _
  have hLeft := hT (a * b) x
  rw [hMulSeq] at hLeft
  exact tendsto_nhds_unique hLeft hComp

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitMultiplication

end
