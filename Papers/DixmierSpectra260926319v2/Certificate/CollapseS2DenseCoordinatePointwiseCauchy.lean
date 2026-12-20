module
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

/-!
PF-046 continuation: extend convergence on dense coordinates to pointwise Cauchy convergence.

If a sequence of fixed-H representations converges in the dense-coordinate product, contractivity
gives a uniform estimate from any evaluation `π(a)x` to one nearby dense-coordinate evaluation.
The latter sequence converges by continuity of coordinate evaluation. A three-term triangle
estimate therefore makes every unrestricted evaluation sequence Cauchy. Completeness of `H`
then supplies its pointwise limit.

This module does not yet prove the compatibility laws in the algebra variable needed to package
all these limits as one `StarAlgHom`; the pointwise-limit operator packaging is recorded in the
separate `CollapseS2PointwiseLimitOperator` candidate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinatePointwiseCauchy

open Filter
open scoped Topology
open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A₀ : Set D} {V₀ : Set H}

private theorem norm_eval_sub_le (π : RepOn D H) (a a₀ : D) (x x₀ : H) :
    ‖π a x - π a₀ x₀‖ ≤ ‖a - a₀‖ * ‖x‖ + ‖a₀‖ * ‖x - x₀‖ := by
  have hdecomp : π a x - π a₀ x₀ = π (a - a₀) x + π a₀ (x - x₀) := by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
    abel
  calc
    ‖π a x - π a₀ x₀‖ = ‖π (a - a₀) x + π a₀ (x - x₀)‖ := by rw [hdecomp]
    _ ≤ ‖π (a - a₀) x‖ + ‖π a₀ (x - x₀)‖ := norm_add_le _ _
    _ ≤ ‖π (a - a₀)‖ * ‖x‖ + ‖π a₀‖ * ‖x - x₀‖ := by
      exact add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖a - a₀‖ * ‖x‖ + ‖a₀‖ * ‖x - x₀‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _)
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom _)
          (norm_nonneg _))

/-- Dense-coordinate convergence makes every unrestricted strong evaluation Cauchy. -/
theorem cauchySeq_eval_of_countableEval_tendsto
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) :
    CauchySeq (fun n => π n a x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C : ℝ := ‖x‖ + ‖a‖ + 1
  let δ : ℝ := min 1 (ε / (6 * C))
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hC))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδC : δ * C ≤ ε / 6 := by
    dsimp [δ]
    calc
      min 1 (ε / (6 * C)) * C ≤ (ε / (6 * C)) * C :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hC)
      _ = ε / 6 := by field_simp [ne_of_gt hC]
  obtain ⟨a₀, ha₀, ha⟩ := hA₀.exists_dist_lt a hδ
  obtain ⟨x₀, hx₀, hx⟩ := hV₀.exists_dist_lt x hδ
  have haNorm : ‖(a₀ : D)‖ ≤ ‖a‖ + 1 := by
    calc
      ‖(a₀ : D)‖ = ‖((a₀ : D) - a) + a‖ := by congr 1 <;> abel
      _ ≤ ‖(a₀ : D) - a‖ + ‖a‖ := norm_add_le _ _
      _ = ‖a - (a₀ : D)‖ + ‖a‖ := by rw [norm_sub_rev]
      _ = dist a a₀ + ‖a‖ := by rw [dist_eq_norm]
      _ ≤ δ + ‖a‖ := add_le_add_left ha.le ‖a‖
      _ ≤ 1 + ‖a‖ := add_le_add_left hδone ‖a‖
      _ = ‖a‖ + 1 := by ring
  have hclose (n : ℕ) : dist (π n a x) (π n a₀ x₀) ≤ ε / 6 := by
    rw [dist_eq_norm]
    calc
      ‖π n a x - π n a₀ x₀‖ ≤
          ‖a - (a₀ : D)‖ * ‖x‖ + ‖(a₀ : D)‖ * ‖x - (x₀ : H)‖ :=
        norm_eval_sub_le (π n) a a₀ x x₀
      _ ≤ δ * ‖x‖ + (‖a‖ + 1) * δ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (by simpa [dist_eq_norm] using ha.le) (norm_nonneg _))
          (mul_le_mul haNorm (by simpa [dist_eq_norm] using hx.le)
            (norm_nonneg _) (by positivity))
      _ = δ * C := by dsimp [C]; ring
      _ ≤ ε / 6 := hδC
  let a' : A₀ := ⟨a₀, ha₀⟩
  let x' : V₀ := ⟨x₀, hx₀⟩
  have hCoordEval : Continuous (fun w : A₀ → V₀ → H => w a' x') :=
    (continuous_apply x').comp (continuous_apply a')
  have hCoordPoint : Tendsto (fun n => π n a₀ x₀) atTop (𝓝 (z a' x')) := by
    simpa [Function.comp_def, countableEval, a', x'] using
      (hCoordEval.tendsto z).comp hCoord
  have hCoordCauchy : CauchySeq (fun n => π n a₀ x₀) := hCoordPoint.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hCoordCauchy (ε / 3) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hMiddle : dist (π m a₀ x₀) (π n a₀ x₀) < ε / 3 := hN m hm n hn
  have hLast : dist (π n a₀ x₀) (π n a x) ≤ ε / 6 := by
    rw [dist_comm]
    exact hclose n
  calc
    dist (π m a x) (π n a x) ≤
        dist (π m a x) (π m a₀ x₀) +
          (dist (π m a₀ x₀) (π n a₀ x₀) + dist (π n a₀ x₀) (π n a x)) := by
      simpa [add_assoc] using
        (dist_triangle4 (π m a x) (π m a₀ x₀) (π n a₀ x₀) (π n a x))
    _ < ε := by linarith [hclose m, hMiddle, hLast]

/-- Completeness of `H` supplies an actual limit for each unrestricted evaluation sequence. -/
theorem exists_tendsto_eval_of_countableEval_tendsto
    (π : ℕ → RepOn D H) (z : A₀ → V₀ → H)
    (hCoord : Tendsto (fun n => countableEval D H A₀ V₀ (π n)) atTop (𝓝 z))
    (hA₀ : Dense A₀) (hV₀ : Dense V₀) (a : D) (x : H) :
    ∃ y : H, Tendsto (fun n => π n a x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_eval_of_countableEval_tendsto π z hCoord hA₀ hV₀ a x)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinatePointwiseCauchy

end
