module
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

/-!
PF-045: compare the full pointwise-SOT topology on fixed-H representations with the topology
induced by evaluations on dense algebra and vector coordinates.

The key analytic step is uniform in the representation: C*-homomorphism contractivity gives
`‖π(a)x - π(a₀)x₀‖ ≤ ‖a-a₀‖‖x‖ + ‖a₀‖‖x-x₀‖`. Thus each unrestricted evaluation is a uniform
limit, in the uniform-approximation sense, of countable-coordinate evaluations. No Polishness or
closed-range conclusion is claimed here.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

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

private theorem continuous_countableEval_from_pointwise
    (D : Type u) (H : Type v) [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Set D) (V₀ : Set H) :
    @Continuous (RepOn D H) (A₀ → V₀ → H)
      (pointwiseSOTTopology D H) inferInstance (countableEval D H A₀ V₀) := by
  let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  have hEval : Continuous (pointwiseSOTEval D H) := continuous_induced_dom
  change Continuous (fun π : RepOn D H => fun a : A₀ => fun x : V₀ =>
    pointwiseSOTEval D H π a x)
  exact continuous_pi fun a => continuous_pi fun x =>
    (continuous_apply x.1).comp ((continuous_apply a.1).comp hEval)

private theorem continuous_coordinate_eval
    (D : Type u) (H : Type v) [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Set D) (V₀ : Set H) (hA₀ : Dense A₀) (hV₀ : Dense V₀)
    (a : D) (x : H) :
    @Continuous (RepOn D H) H
      (countableCoordinateTopology D H A₀ V₀) inferInstance (fun π => π a x) := by
  let _ : TopologicalSpace (RepOn D H) := countableCoordinateTopology D H A₀ V₀
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_uniformity_iff.mp hu
  let C : ℝ := ‖x‖ + ‖a‖ + 1
  let δ : ℝ := min 1 (ε / (2 * C))
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hC))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδC : δ * C ≤ ε / 2 := by
    dsimp [δ]
    calc
      min 1 (ε / (2 * C)) * C ≤ (ε / (2 * C)) * C :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hC)
      _ = ε / 2 := by field_simp [ne_of_gt hC]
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
  have hclose (π : RepOn D H) : dist (π a x) (π a₀ x₀) < ε := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (norm_eval_sub_le π a a₀ x x₀)
    calc
      ‖a - (a₀ : D)‖ * ‖x‖ + ‖(a₀ : D)‖ * ‖x - (x₀ : H)‖
          ≤ δ * ‖x‖ + (‖a‖ + 1) * δ := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (by simpa [dist_eq_norm] using ha.le) (norm_nonneg _))
              (mul_le_mul haNorm (by simpa [dist_eq_norm] using hx.le)
                (norm_nonneg _) (by positivity))
      _ = δ * C := by dsimp [C]; ring
      _ ≤ ε / 2 := hδC
      _ < ε := by linarith
  refine ⟨fun π => countableEval D H A₀ V₀ π ⟨a₀, ha₀⟩ ⟨x₀, hx₀⟩, ?_, ?_⟩
  · have hEval : Continuous (countableEval D H A₀ V₀) := continuous_induced_dom
    exact (continuous_apply ⟨x₀, hx₀⟩).comp
      ((continuous_apply ⟨a₀, ha₀⟩).comp hEval)
  · intro π
    apply hball
    exact hclose π

private theorem continuous_pointwiseSOTEval_from_countable
    (D : Type u) (H : Type v) [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Set D) (V₀ : Set H) (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    @Continuous (RepOn D H) (D → H → H)
      (countableCoordinateTopology D H A₀ V₀) inferInstance (pointwiseSOTEval D H) := by
  let _ : TopologicalSpace (RepOn D H) := countableCoordinateTopology D H A₀ V₀
  change Continuous (fun π : RepOn D H => fun a : D => fun x : H => π a x)
  exact continuous_pi fun a => continuous_pi fun x =>
    continuous_coordinate_eval D H A₀ V₀ hA₀ hV₀ a x

/-- For dense algebra and vector coordinates, the countable-coordinate topology is exactly the
full pointwise strong-operator topology. No countability assumption is needed for this equality. -/
theorem pointwiseSOTTopology_eq_countableCoordinateTopology
    (D : Type u) (H : Type v) [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Set D) (V₀ : Set H) (hA₀ : Dense A₀) (hV₀ : Dense V₀) :
    pointwiseSOTTopology D H = countableCoordinateTopology D H A₀ V₀ := by
  apply le_antisymm
  · rw [pointwiseSOTTopology, countableCoordinateTopology]
    exact (continuous_iff_le_induced.mp
      (continuous_countableEval_from_pointwise D H A₀ V₀))
  · rw [countableCoordinateTopology, pointwiseSOTTopology]
    exact (continuous_iff_le_induced.mp
      (continuous_pointwiseSOTEval_from_countable D H A₀ V₀ hA₀ hV₀))

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

end
