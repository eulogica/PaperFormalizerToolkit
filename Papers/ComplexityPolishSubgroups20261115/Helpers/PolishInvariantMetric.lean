module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Filter Set Topology
open scoped Uniformity

section BoundedTranslation

variable {G : Type*} [Group G] [MetricSpace G]

private noncomputable def translationDist (x y : G) : ℝ :=
  ⨆ g : G, min (dist (g * x) (g * y)) 1

private theorem cappedDist_le_translationDist (x y g : G) :
    min (dist (g * x) (g * y)) 1 ≤ translationDist x y := by
  apply le_ciSup (f := fun g : G ↦ min (dist (g * x) (g * y)) 1) _ g
  exact ⟨1, by rintro _ ⟨a, rfl⟩; exact min_le_right _ _⟩

private theorem translationDist_self (x : G) : translationDist x x = 0 := by
  simp [translationDist]

private theorem translationDist_comm (x y : G) : translationDist x y = translationDist y x := by
  unfold translationDist
  exact congrArg iSup (funext fun g ↦ congrArg (fun r : ℝ ↦ min r 1) (dist_comm (g * x) (g * y)))

omit [Group G] in
private theorem capDist_triangle (x y z : G) :
    min (dist x z) 1 ≤ min (dist x y) 1 + min (dist y z) 1 := by
  by_cases hxy : dist x y ≤ 1
  · by_cases hyz : dist y z ≤ 1
    · rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (dist_triangle _ _ _)
    · rw [min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (le_min dist_nonneg zero_le_one))
  · rw [min_eq_right (le_of_not_ge hxy)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min dist_nonneg zero_le_one))

private theorem translationDist_triangle (x y z : G) :
    translationDist x z ≤ translationDist x y + translationDist y z := by
  apply ciSup_le
  intro g
  exact (capDist_triangle (g * x) (g * y) (g * z)).trans
    (add_le_add (cappedDist_le_translationDist x y g) (cappedDist_le_translationDist y z g))

private theorem eq_of_translationDist_eq_zero (x y : G)
    (h : translationDist x y = 0) : x = y := by
  have h' : min (dist x y) 1 ≤ 0 := by
    simpa only [one_mul, h] using cappedDist_le_translationDist x y 1
  have hDist : dist x y ≤ 0 := (min_le_iff.mp h').resolve_right (not_le_of_gt zero_lt_one)
  exact eq_of_dist_eq_zero (hDist.antisymm dist_nonneg)

private theorem translationDist_mul_left (a x y : G) :
    translationDist (a * x) (a * y) = translationDist x y := by
  apply le_antisymm
  · apply ciSup_le
    intro g
    simpa only [mul_assoc] using cappedDist_le_translationDist x y (g * a)
  · apply ciSup_le
    intro g
    simpa [mul_assoc] using cappedDist_le_translationDist (a * x) (a * y) (g * a⁻¹)

private theorem dist_lt_of_translationDist_lt {x y : G} {r : ℝ}
    (h : translationDist x y < min r 1) : dist x y < r := by
  have h' : min (dist x y) 1 < min r 1 :=
    (by simpa only [one_mul] using cappedDist_le_translationDist x y 1 :
      min (dist x y) 1 ≤ translationDist x y).trans_lt h
  by_contra! hr
  exact (not_lt_of_ge (min_le_min_right 1 hr)) h'

end BoundedTranslation

section Uniformity

variable {G : Type*} [CommGroup G] [δ : MetricSpace G] [hu : IsUniformGroup G]

private theorem translationDist_small {r : ℝ} (hr : 0 < r) :
    ∃ t > 0, ∀ x y : G, dist x y < t → translationDist x y < r := by
  have hEnt : {p : G × G | dist p.1 p.2 < r / 2} ∈ 𝓤 G :=
    Metric.dist_mem_uniformity (half_pos hr)
  rw [uniformity_eq_comap_nhds_one] at hEnt
  obtain ⟨V, hV, hSub⟩ := Filter.mem_comap.mp hEnt
  have hEnt' : (fun p : G × G ↦ p.2 / p.1) ⁻¹' V ∈ 𝓤 G := by
    rw [uniformity_eq_comap_nhds_one]
    exact preimage_mem_comap hV
  obtain ⟨t, ht, hSmall⟩ := Metric.uniformity_basis_dist.mem_iff.mp hEnt'
  refine ⟨t, ht, fun x y hxy ↦ (ciSup_le fun g ↦ (min_le_left _ _).trans ?_).trans_lt
    (half_lt_self hr)⟩
  have hp : (g * x, g * y) ∈ (fun p : G × G ↦ p.2 / p.1) ⁻¹' V := by
    change g * y / (g * x) ∈ V
    rw [mul_div_mul_left_eq_div]
    exact hSmall (a := (x, y)) hxy
  exact le_of_lt (hSub hp)

/-- A commutative uniform group with a compatible metric has a compatible
left-invariant metric for exactly the same uniformity. -/
theorem exists_leftInvariantMetric_of_commUniformMetric :
    ∃ m : MetricSpace G, m.toUniformSpace = δ.toUniformSpace ∧
      ∀ a x y : G, @dist G m.toDist (a * x) (a * y) = @dist G m.toDist x y := by
  let m : MetricSpace G :=
    { dist := translationDist
      dist_self := translationDist_self
      dist_comm := translationDist_comm
      dist_triangle := translationDist_triangle
      eq_of_dist_eq_zero := fun {x y} ↦ eq_of_translationDist_eq_zero x y }
  refine ⟨m, UniformSpace.ext ?_, @translationDist_mul_left G _ δ⟩
  refine (@Metric.uniformity_basis_dist G m.toPseudoMetricSpace).ext
    (@Metric.uniformity_basis_dist G δ.toPseudoMetricSpace) ?_ ?_
  · intro r hr
    obtain ⟨t, ht, h⟩ := @translationDist_small G _ δ hu r hr
    exact ⟨t, ht, fun p hp ↦ h p.1 p.2 hp⟩
  · intro r hr
    exact ⟨min r 1, lt_min hr zero_lt_one,
      fun p hp ↦ @dist_lt_of_translationDist_lt G _ δ p.1 p.2 r hp⟩

end Uniformity

/-- The right group uniformity of an abelian first-countable Hausdorff
topological group is induced by a left-invariant metric. -/
theorem exists_leftInvariantMetric_of_commTopologicalGroup (G : Type*)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [T2Space G] :
    ∃ m : MetricSpace G, m.toUniformSpace = IsTopologicalGroup.rightUniformSpace G ∧
      ∀ a x y : G, @dist G m.toDist (a * x) (a * y) = @dist G m.toDist x y := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let _ : IsUniformGroup G := isUniformGroup_of_commGroup
  let _ : (𝓤 G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one]
    infer_instance
  let _ : MetricSpace G := UniformSpace.metricSpace G
  exact exists_leftInvariantMetric_of_commUniformMetric (G := G)

end Papers.ComplexityPolishSubgroups20261115
