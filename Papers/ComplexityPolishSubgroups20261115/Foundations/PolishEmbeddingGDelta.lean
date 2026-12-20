module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.GDelta.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

/-- A dense copy of a completely metrizable space in a first-countable Hausdorff space is
G-delta. The open sets record upper bounds on diameters in the complete metric on the copy. -/
theorem isGδ_range_of_dense_isInducing {X Y : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [TopologicalSpace Y] [FirstCountableTopology Y] [T2Space Y]
    {f : X → Y} (hf : IsInducing f) (hd : DenseRange f) : IsGδ (range f) := by
  classical
  let := upgradeIsCompletelyMetrizable X
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hPos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let I (n : ℕ) := {V : Set Y // IsOpen V ∧
    ∀ a b, f a ∈ V → f b ∈ V → dist a b < r n}
  let U (n : ℕ) : Set Y := ⋃ V : I n, (V : Set Y)
  have hOpen (n : ℕ) : IsOpen (U n) := isOpen_iUnion (fun V ↦ V.property.1)
  have hRange : range f = ⋂ n, U n := by
    ext y
    rw [mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ n
      have hBall : IsOpen (Metric.ball x (r n / 2)) := Metric.isOpen_ball
      obtain ⟨V, hV, heq⟩ := hf.isOpen_iff.mp hBall
      have hSmall : ∀ a b, f a ∈ V → f b ∈ V → dist a b < r n := by
        intro a b ha hb
        change a ∈ f ⁻¹' V at ha
        change b ∈ f ⁻¹' V at hb
        rw [heq] at ha hb
        have h := add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)
        rw [← dist_comm x b, add_halves] at h
        exact (dist_triangle a x b).trans_lt h
      have hx : f x ∈ V := by
        change x ∈ f ⁻¹' V
        rw [heq]
        exact Metric.mem_ball_self (half_pos (hPos n))
      exact mem_iUnion.mpr ⟨⟨V, hV, hSmall⟩, hx⟩
    · intro hy
      obtain ⟨w, hw, hwlim⟩ := mem_closure_iff_seq_limit.mp (hd y)
      choose z hz using hw
      have hLim : Tendsto (fun n ↦ f (z n)) atTop (𝓝 y) := by
        convert hwlim using 1
        exact funext hz
      have hzCauchy : CauchySeq z := by
        refine Metric.cauchySeq_iff.mpr ?_
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨V, hyV⟩ := mem_iUnion.mp (hy n)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually (V.property.1.mem_nhds hyV))
        exact ⟨N, fun a ha b hb ↦ (V.property.2 _ _ (hN a ha) (hN b hb)).trans hn⟩
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hzCauchy
      exact ⟨x, tendsto_nhds_unique ((hf.continuous.tendsto x).comp hx) hLim⟩
  rw [hRange]
  exact IsGδ.iInter_of_isOpen hOpen

end Papers.ComplexityPolishSubgroups20261115
