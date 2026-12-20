module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugeDisk
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Filter Topology Bornology
open scoped Pointwise

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H]
  [T1Space H] [ContinuousSMul ℝ H]
  (C : Set H) (hConv : Convex ℝ C) (hBal : Balanced ℝ C) (hZero : (0 : H) ∈ C)

omit [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
private theorem exists_dilate_subset_nhds_zero (hBound : IsVonNBounded ℝ C)
    {U : Set H} (hU : U ∈ 𝓝 (0 : H)) :
    ∃ r : ℝ, 0 < r ∧ r • C ⊆ U := by
  obtain ⟨s, hs, hAbs⟩ := (hBound hU).exists_pos
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hx' : x ∈ s • U := hAbs s (by rw [Real.norm_of_nonneg hs.le]) hx
  obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hx'
  simpa only [inv_smul_smul₀ hs.ne'] using hz

omit [IsUniformAddGroup H] in
theorem finiteGauge_eq_zero (hClosed : IsClosed C) (hBound : IsVonNBounded ℝ C)
    (x : finiteGaugeSubmodule C hConv hBal hZero)
    (hx : finiteGaugeSeminorm C hConv hBal hZero x = 0) : x = 0 := by
  apply Subtype.ext
  by_contra hne
  let U := ({x.val} : Set H)ᶜ
  have hU : U ∈ 𝓝 (0 : H) := isOpen_compl_singleton.mem_nhds (fun h ↦ hne h.symm)
  obtain ⟨r, hr, hSub⟩ := exists_dilate_subset_nhds_zero C hBound hU
  have h : x.val ∈ U :=
    hSub ((finiteGauge_le_iff_mem_dilate C hConv hBal hZero hClosed hr x).mp (hx.trans_le hr.le))
  exact h rfl

/-- The norm on the literal submodule of finite dilates, given by the Minkowski
functional of the lifted disk. -/
@[instance_reducible]
noncomputable def finiteGaugeNormedAddCommGroup (hClosed : IsClosed C) (hBound : IsVonNBounded ℝ C) :
    NormedAddCommGroup
    (finiteGaugeSubmodule C hConv hBal hZero) :=
  let p : AddGroupNorm (finiteGaugeSubmodule C hConv hBal hZero) :=
    { (finiteGaugeSeminorm C hConv hBal hZero).toAddGroupSeminorm with
      eq_zero_of_map_eq_zero' := finiteGauge_eq_zero C hConv hBal hZero hClosed hBound }
  p.toNormedAddCommGroup

variable (hClosed : IsClosed C) (hBound : IsVonNBounded ℝ C)

@[instance_reducible]
noncomputable def finiteGaugeNormedSpace :
    letI := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
    NormedSpace ℝ (finiteGaugeSubmodule C hConv hBal hZero) := by
  letI := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
  exact ⟨fun a x ↦ (map_smul_eq_mul (finiteGaugeSeminorm C hConv hBal hZero) a x).le⟩

theorem finiteGauge_norm_eq_gauge (x : finiteGaugeSubmodule C hConv hBal hZero) :
    letI := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
    ‖x‖ = gauge C x.val := by
  let := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
  change gauge (finiteGaugeDisk C hConv hBal hZero) x = gauge C x.val
  rw [gauge_def', gauge_def']
  rfl

theorem finiteGauge_uniformContinuous_subtype (hClosed : IsClosed C) (hBound : IsVonNBounded ℝ C) :
    @UniformContinuous (finiteGaugeSubmodule C hConv hBal hZero) H
      (finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound).toMetricSpace.toUniformSpace
      inferInstance (fun x ↦ x.val) := by
  let V := finiteGaugeSubmodule C hConv hBal hZero
  let G := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
  let : NormedAddCommGroup V := G
  let : UniformSpace V := G.toMetricSpace.toUniformSpace
  let : TopologicalSpace V := G.toMetricSpace.toUniformSpace.toTopologicalSpace
  apply uniformContinuous_of_tendsto_zero (f := (finiteGaugeSubmodule C hConv hBal hZero).subtype)
  intro U hU
  change ((finiteGaugeSubmodule C hConv hBal hZero).subtype ⁻¹' U) ∈ 𝓝 (0 : V)
  obtain ⟨r, hr, hSub⟩ := exists_dilate_subset_nhds_zero C hBound hU
  refine mem_of_superset (Metric.ball_mem_nhds (0 : finiteGaugeSubmodule C hConv hBal hZero) hr) ?_
  intro x hx
  apply hSub
  apply (finiteGauge_le_iff_mem_dilate C hConv hBal hZero hClosed hr x).mp
  have hx' : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  exact hx'.le

theorem finiteGauge_completeSpace [CompleteSpace H] (hClosed : IsClosed C) (hBound : IsVonNBounded ℝ C) :
    @CompleteSpace (finiteGaugeSubmodule C hConv hBal hZero)
      (finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound).toMetricSpace.toUniformSpace := by
  let V := finiteGaugeSubmodule C hConv hBal hZero
  let G := finiteGaugeNormedAddCommGroup C hConv hBal hZero hClosed hBound
  let : NormedAddCommGroup V := G
  let : UniformSpace V := G.toMetricSpace.toUniformSpace
  let : TopologicalSpace V := G.toMetricSpace.toUniformSpace.toTopologicalSpace
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hAmbient : CauchySeq (fun n ↦ (u n).val) :=
    (finiteGauge_uniformContinuous_subtype C hConv hBal hZero hClosed hBound).comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hAmbient
  have hTail (r : ℝ) (hr : 0 < r) :
      ∃ N : ℕ, ∀ n ≥ N, v - (u n).val ∈ r • C := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu r hr
    refine ⟨N, fun n hn ↦ ?_⟩
    have hClosedD : IsClosed (r • C) :=
      (Homeomorph.smulOfNeZero r hr.ne').isClosedMap C hClosed
    apply hClosedD.mem_of_tendsto (hv.sub tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with m hm
    apply (finiteGauge_le_iff_mem_dilate C hConv hBal hZero hClosed hr (u m - u n)).mp
    have hDist := (hN m hm n hn).le
    rwa [dist_eq_norm] at hDist
  obtain ⟨n, hn⟩ := hTail 1 one_pos
  have hSub : v - (u n).val ∈ V := ⟨1, one_pos, hn n le_rfl⟩
  have hMem : v ∈ V := by
    simpa only [sub_add_cancel] using V.add_mem hSub (u n).property
  let v' : V := ⟨v, hMem⟩
  refine ⟨v', Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := hTail (ε / 2) hε'
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (by linarith : ε / 2 < ε)
  exact (finiteGauge_le_iff_mem_dilate C hConv hBal hZero hClosed hε' (v' - u m)).mpr (hN m hm)

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
