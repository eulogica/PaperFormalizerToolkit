module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Bounded zero neighborhoods and normability

The gauge of an open absolutely convex bounded neighborhood supplies a complete norm on the
original real Fréchet space. Equality of the group uniformities transfers completeness.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Bornology Filter Set Topology
open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [M : Module ℝ E] [u : UniformSpace E]
  [f : FrechetSpace E]

/-- The manuscript's positive-dilation criterion for bounded subsets of a real Fréchet space. -/
theorem isVonNBounded_iff_pos_dilation (A : Set E) :
    IsVonNBounded ℝ A ↔
      ∀ V ∈ 𝓝 (0 : E), ∃ t : ℝ, 0 < t ∧ A ⊆ t • V := by
  constructor
  · intro h V hV
    obtain ⟨t, ht, hsub⟩ := (h hV).exists_pos
    exact ⟨t, ht, hsub t (by simp [Real.norm_eq_abs, abs_of_pos ht])⟩
  · intro h V hV
    obtain ⟨W, hW, hWV⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp hV
    obtain ⟨t, ht, htW⟩ := h W (hW.2.1.mem_nhds hW.1)
    apply Absorbs.mono_left _ hWV
    apply Absorbs.of_norm
    refine ⟨t, fun c hc ↦ htW.trans (hW.2.2.1.smul_mono ?_)⟩
    simpa [Real.norm_eq_abs, abs_of_pos ht] using hc

/-- The normed additive group induced by a separating seminorm uses the original addition. -/
abbrev separatingSeminormNormedAddCommGroup (p : Seminorm ℝ E)
    (hsep : ∀ x, p x = 0 → x = 0) : NormedAddCommGroup E :=
  ({ p.toAddGroupSeminorm with
      eq_zero_of_map_eq_zero' := hsep } : AddGroupNorm E).toNormedAddCommGroup

/-- The norm induced by a separating seminorm is compatible with the original real module. -/
abbrev separatingSeminormNormedSpace (p : Seminorm ℝ E) (hsep : ∀ x, p x = 0 → x = 0) :
    letI : NormedAddCommGroup E := separatingSeminormNormedAddCommGroup p hsep
    NormedSpace ℝ E := by
  letI : NormedAddCommGroup E := separatingSeminormNormedAddCommGroup p hsep
  exact { M with norm_smul_le := fun t x ↦ (map_smul_eq_mul p t x).le }

omit u f in
private theorem separatingSeminorm_metric_ball_eq (p : Seminorm ℝ E)
    (hsep : ∀ x, p x = 0 → x = 0) (r : ℝ) :
    let N := (separatingSeminormNormedAddCommGroup p hsep).toMetricSpace.toPseudoMetricSpace
    @Metric.ball E N (0 : E) r = p.ball 0 r := by
  ext x
  rw [Seminorm.mem_ball_zero]
  change p (-x + 0) < r ↔ p x < r
  simp only [add_zero, map_neg_eq_map]

private theorem gauge_ball_eq_smul (W : AbsConvexOpenSets ℝ E) {r : ℝ} (hr : 0 < r) :
    (gaugeSeminormFamily ℝ E W).ball 0 r = r • (W : Set E) := by
  rw [← gaugeSeminormFamily_ball W]
  simpa [Real.norm_eq_abs, abs_of_pos hr] using
    (Seminorm.smul_ball_zero (p := gaugeSeminormFamily ℝ E W) (r := 1) hr.ne').symm

private theorem gauge_mem_nhds_iff (W : AbsConvexOpenSets ℝ E)
    (hW : IsVonNBounded ℝ (W : Set E)) (V : Set E) :
    V ∈ 𝓝 (0 : E) ↔ ∃ r > 0, (gaugeSeminormFamily ℝ E W).ball 0 r ⊆ V := by
  constructor
  · intro hV
    obtain ⟨t, ht, hsub⟩ := (isVonNBounded_iff_pos_dilation (W : Set E)).mp hW V hV
    refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
    rw [gauge_ball_eq_smul W (inv_pos.mpr ht)]
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      (smul_set_mono (a := t⁻¹) hsub)
  · rintro ⟨r, hr, hsub⟩
    rw [gauge_ball_eq_smul W hr] at hsub
    exact Filter.mem_of_superset
      ((W.coe_isOpen.smul₀ hr.ne').mem_nhds (zero_mem_smul_set W.coe_zero_mem)) hsub

/-- A real Fréchet space admits a complete norm with its original uniformity exactly when it
has a bounded neighborhood of zero. The witness keeps both addition and real scalar multiplication
on the original carrier. -/
theorem exists_compatibleBanachNorm_iff_bounded_zero_neighborhood :
    (∃ U : Set E, U ∈ 𝓝 (0 : E) ∧ IsVonNBounded ℝ U) ↔
      ∃ (p : Seminorm ℝ E) (hsep : ∀ x, p x = 0 → x = 0),
        let S := (separatingSeminormNormedAddCommGroup p hsep).toMetricSpace.toUniformSpace
        S = u ∧ @CompleteSpace E S := by
  constructor
  · rintro ⟨U, hU, hUbd⟩
    obtain ⟨W, hW, hWU⟩ := (nhds_hasBasis_absConvex_open ℝ E).mem_iff.mp hU
    let W' : AbsConvexOpenSets ℝ E := ⟨W, hW⟩
    let p := gaugeSeminormFamily ℝ E W'
    have hWbd : IsVonNBounded ℝ (W' : Set E) := hUbd.subset hWU
    have hBasis := gauge_mem_nhds_iff W' hWbd
    have hsep (x : E) (hx : p x = 0) : x = 0 := by
      by_contra hne
      obtain ⟨r, hr, hsub⟩ := (hBasis {x}ᶜ).mp (compl_singleton_mem_nhds (Ne.symm hne))
      have hmem : x ∈ p.ball 0 r := by
        rw [Seminorm.mem_ball_zero, hx]
        exact hr
      exact (hsub hmem) (mem_singleton x)
    let N := separatingSeminormNormedAddCommGroup p hsep
    have hnhds : @nhds E N.toMetricSpace.toUniformSpace.toTopologicalSpace 0 =
        @nhds E u.toTopologicalSpace 0 := by
      ext V
      rw [@Metric.mem_nhds_iff E N.toMetricSpace.toPseudoMetricSpace]
      simpa only [separatingSeminorm_metric_ball_eq p hsep] using (hBasis V).symm
    have hNUniform : @IsUniformAddGroup E N.toMetricSpace.toUniformSpace _ := by
      let : NormedAddCommGroup E := N
      let : UniformSpace E := N.toMetricSpace.toUniformSpace
      infer_instance
    have hUniform : N.toMetricSpace.toUniformSpace = u :=
      IsUniformAddGroup.ext hNUniform f.toIsUniformAddGroup hnhds
    refine ⟨p, hsep, hUniform, ?_⟩
    change @CompleteSpace E N.toMetricSpace.toUniformSpace
    rw [hUniform]
    exact f.toCompleteSpace
  · rintro ⟨p, hsep, hUniform, _⟩
    let N := separatingSeminormNormedAddCommGroup p hsep
    change N.toMetricSpace.toUniformSpace = u at hUniform
    have hBasis (V : Set E) : V ∈ 𝓝 (0 : E) ↔ ∃ r > 0, p.ball 0 r ⊆ V := by
      rw [← hUniform]
      simpa only [separatingSeminorm_metric_ball_eq p hsep] using
        (@Metric.mem_nhds_iff E N.toMetricSpace.toPseudoMetricSpace (0 : E) V)
    refine ⟨p.ball 0 1, (hBasis _).mpr ⟨1, one_pos, Subset.rfl⟩,
      (isVonNBounded_iff_pos_dilation _).mpr ?_⟩
    intro V hV
    obtain ⟨r, hr, hrV⟩ := (hBasis V).mp hV
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    calc
      p.ball 0 1 = r⁻¹ • p.ball 0 r := by
        rw [Seminorm.smul_ball_zero (inv_ne_zero hr.ne'), Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
      _ ⊆ r⁻¹ • V := smul_set_mono hrV

end Papers.ComplexityPolishSubgroups20261115.BanachTree
