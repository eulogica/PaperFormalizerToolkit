module

public import Mathlib.Analysis.Seminorm
public import Mathlib.Topology.Sequences

/-!
# Small-vector lifting for the Section 13 block argument

This module formalizes the analytic argument in the proof of `lim:lem:small`.
The application to the Solecki stages supplies a dense proper block inclusion and the
finitely many continuous seminorms pulled back from the global stages.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimSmallVectorLifting

open Filter Set
open scoped Topology

variable {B S : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [AddCommGroup S] [Module ℝ S] [TopologicalSpace S]
  [IsTopologicalAddGroup S]
  [FirstCountableTopology S] [T2Space S]

/-- A seminorm-control estimate makes the range of a Banach-to-first-countable map closed.

The proof takes a convergent sequence in the range, lifts it to the Banach domain, and uses the
estimate plus continuity of the seminorm to show that the lifts are Cauchy. -/
theorem isClosed_range_of_seminorm_control
    (T : B →L[ℝ] S) (p : Seminorm ℝ S) (hp : Continuous p)
    (C : ℝ) (hC : 0 < C)
    (hcontrol : ∀ x : B, ‖x‖ ≤ C * p (T x)) :
    IsClosed (Set.range T) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u y hu huy
  choose x hx using hu
  have hconst : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y) := tendsto_const_nhds
  have hdiff : Tendsto (fun n : ℕ ↦ u n - y) atTop (𝓝 (0 : S)) := by
    simpa using huy.sub hconst
  have hsmall : Tendsto (fun n : ℕ ↦ p (u n - y)) atTop (𝓝 0) := by
    have hcomp := hp.continuousAt.tendsto.comp hdiff
    simpa only [Function.comp_def, map_zero p] using hcomp
  have hxCauchy : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro δ hδ
    let η : ℝ := δ / (4 * C)
    have hη : 0 < η := by
      dsimp [η]
      exact div_pos hδ (mul_pos (by norm_num) hC)
    have hsmallEv : ∀ᶠ n : ℕ in atTop, p (u n - y) < η := by
      exact hsmall.eventually (Iio_mem_nhds hη)
    obtain ⟨N, hN⟩ := (eventually_atTop.1 hsmallEv)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hpm : p (u m - y) < η := hN m hm
    have hpn : p (u n - y) < η := hN n hn
    have htri : p (u m - u n) ≤ p (u m - y) + p (u n - y) := by
      calc
        p (u m - u n) = p ((u m - y) - (u n - y)) := by
          congr 1
          abel
        _ ≤ p (u m - y) + p (u n - y) := map_sub_le_add p _ _
    have hmap : T (x m - x n) = u m - u n := by
      rw [map_sub, hx m, hx n]
    calc
      dist (x m) (x n) = ‖x m - x n‖ := by rw [dist_eq_norm]
      _ ≤ C * p (T (x m - x n)) := hcontrol _
      _ = C * p (u m - u n) := by rw [hmap]
      _ ≤ C * (p (u m - y) + p (u n - y)) :=
        mul_le_mul_of_nonneg_left htri hC.le
      _ < C * (η + η) :=
        mul_lt_mul_of_pos_left (add_lt_add hpm hpn) hC
      _ = δ / 2 := by
        dsimp [η]
        field_simp [ne_of_gt hC]
        ring
      _ < δ := by linarith
  obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hxCauchy
  have hTxLim : Tendsto (fun n : ℕ ↦ T (x n)) atTop (𝓝 (T xLim)) :=
    T.continuous.continuousAt.tendsto.comp hxLim
  have hu' : Tendsto (fun n : ℕ ↦ T (x n)) atTop (𝓝 y) := by
    have heq : (fun n : ℕ ↦ T (x n)) = u := funext hx
    simpa only [heq] using huy
  have hxy : T xLim = y := tendsto_nhds_unique hTxLim hu'
  exact ⟨xLim, hxy⟩

/-- For a dense proper image of a Banach space in a first-countable Hausdorff topological
vector space, each continuous seminorm is arbitrarily small on the image of unit vectors. -/
theorem exists_unit_small_for_seminorm
    (T : B →L[ℝ] S) (hDense : DenseRange T) (hNotSurj : ¬ Function.Surjective T)
    (p : Seminorm ℝ S) (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : B, ‖x‖ = 1 ∧ p (T x) < ε := by
  classical
  by_contra hNo
  have hUnit : ∀ x : B, ‖x‖ = 1 → ε ≤ p (T x) := by
    intro x hx
    by_contra h
    exact hNo ⟨x, hx, lt_of_not_ge h⟩
  have hcontrol : ∀ x : B, ‖x‖ ≤ ε⁻¹ * p (T x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm0 : ‖x‖ ≠ 0 := ne_of_gt hnorm
      have hy_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
          inv_mul_cancel₀ hnorm0]
      have hunit := hUnit (‖x‖⁻¹ • x) hy_norm
      have hvalue : p (T (‖x‖⁻¹ • x)) = ‖x‖⁻¹ * p (T x) := by
        calc
          p (T (‖x‖⁻¹ • x)) = p (‖x‖⁻¹ • T x) := by rw [map_smul]
          _ = ‖‖x‖⁻¹‖ * p (T x) := map_smul_eq_mul p _ _
          _ = ‖x‖⁻¹ * p (T x) := by
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
      have hunit' : ε ≤ ‖x‖⁻¹ * p (T x) := by simpa only [hvalue] using hunit
      have hscaled : ‖x‖ * ε ≤ p (T x) := by
        calc
          ‖x‖ * ε ≤ ‖x‖ * (‖x‖⁻¹ * p (T x)) :=
            mul_le_mul_of_nonneg_left hunit' (norm_nonneg _)
          _ = p (T x) := by
            rw [← mul_assoc, mul_inv_cancel₀ hnorm0, one_mul]
      simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hε).2 hscaled
  have hClosed := isClosed_range_of_seminorm_control T p hp ε⁻¹ (inv_pos.mpr hε) hcontrol
  have hRange : Set.range T = Set.univ := by
    calc
      Set.range T = closure (Set.range T) := hClosed.closure_eq.symm
      _ = Set.univ := dense_iff_closure_eq.mp hDense
  apply hNotSurj
  intro y
  have hy : y ∈ Set.range T := by rw [hRange]; trivial
  rcases hy with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- The finite-family form used in the block argument. Each `p i` represents one of the finitely
many continuous global-stage norms pulled back to the block Fréchet stage. -/
theorem exists_unit_small_for_finite_seminorms
    (T : B →L[ℝ] S) (hDense : DenseRange T) (hNotSurj : ¬ Function.Surjective T)
    {ι : Type*} [Fintype ι]
    (p : ι → Seminorm ℝ S) (hp : ∀ i, Continuous (p i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : B, ‖x‖ = 1 ∧ ∀ i, p i (T x) < ε := by
  let pSup : Seminorm ℝ S := Finset.univ.sup p
  have hpSup : Continuous pSup :=
    Seminorm.continuous_finsetSup (p := p) (s := Finset.univ) (fun i _ ↦ hp i)
  obtain ⟨x, hx, hxsmall⟩ :=
    exists_unit_small_for_seminorm T hDense hNotSurj pSup hpSup hε
  refine ⟨x, hx, ?_⟩
  intro i
  have hle : p i ≤ pSup := Finset.le_sup (Finset.mem_univ i)
  exact lt_of_le_of_lt (Seminorm.le_def.mp hle (T x)) hxsmall

end Papers.ComplexityPolishSubgroups20261115.LimSmallVectorLifting
