module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorLemmas
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology CompletionUniqueness CanonicalModels
open scoped NNReal

section AdjointRange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_approximate_lift (f : E →L[ℝ] F) (K : ℝ≥0)
    (hK : ∀ φ : StrongDual ℝ F, ‖φ‖ ≤ K * ‖adjoint f φ‖) :
    ∀ y : F, ∃ x : E, dist (f x) y ≤ (1 / 2 : ℝ) * ‖y‖ ∧
      ‖x‖ ≤ 2 * (K + 1 : ℝ) * ‖y‖ := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp, by simp⟩
  let R : ℝ := 2 * (K + 1 : ℝ) * ‖y‖
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hKpos : 0 < (K + 1 : ℝ) := by positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRhalf : R / 2 = (K + 1 : ℝ) * ‖y‖ := by dsimp [R]; ring
  let A : Set F := closure (f '' Metric.ball 0 R)
  have hConvex : Convex ℝ A := ((convex_ball (0 : E) R).linear_image f.toLinearMap).closure
  have hMem : y ∈ A := by
    by_contra hNot
    obtain ⟨φ, a, hSep, hya⟩ := geometric_hahn_banach_closed_point hConvex isClosed_closure hNot
    have ha : 0 < a := by
      have hZero : (0 : F) ∈ A := subset_closure ⟨0, by simpa using hR, f.map_zero⟩
      simpa using hSep 0 hZero
    have hOp : ‖adjoint f φ‖ ≤ a / (R / 2) := by
      apply (ContinuousLinearMap.opNorm_le_iff (by positivity)).2
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t : ℝ := (R / 2) / ‖x‖
      have ht : 0 < t := by dsimp [t]; positivity
      have htNorm : t * ‖x‖ = R / 2 := div_mul_cancel₀ _ hxpos.ne'
      have htx : t • x ∈ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, htNorm]
        exact half_lt_self hR
      have hntx : -(t • x) ∈ Metric.ball (0 : E) R := by
        simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using htx
      have hUpper := hSep (f (t • x)) (subset_closure ⟨t • x, htx, rfl⟩)
      have hLower := hSep (f (-(t • x))) (subset_closure ⟨-(t • x), hntx, rfl⟩)
      have hAbs : |t * (adjoint f φ) x| ≤ a := by
        apply abs_le.mpr
        constructor
        · have hneg : -(t * (adjoint f φ) x) < a := by
            simpa [adjoint_apply, smul_eq_mul] using hLower
          linarith only [hneg]
        · exact le_of_lt (by simpa [adjoint_apply, smul_eq_mul] using hUpper)
      have hMul : t * |(adjoint f φ) x| ≤ a := by
        simpa only [abs_mul, abs_of_pos ht] using hAbs
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (half_pos hR)]
      calc
        |(adjoint f φ) x| * (R / 2) = (t * |(adjoint f φ) x|) * ‖x‖ := by
          rw [mul_comm t, mul_assoc, htNorm]
        _ ≤ a * ‖x‖ := mul_le_mul_of_nonneg_right hMul (norm_nonneg _)
    have hφy : φ y ≤ a := calc
      φ y ≤ ‖φ y‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (φ y)
      _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
      _ ≤ (K : ℝ) * ‖adjoint f φ‖ * ‖y‖ := mul_le_mul_of_nonneg_right (hK φ) hypos.le
      _ ≤ (K : ℝ) * (a / (R / 2)) * ‖y‖ := by gcongr
      _ = a * ((K : ℝ) / (K + 1)) := by
        rw [hRhalf]
        field_simp [hypos.ne', hKpos.ne']
      _ ≤ a := mul_le_of_le_one_right ha.le ((div_le_one hKpos).mpr (by linarith))
    exact (not_lt_of_ge hφy) hya
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp hMem _ (half_pos hypos)
  refine ⟨x, ?_, ?_⟩
  · rw [dist_comm]
    linarith only [hxy]
  · exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

-- Iterating the half-error lift gives an absolutely summable series in the complete source.
private theorem surjective_of_approximate_lifts [CompleteSpace E] (f : E →L[ℝ] F)
    (C : ℝ) (hC : 0 ≤ C)
    (hLift : ∀ y, ∃ x, dist (f x) y ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective f := by
  choose g hg using hLift
  let h (y : F) := y - f (g y)
  have hle (y : F) : ‖h y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  intro y
  have hnle (n : ℕ) : ‖h^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ']
      apply le_trans (hle _)
      rw [pow_succ', mul_assoc]
      gcongr
  let u (n : ℕ) := g (h^[n] y)
  have hu (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := calc
    ‖u n‖ ≤ C * ‖h^[n] y‖ := (hg _).2
    _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnle n) hC
    _ = (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by ring
  have hs : Summable u :=
    (Summable.of_nonneg_of_le (fun n => norm_nonneg (u n)) hu
      (Summable.mul_right _ summable_geometric_two)).of_norm
  have hSum (n : ℕ) : f (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, f.map_add, ih, Function.iterate_succ_apply']
      change y - h^[n] y + f (g (h^[n] y)) = y - (h^[n] y - f (g (h^[n] y)))
      abel
  have h₁ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (f (∑' n, u n))) := by
    have ht := (f.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
    change Tendsto (fun n => f (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (f (∑' n, u n))) at ht
    simpa only [hSum] using ht
  have h₂ : Tendsto (fun n => h^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul
      tendsto_const_nhds
  have h₃ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 y) := by
    have hy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    simpa only [sub_zero] using hy.sub h₂
  exact ⟨∑' n, u n, tendsto_nhds_unique h₁ h₃⟩

private theorem surjective_of_dense_of_closed_adjoint_range [CompleteSpace E]
    (f : E →L[ℝ] F) (hdense : DenseRange f) (hclosed : IsClosed (range (adjoint f))) :
    Function.Surjective f := by
  obtain ⟨K, hK⟩ := (adjoint f).antilipschitz_of_injective_of_isClosed_range
    (adjoint_injective f hdense) hclosed
  have hNorm (φ : StrongDual ℝ F) : ‖φ‖ ≤ K * ‖adjoint f φ‖ := by
    simpa only [dist_zero_right, map_zero] using hK.le_mul_dist φ 0
  exact surjective_of_approximate_lifts f (2 * (K + 1 : ℝ)) (by positivity)
    (exists_approximate_lift f K hNorm)

end AdjointRange

attribute [local instance] pMDomainAddCommGroup pMDomainModule
  pMDomainNormedAddCommGroup pMDomainNormedSpace instDualAdd instDualNorm
  instDoubleDualAdd instDoubleDualNorm

/-- A total subspace of the dual of a real Banach space has full first weak-star
derived set if that derived set is norm closed. -/
theorem firstWeakStarDerivative_eq_univ_of_normClosed {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : Submodule ℝ (StrongDual ℝ E)) (hM : MTotal M)
    (hclosed : IsClosed (StrongDual.toWeakDual ⁻¹' WeakStarDerivative.first (pMWeakSubspace M))) :
    WeakStarDerivative.first (pMWeakSubspace M) = univ := by
  let : Fact (MTotal M) := ⟨hM⟩
  let j := jM M
  have hinj : Function.Injective j := by
    intro x y h
    change jM M x = jM M y at h
    rw [jM_apply, jM_apply] at h
    have hs := UniformSpace.Completion.coe_injective (α := PMDomain E M) h
    simpa only [PMDomain.toE_ofE] using congrArg (PMDomain.toE (M := M)) hs
  have hdense : DenseRange j := by
    have hRange : range j =
        range ((↑) : PMDomain E M → UniformSpace.Completion (PMDomain E M)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨PMDomain.ofE (M := M) x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨PMDomain.toE (M := M) x, by rw [show j = jM M from rfl, jM_apply, PMDomain.ofE_toE]⟩
    change Dense (range j)
    rw [hRange]
    exact UniformSpace.Completion.isDenseInducing_coe.dense
  have hFirstRange : StrongDual.toWeakDual ⁻¹' WeakStarDerivative.first (pMWeakSubspace M) =
      range (adjoint j) := by
    rw [← range_jMstar_eq_first M]
    ext φ
    change (∃ Ψ, jMstar M Ψ = StrongDual.toWeakDual φ) ↔ ∃ Ψ, adjoint j Ψ = φ
    simp only [jMstar, StrongDual.toWeakDual.injective.eq_iff]
    rfl
  have hs : Function.Surjective j := surjective_of_dense_of_closed_adjoint_range j hdense
    (hFirstRange ▸ hclosed)
  let e : E ≃L[ℝ] UniformSpace.Completion (PMDomain E M) :=
    ContinuousLinearEquiv.ofBijective j (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hs)
  rw [← range_jMstar_eq_first M]
  refine eq_univ_of_forall fun φ => ⟨(WeakDual.toStrongDual φ).comp e.symm.toContinuousLinearMap, ?_⟩
  apply WeakDual.toStrongDual.injective
  simp only [jMstar, StrongDual.toStrongDual_toWeakDual]
  ext x
  change (WeakDual.toStrongDual φ) (e.symm (e x)) = _
  rw [e.symm_apply_apply]

end Papers.ComplexityPolishSubgroups20261115
