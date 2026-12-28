module

public import Papers.PedersenFellMooreRanks.Helpers.CitedCompactGroups
public import Papers.PedersenFellMooreRanks.Helpers.CompactRestrictionDimension
public import Papers.PedersenFellMooreRanks.Helpers.RegularRepresentation

/-!
# Groups with compact commutator closure that embed into compact groups

Let L be a topological group that admits an injective continuous homomorphism f into a compact
group C, and suppose that the commutator subgroup of L has compact closure K. We show that every
irreducible unitary representation τ of L has finite dimension.

* An injective continuous homomorphism j from a compact group K into a locally compact group C
  separates measures: if h is a continuous function on K whose value at 1 has positive real part,
  then the operators ∫ h(k)σ(j(k)) dk are not zero for all irreducible representations σ of C.
  Otherwise the operator ∫ h(k)λ(j(k)) dk would vanish for the regular representation λ of C,
  while its coefficient at the indicator function of a small neighbourhood of 1 is positive.
* With h(k) = ⟨τ(k)v, v⟩ this gives an irreducible representation σ of C, which has finite
  dimension, and a nonzero operator from the space of σ to that of τ that intertwines the
  restrictions of σ ∘ f and τ to K. Since L/K is commutative, τ has finite dimension.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Set Filter Topology CoefficientApproximation
open MeasureTheory.Measure (haar)
open scoped Pointwise InnerProductSpace

section Pullback

variable {G C : Type u} [Group G] [TopologicalSpace G] [Group C] [TopologicalSpace C]

/-- The [composition of a unitary representation σ](goal) of [a group C](hyp:σ) with [a continuous
homomorphism f from a group G to C](hyp:f). -/
def compHom (f : G →ₜ* C) (σ : GroupUnitaryRepresentation C) : GroupUnitaryRepresentation G where
  H := σ.H
  op g := σ.op (f g)
  map_one := by rw [map_one, σ.map_one]
  map_mul g h := by rw [map_mul, σ.map_mul]
  isUnitary g := σ.isUnitary (f g)
  stronglyContinuous ξ := (σ.stronglyContinuous ξ).comp f.continuous_toFun

end Pullback

section Separation

variable {C : Type u} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [LocallyCompactSpace C] [T2Space C] [MeasurableSpace C] [BorelSpace C]

/-- [For an element a of the group C*-algebra](hyp:a), [the elements that represent σ(g)σ(a) in all
unitary representations σ can be chosen to depend continuously on g](goal). -/
lemma exists_continuous_translate (a : FullGroupCStarAlgebra C) :
    ∃ c : C → FullGroupCStarAlgebra C, Continuous c ∧
      ∀ g (σ : GroupUnitaryRepresentation C) (v : σ.H),
        integratedForm C σ (c g) v = σ.op g (integratedForm C σ a v) := by
  choose c hc using fun g : C ↦ IsGroupMultiplier.of_group g a
  refine ⟨c, continuous_iff_continuousAt.mpr fun g ↦ ?_, hc⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h1 : Tendsto (fun x ↦ g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have h2 : Continuous fun x : C ↦ g⁻¹ * x := continuous_const_mul _
    simpa using h2.tendsto g
  filter_upwards [h1.eventually (eventually_norm_op_sub_le a (half_pos hε))] with x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine norm_le_of_forall_irreducible C (half_pos hε).le fun σ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_
  have h3 : integratedForm C σ.1 (c x - c g) v = σ.1.op g
      (σ.1.op (g⁻¹ * x) (integratedForm C σ.1 a v) - integratedForm C σ.1 a v) := by
    rw [map_sub, sub_apply, hc, hc, map_sub, ← op_mul_apply, mul_inv_cancel_left]
  rw [h3, norm_op_apply]
  exact hx σ.1 v

/-- [For every neighbourhood O of 1](hyp:hO) [there is a nonzero vector w in the space of the
regular representation λ such that ⟨w, λ(c)w⟩ is a nonnegative real number for all c and vanishes
for c outside O](goal). -/
lemma exists_regular_vector {O : Set C} (hO : O ∈ 𝓝 (1 : C)) :
    ∃ (w : (regularRepresentation C).H) (r : C → ℝ), w ≠ 0 ∧ (∀ c, 0 ≤ r c) ∧
      (∀ c ∉ O, r c = 0) ∧ ∀ c, ⟪w, (regularRepresentation C).op c w⟫_ℂ = r c := by
  obtain ⟨V, hV, hVO⟩ : ∃ V ∈ 𝓝 (1 : C), ∀ v ∈ V, ∀ w ∈ V, v / w ∈ O :=
    exists_nhds_split_inv hO
  obtain ⟨W, hW, hWV, hWc⟩ := local_compact_nhds hV
  have hWm : MeasurableSet W := hWc.isClosed.measurableSet
  let w : Lp ℂ 2 (haar : Measure C) := indicatorConstLp 2 hWm hWc.measure_lt_top.ne (1 : ℂ)
  let r (c : C) : ℝ := ∫ y, W.indicator (fun _ ↦ (1 : ℝ)) y * W.indicator (fun _ ↦ (1 : ℝ))
    (c⁻¹ * y) ∂haar
  have hw : w ≠ 0 := by
    have h1 : 0 < ‖w‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      refine Real.rpow_pos_of_pos ?_ _
      exact ENNReal.toReal_pos (MeasureTheory.Measure.measure_pos_of_mem_nhds _ hW).ne'
        hWc.measure_lt_top.ne
    exact norm_pos_iff.mp h1
  have hind (y : C) : 0 ≤ W.indicator (fun _ ↦ (1 : ℝ)) y :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) y
  refine ⟨w, r, hw, fun c ↦ integral_nonneg fun y ↦ mul_nonneg (hind _) (hind _), fun c hc ↦ ?_,
    fun c ↦ ?_⟩
  · refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ W
    · have h1 : c⁻¹ * y ∉ W := fun h2 ↦ hc (by
        have h3 := hVO y (hWV hy) _ (hWV h2)
        have h4 : y / (c⁻¹ * y) = c := by rw [div_eq_mul_inv]; group
        rwa [h4] at h3)
      simp [h1]
    · simp [hy]
  · change ⟪w, Toolkit.Tricks.Topology.haarLeftRegular haar c w⟫_ℂ = _
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_ofReal (𝕜 := ℂ))
    have h1 : (w : C → ℂ) =ᵐ[haar] W.indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
    have h2 : (Toolkit.Tricks.Topology.haarLeftRegular haar c w : C → ℂ) =ᵐ[haar]
        fun y ↦ w (c⁻¹ * y) :=
      Lp.coeFn_compMeasurePreserving w (measurePreserving_mul_left haar c⁻¹)
    have h3 := (measurePreserving_mul_left (haar : Measure C) c⁻¹).quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]
    by_cases h4 : y ∈ W <;> by_cases h5 : c⁻¹ * y ∈ W <;> simp [h4, h5]

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- [Continuous functions on a compact group](hyp:hF) [are integrable](goal). -/
lemma integrable_haar_of_continuous {E : Type v} [NormedAddCommGroup E]
    {F : K → E} (hF : Continuous F) : Integrable F (haar : Measure K) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Let [j be an injective continuous homomorphism from a compact group K into a locally compact
group C](hyp:hj), and let [h be a continuous function on K](hyp:hh) [whose value at 1 has positive
real part](hyp:h1). [Then the integral ∫ h(k)σ(j(k))w dk is not zero for some irreducible
representation σ of C and some vector w](goal). -/
theorem exists_irreducible_integral_ne_zero (j : K →ₜ* C) (hj : Function.Injective j) {h : K → ℂ}
    (hh : Continuous h) (h1 : 0 < (h 1).re) :
    ∃ (σ : GroupIrreducibleRepresentation C) (w : σ.1.H),
      ∫ k, h k • σ.1.op (j k) w ∂(haar : Measure K) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hjc : Continuous j := j.continuous_toFun
  let lam := regularRepresentation C
  -- The integral vanishes for the regular representation as well.
  have hlam (a : FullGroupCStarAlgebra C) (v : lam.H) :
      ∫ k, h k • lam.op (j k) (integratedForm C lam a v) ∂(haar : Measure K) = 0 := by
    obtain ⟨c, hc, hcσ⟩ := exists_continuous_translate a
    have hFc : Continuous fun k ↦ h k • c (j k) := hh.smul (hc.comp hjc)
    let b : FullGroupCStarAlgebra C := ∫ k, h k • c (j k) ∂(haar : Measure K)
    have hb (σ : GroupUnitaryRepresentation C) (v : σ.H) : integratedForm C σ b v =
        ∫ k, h k • σ.op (j k) (integratedForm C σ a v) ∂(haar : Measure K) := by
      let e : FullGroupCStarAlgebra C →L[ℂ] σ.H :=
        { toFun := fun a ↦ integratedForm C σ a v
          map_add' := fun a b ↦ by rw [map_add, add_apply]
          map_smul' := fun z a ↦ by rw [map_smul, smul_apply, RingHom.id_apply]
          cont := continuous_starHom_apply (integratedForm C σ) v }
      refine (e.integral_comp_comm (integrable_haar_of_continuous hFc)).symm.trans
        (integral_congr_ae (.of_forall fun k ↦ ?_))
      change e (h k • c (j k)) = _
      rw [map_smul]
      exact congrArg (h k • ·) (hcσ (j k) σ v)
    have hb0 : b = 0 := by
      refine norm_le_zero_iff.mp (norm_le_of_forall_irreducible C le_rfl fun σ ↦ ?_)
      refine (norm_le_zero_iff.mpr (ContinuousLinearMap.ext fun v ↦ ?_))
      rw [hb, hcon, zero_apply]
    rw [← hb, hb0, map_zero, zero_apply]
  -- A vector at which the coefficients of the regular representation are supported near 1.
  let V : Set K := {k | 0 < (h k).re}
  have hVo : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp hh)
  have hO : (j '' Vᶜ)ᶜ ∈ 𝓝 (1 : C) := by
    refine ((hVo.isClosed_compl.isCompact.image hjc).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨k, hk, hk1⟩
    have h2 : k = 1 := hj (hk1.trans (map_one j).symm)
    exact hk (h2 ▸ h1)
  obtain ⟨w, r, hw, hr0, hrO, hr⟩ := exists_regular_vector hO
  have hrc : Continuous fun k ↦ ⟪w, lam.op (j k) w⟫_ℂ :=
    continuous_const.inner ((lam.stronglyContinuous w).comp hjc)
  let P : ℂ := ∫ k, h k * ⟪w, lam.op (j k) w⟫_ℂ ∂(haar : Measure K)
  have hP : 0 < P.re := by
    have h2 : P.re = ∫ k, (h k * ⟪w, lam.op (j k) w⟫_ℂ).re ∂(haar : Measure K) :=
      (Complex.reCLM.integral_comp_comm (integrable_haar_of_continuous (hh.mul hrc))).symm
    have h3 (k : K) : (h k * ⟪w, lam.op (j k) w⟫_ℂ).re = (h k).re * r (j k) := by
      rw [hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [h2]
    have h4 : Continuous fun k ↦ (h k * ⟪w, lam.op (j k) w⟫_ℂ).re :=
      Complex.continuous_re.comp (hh.mul hrc)
    refine h4.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun k ↦ ?_) (x := 1) ?_
    · change 0 ≤ (h k * ⟪w, lam.op (j k) w⟫_ℂ).re
      rw [h3]
      by_cases hk : k ∈ V
      · exact mul_nonneg (le_of_lt hk) (hr0 _)
      · rw [hrO _ fun h4 ↦ h4 ⟨k, hk, rfl⟩, mul_zero]
    · have h4 : ⟪w, lam.op (j 1) w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_one, lam.map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
        simp
      rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have h5 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      positivity
  let B : ℝ := ∫ k, ‖h k‖ ∂(haar : Measure K)
  have hB : 0 ≤ B := integral_nonneg fun k ↦ norm_nonneg _
  let δ : ℝ := P.re / (2 * (B * ‖w‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨a, ha⟩ : ∃ a : FullGroupCStarAlgebra C, ‖w - integratedForm C lam a w‖ < δ := by
    have h2 := lam.isContractiveRepresentation.tendsto_approximateUnit (μ := haar) w
    obtain ⟨U, hU⟩ := (Metric.tendsto_nhds.mp h2 δ hδ).exists
    refine ⟨canonical C (HaarConvolution.approximateUnit haar U), ?_⟩
    have h3 : integratedForm C lam (canonical C (HaarConvolution.approximateUnit haar U)) =
      lam.isContractiveRepresentation.integratedForm _ _ := integratedForm_canonical C lam _
    rw [h3, ← dist_eq_norm, dist_comm]
    exact hU
  have hcont (v : lam.H) : Continuous fun k ↦ h k • lam.op (j k) v :=
    hh.smul ((lam.stronglyContinuous v).comp hjc)
  have h2 : P =
      ⟪w, ∫ k, h k • lam.op (j k) (w - integratedForm C lam a w) ∂(haar : Measure K)⟫_ℂ := by
    have h3 : ∫ k, h k • lam.op (j k) (w - integratedForm C lam a w) ∂(haar : Measure K) =
        ∫ k, h k • lam.op (j k) w ∂(haar : Measure K) := by
      simp only [map_sub, smul_sub]
      rw [integral_sub (integrable_haar_of_continuous (hcont _))
        (integrable_haar_of_continuous (hcont _)), hlam, sub_zero]
    rw [h3, ← integral_inner (integrable_haar_of_continuous (hcont _))]
    exact integral_congr_ae (.of_forall fun k ↦ (inner_smul_right _ _ _).symm)
  have h3 : ‖P‖ ≤ ‖w‖ * (B * δ) := by
    rw [h2]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono (integrable_haar_of_continuous (hcont _).norm)
      (integrable_haar_of_continuous (hh.norm.mul continuous_const)) fun k ↦ ?_
    change ‖h k • lam.op (j k) (w - integratedForm C lam a w)‖ ≤ ‖h k‖ * δ
    rw [norm_smul, norm_op_apply]
    exact mul_le_mul_of_nonneg_left ha.le (norm_nonneg _)
  have h4 : 2 * (B * ‖w‖ + 1) * δ = P.re := by simp only [δ]; field_simp
  have h5 := (Complex.re_le_norm P).trans h3
  nlinarith [norm_nonneg w, mul_nonneg hB (norm_nonneg w)]

end Separation

section Takahashi

/-- [If the integral ∫ ⟨π(k)v, v⟩σ(k)w dk is not zero](hyp:hw), then [the operator obtained by
averaging the rank-one operators ξ ↦ ⟨σ(k)w, ξ⟩π(k)v is not zero](goal). -/
lemma average_ne_zero {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (π σ : GroupUnitaryRepresentation K)
    {v : π.H} {w : σ.H} (hw : ∫ k, ⟪π.op k v, v⟫_ℂ • σ.op k w ∂(haar : Measure K) ≠ 0) :
    CompactAverage.average π σ v w ≠ 0 := by
  intro h0
  set z : σ.H := ∫ k, ⟪π.op k v, v⟫_ℂ • σ.op k w ∂(haar : Measure K) with hz
  have h1 : ⟪v, CompactAverage.average π σ v w z⟫_ℂ = 0 := by
    rw [h0, zero_apply, inner_zero_right]
  rw [CompactAverage.inner_average] at h1
  have hint : Integrable (fun k ↦ ⟪π.op k v, v⟫_ℂ • σ.op k w) (haar : Measure K) :=
    integrable_haar_of_continuous
      (((π.stronglyContinuous v).inner continuous_const).smul (σ.stronglyContinuous w))
  have h2 : ⟪z, z⟫_ℂ = ∫ k, ⟪z, σ.op k w⟫_ℂ * ⟪π.op k v, v⟫_ℂ ∂(haar : Measure K) := by
    refine (integral_inner hint z).symm.trans (integral_congr_ae (.of_forall fun k ↦ ?_))
    exact (inner_smul_right _ _ _).trans (mul_comm _ _)
  have h3 : (starRingEnd ℂ) ⟪z, z⟫_ℂ = 0 := by
    rw [h2, ← integral_conj, ← h1]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    change (starRingEnd ℂ) (⟪z, σ.op k w⟫_ℂ * ⟪π.op k v, v⟫_ℂ) = _
    rw [map_mul, inner_conj_symm, inner_conj_symm]
  exact hw (inner_self_eq_zero.mp ((map_eq_zero _).mp h3))

variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- [If a topological group L admits an injective continuous homomorphism f into a compact
group](hyp:hf) and [the commutator subgroup of L has compact closure](hyp:hL), then [every
irreducible unitary representation of L has finite dimension](goal). -/
theorem isMooreGroup_of_compact_commutator_closure {C : Type u} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] (f : L →ₜ* C) (hf : Function.Injective f)
    (hL : IsCompact (closure (commutator L : Set L))) : IsMooreGroup L := by
  intro τ
  let _ : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  let K : Subgroup L := (commutator L).topologicalClosure
  have hKn : K.Normal := (commutator L).is_normal_topologicalClosure
  have hK (x y : L) : x * y * x⁻¹ * y⁻¹ ∈ K := (commutator L).le_topologicalClosure
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hKc : IsCompact (K : Set L) := hL
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let i : K →ₜ* L := { K.subtype with continuous_toFun := continuous_subtype_val }
  let j : K →ₜ* C := f.comp i
  have hj : Function.Injective j := hf.comp Subtype.val_injective
  have := τ.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : τ.1.H)
  let τK : GroupUnitaryRepresentation K := compHom i τ.1
  obtain ⟨σ, w, hw⟩ := exists_irreducible_integral_ne_zero j hj
    (h := fun k ↦ ⟪τK.op k v, v⟫_ℂ) ((τK.stronglyContinuous v).inner continuous_const) (by
      change 0 < (⟪τ.1.op (i 1) v, v⟫_ℂ).re
      rw [map_one, τ.1.map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      have h1 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h2 : (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2 := by exact_mod_cast rfl
      change 0 < (((‖v‖ : ℝ) : ℂ) ^ 2).re
      rw [h2]
      positivity)
  let σL : GroupUnitaryRepresentation L := compHom f σ.1
  let σK : GroupUnitaryRepresentation K := compHom j σ.1
  have : FiniteDimensional ℂ σL.H := compactIrreducible_finiteDimensional C σ
  let T : σL.H →L[ℂ] τ.1.H := CompactAverage.average τK σK v w
  have hT : T ≠ 0 := average_ne_zero τK σK hw
  exact finiteDimensional_of_restriction_intertwiner hK σL τ.1 τ.2 hT
    fun k hk ξ ↦ CompactAverage.average_op τK σK v w ⟨k, hk⟩ ξ

end Takahashi

end Papers.PedersenFellMooreRanks
