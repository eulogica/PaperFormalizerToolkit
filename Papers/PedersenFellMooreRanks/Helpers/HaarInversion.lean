module
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Haar measure and inversion

For a left Haar measure on a locally compact group with modular character `m`, the integral of
`m(x) f(x⁻¹)` equals the integral of `f`. The group is not assumed second countable or σ-compact:
the identities are proved first for continuous functions with compact support.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks.HaarInversion

open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped NNReal ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

section CompactSupport

variable (μ : Measure G) [IsHaarMeasure μ]

omit [T2Space G] in
/-- [Right translation multiplies the Haar integral of a continuous function with compact
support](hyp:hf,hfc) [by the modular character](goal). -/
lemma integral_mul_right_eq {f : G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (g : G) :
    ∫ x, f (x * g) ∂μ = modularCharacter g * ∫ x, f x ∂μ := by
  have h1 := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport (map (· * g) μ) μ hf hfc
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_smul_nnreal_measure,
    ← modularCharacterFun_eq_haarScalarFactor μ g] at h1
  exact h1

omit [T2Space G] in
/-- [The modular character is continuous](goal). -/
lemma continuous_modularCharacter : Continuous (modularCharacter (G := G)) := by
  let μ : Measure G := haar
  obtain ⟨⟨f, hf⟩, hfc, h0, h1⟩ :
    ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 := exists_continuous_nonneg_pos 1
  have hpos : 0 < ∫ x, f x ∂μ := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc h0 h1
  refine NNReal.isEmbedding_coe.continuous_iff.mpr ?_
  have h2 : (fun g : G ↦ ((modularCharacter g : ℝ≥0) : ℝ)) =
      fun g ↦ (∫ x, f (x * g) ∂μ) * (∫ x, f x ∂μ)⁻¹ := by
    funext g
    rw [integral_mul_right_eq μ hf hfc g, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  change Continuous (fun g : G ↦ ((modularCharacter g : ℝ≥0) : ℝ))
  rw [h2]
  refine Continuous.mul ?_ continuous_const
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨t, ht, htx⟩ := exists_compact_mem_nhds x₀
  have hk : IsCompact (tsupport f) := hfc
  have h3 : ContinuousOn (fun g ↦ ∫ x, f (x * g) ∂μ) t := by
    refine continuousOn_integral_of_compact_support (hk.mul ht.inv) (by fun_prop) ?_
    intro g x hg hx
    by_contra h4
    refine hx ⟨x * g, subset_tsupport _ h4, g⁻¹, Set.inv_mem_inv.mpr hg, by simp⟩
  exact h3.continuousAt htx

omit [T2Space G] in
/-- [The Haar integral of a continuous function f with compact support](hyp:hf,hfc) [equals that of
m(x) f(x⁻¹), where m is the modular character](goal). -/
lemma integral_modularCharacter_mul_inv {f : G → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x, (modularCharacter x : ℝ) * f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  -- Compute the double integral of φ(x)ψ(yx), for φ(x) = f(x⁻¹), in two ways.
  obtain ⟨⟨ψ, hψ⟩, hψc, h0, h1⟩ :
    ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 := exists_continuous_nonneg_pos 1
  have hpos : 0 < ∫ x, ψ x ∂μ := hψ.integral_pos_of_hasCompactSupport_nonneg_nonzero hψc h0 h1
  let φ : G → ℝ := fun x ↦ f x⁻¹
  have hφ : Continuous φ := hf.comp continuous_inv
  have hφc : HasCompactSupport φ := hfc.comp_homeomorph (Homeomorph.inv G)
  have hK : IsCompact (tsupport φ) := hφc
  have hL : IsCompact (tsupport ψ) := hψc
  have e1 : ∫ x, ∫ y, φ x * ψ (y * x) ∂μ ∂μ =
      (∫ x, (modularCharacter x : ℝ) * f x⁻¹ ∂μ) * ∫ x, ψ x ∂μ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ∫ y, φ x * ψ (y * x) ∂μ = _
    rw [integral_const_mul, integral_mul_right_eq μ hψ hψc x]
    ring
  have e2 : ∫ x, ∫ y, φ x * ψ (y * x) ∂μ ∂μ = ∫ y, ∫ x, φ x * ψ (y * x) ∂μ ∂μ := by
    refine integral_integral_swap_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact (hK.prod (hL.mul hK.inv)) ?_
    rintro ⟨x, y⟩ hxy
    have h2 : φ x ≠ 0 := left_ne_zero_of_mul hxy
    have h3 : ψ (y * x) ≠ 0 := right_ne_zero_of_mul hxy
    exact ⟨subset_tsupport _ h2, y * x, subset_tsupport _ h3, x⁻¹,
      Set.inv_mem_inv.mpr (subset_tsupport _ h2), by simp⟩
  have e3 : ∫ y, ∫ x, φ x * ψ (y * x) ∂μ ∂μ = ∫ y, ∫ x, φ (y⁻¹ * x) * ψ x ∂μ ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h2 := integral_mul_left_eq_self (μ := μ) (fun x ↦ φ (y⁻¹ * x) * ψ x) y
    simpa only [inv_mul_cancel_left] using h2
  have e4 : ∫ y, ∫ x, φ (y⁻¹ * x) * ψ x ∂μ ∂μ = ∫ x, ∫ y, φ (y⁻¹ * x) * ψ x ∂μ ∂μ := by
    refine integral_integral_swap_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact ((hL.mul hK.inv).prod hL) ?_
    rintro ⟨y, x⟩ hxy
    have h2 : φ (y⁻¹ * x) ≠ 0 := left_ne_zero_of_mul hxy
    have h3 : ψ x ≠ 0 := right_ne_zero_of_mul hxy
    exact ⟨⟨x, subset_tsupport _ h3, (y⁻¹ * x)⁻¹,
      Set.inv_mem_inv.mpr (subset_tsupport _ h2), by simp⟩, subset_tsupport _ h3⟩
  have e5 : ∫ x, ∫ y, φ (y⁻¹ * x) * ψ x ∂μ ∂μ = (∫ x, f x ∂μ) * ∫ x, ψ x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ∫ y, φ (y⁻¹ * x) * ψ x ∂μ = _
    rw [integral_mul_const]
    congr 1
    have h2 := integral_mul_left_eq_self (μ := μ) f x⁻¹
    rw [← h2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change f (y⁻¹ * x)⁻¹ = f (x⁻¹ * y)
    simp
  exact mul_right_cancel₀ hpos.ne' (by rw [← e1, e2, e3, e4, e5])

end CompactSupport

omit [T2Space G] in
/-- [The integral of a nonnegative continuous function f with compact support](hyp:hf,hfc,h0)
[equals that of m(x) f(x⁻¹)](goal), as extended nonnegative numbers. -/
lemma lintegral_modularCharacter_mul_inv (μ : Measure G) [IsHaarMeasure μ] {f : G → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (h0 : 0 ≤ f) :
    ∫⁻ x, ENNReal.ofReal ((modularCharacter x : ℝ) * f x⁻¹) ∂μ =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hc : Continuous fun x : G ↦ (modularCharacter x : ℝ) * f x⁻¹ :=
    (NNReal.continuous_coe.comp continuous_modularCharacter).mul (hf.comp continuous_inv)
  have hcc : HasCompactSupport fun x : G ↦ (modularCharacter x : ℝ) * f x⁻¹ :=
    (hfc.comp_homeomorph (Homeomorph.inv G)).mul_left
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcc)
      (.of_forall fun x ↦ mul_nonneg (NNReal.coe_nonneg _) (h0 _)),
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
      (.of_forall h0), integral_modularCharacter_mul_inv μ hf hfc]

/-- If [the modular character is at most c on an open set W](hyp:hW,hc), then [the measure of W⁻¹
is at most c times that of W](goal). -/
lemma measure_inv_le_of_isOpen (μ : Measure G) [IsHaarMeasure μ] [μ.Regular] {W : Set G}
    (hW : IsOpen W) {c : ℝ≥0} (hc : ∀ x ∈ W, modularCharacter x ≤ c) :
    μ W⁻¹ ≤ c * μ W := by
  rw [hW.inv.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKW ↦ iSup_le fun hK ↦ ?_
  obtain ⟨⟨φ, hφ⟩, hφ1, hφ0, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK.inv
    hW.isClosed_compl (disjoint_compl_right_iff_subset.mpr (Set.inv_subset.mpr hKW))
  -- The function f(x) = m(x) φ(x), for which m(x) f(x⁻¹) = φ(x⁻¹).
  let f : G → ℝ := fun x ↦ (modularCharacter x : ℝ) * φ x
  have hf : Continuous f := (NNReal.continuous_coe.comp continuous_modularCharacter).mul hφ
  have hf1 (x : G) : (modularCharacter x : ℝ) * f x⁻¹ = φ x⁻¹ := by
    change (modularCharacter x : ℝ) * ((modularCharacter x⁻¹ : ℝ) * φ x⁻¹) = _
    rw [← mul_assoc, ← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one, one_mul]
  have h1 := lintegral_modularCharacter_mul_inv μ hf hφc.mul_left
    fun x ↦ mul_nonneg (NNReal.coe_nonneg _) (hφ01 x).1
  simp only [hf1] at h1
  calc μ K = ∫⁻ x, K.indicator 1 x ∂μ := by
        rw [lintegral_indicator_one hK.measurableSet]
    _ ≤ ∫⁻ x, ENNReal.ofReal (φ x⁻¹) ∂μ := by
        refine lintegral_mono fun x ↦ Set.indicator_le' (f := (1 : G → ℝ≥0∞))
          (g := fun x ↦ ENNReal.ofReal (φ x⁻¹)) (fun x hx ↦ ?_) (fun x _ ↦ zero_le) x
        have h2 : φ x⁻¹ = 1 := hφ1 (Set.inv_mem_inv.mpr hx)
        simp [h2]
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := h1
    _ ≤ ∫⁻ x, W.indicator (fun _ ↦ (c : ℝ≥0∞)) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ W
        · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          exact (mul_le_of_le_one_right (NNReal.coe_nonneg _) (hφ01 x).2).trans
            (NNReal.coe_le_coe.mpr (hc x hx))
        · have h2 : φ x = 0 := hφ0 hx
          simp [f, h2]
    _ = c * μ W := lintegral_indicator_const hW.measurableSet _

/-- [Inversion maps null sets for Haar measure to null sets](goal). -/
lemma quasiMeasurePreserving_inv (μ : Measure G) [IsHaarMeasure μ] [μ.Regular] :
    QuasiMeasurePreserving (fun x : G ↦ x⁻¹) μ μ := by
  refine ⟨continuous_inv.measurable, AbsolutelyContinuous.mk fun N hNm hN ↦ ?_⟩
  rw [map_apply continuous_inv.measurable hNm]
  change μ N⁻¹ = 0
  let O (k : ℕ) : Set G := {x | modularCharacter x < k}
  have hO (k : ℕ) : IsOpen (O k) := isOpen_lt continuous_modularCharacter continuous_const
  have h1 : N⁻¹ ⊆ ⋃ k, (N ∩ O k)⁻¹ := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (modularCharacter x⁻¹)
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  refine measure_mono_null h1 (measure_iUnion_null fun k ↦ ?_)
  have h2 : μ (N ∩ O k) = 0 := measure_mono_null inter_subset_left hN
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hδ : (0 : ℝ≥0∞) < ε / (k + 1) := ENNReal.div_pos (by exact_mod_cast hε.ne') (by simp)
  obtain ⟨V, hNV, hV, hμV⟩ := (N ∩ O k).exists_isOpen_lt_of_lt _ (h2 ▸ hδ)
  calc μ (N ∩ O k)⁻¹ ≤ μ (V ∩ O k)⁻¹ :=
        measure_mono (Set.inv_subset_inv.mpr (subset_inter hNV inter_subset_right))
    _ ≤ (k : ℝ≥0) * μ (V ∩ O k) :=
        measure_inv_le_of_isOpen μ (hV.inter (hO k)) fun x hx ↦ hx.2.le
    _ ≤ (k + 1) * (ε / (k + 1)) := by
        gcongr
        · simp
        · exact (measure_mono inter_subset_left).trans hμV.le
    _ ≤ ε := ENNReal.mul_div_le

/-! ### Integrable functions -/

/-- [An integrable function on a locally compact Hausdorff space](hyp:hf) [is approximated in mean
by continuous functions with compact support](goal). Mathlib's version also asks for a normal
space. -/
lemma exists_compactSupport_lintegral_sub_le {X E : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ g : X → E, eLpNorm (f - g) 1 μ ≤ ε ∧ Continuous g ∧ Integrable g μ ∧
      HasCompactSupport g := by
  refine (memLp_one_iff_integrable.mpr hf).induction_dense ENNReal.one_ne_top
    (fun g ↦ Continuous g ∧ Integrable g μ ∧ HasCompactSupport g) ?_ ?_ ?_ hε
  · intro c t ht htμ ε hε
    rcases exists_Lp_half E μ 1 hε with ⟨δ, δpos, hδ⟩
    obtain ⟨η, ηpos, hη⟩ : ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set X, μ s ≤ η →
        eLpNorm (s.indicator fun _ ↦ c) 1 μ ≤ δ :=
      exists_eLpNorm_indicator_le ENNReal.one_ne_top c δpos.ne'
    have hη' : (η : ℝ≥0∞) ≠ 0 := by exact_mod_cast ηpos.ne'
    obtain ⟨s, st, hs, hsc, μs⟩ := ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη'
    obtain ⟨V, sV, hV, hVμ, μV⟩ := hsc.measurableSet.exists_isOpen_sdiff_lt
      ((measure_mono st).trans_lt htμ).ne hη'
    obtain ⟨⟨g, hg⟩, hg1, hg0, hgc, hg01⟩ := exists_continuous_one_zero_of_isCompact hs
      hV.isClosed_compl (disjoint_compl_right_iff_subset.mpr sV)
    have hgi : Integrable (fun x ↦ g x • c) μ :=
      (hg.smul continuous_const).integrable_of_hasCompactSupport hgc.smul_right
    refine ⟨fun x ↦ g x • c, ?_, hg.smul continuous_const, hgi, hgc.smul_right⟩
    have I1 : eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 1 μ ≤ δ := by
      rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
      exact hη _ μs.le
    have I2 : eLpNorm ((fun x ↦ g x • c) - s.indicator fun _ ↦ c) 1 μ ≤ δ := by
      refine (eLpNorm_mono fun x ↦ ?_).trans (hη _ μV.le)
      by_cases hxs : x ∈ s
      · have h1 : g x = 1 := hg1 hxs
        simp [hxs, h1]
      · by_cases hxV : x ∈ V
        · have h0 : 0 ≤ g x := (hg01 x).1
          have h1 : |g x| ≤ 1 := (abs_of_nonneg h0).trans_le (hg01 x).2
          simpa [hxs, hxV, norm_smul] using mul_le_of_le_one_left (norm_nonneg c) h1
        · have h1 : g x = 0 := hg0 hxV
          simp [hxs, hxV, h1]
    have I3 := (hδ _ _ (hgi.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator hsc.measurableSet))
      ((aestronglyMeasurable_const.indicator hsc.measurableSet).sub
        (aestronglyMeasurable_const.indicator ht)) I2 I1).le
    rwa [sub_add_sub_cancel] at I3
  · rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    exact ⟨hf1.add hg1, hf2.add hg2, hf3.add hg3⟩
  · exact fun f hf ↦ hf.2.1.aestronglyMeasurable

/-- For [an integrable function f with values in a normed space](hyp:hf), [there are continuous
functions with compact support that converge to f both in mean and almost everywhere](goal). -/
lemma exists_seq_compactSupport {X E : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : Integrable f μ) :
    ∃ φ : ℕ → X → E, (∀ n, Continuous (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      Tendsto (fun n ↦ ∫⁻ x, ‖f x - φ n x‖ₑ ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) := by
  have h1 (n : ℕ) : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
  choose φ hφ1 hφ hφi hφc using fun n ↦ exists_compactSupport_lintegral_sub_le hf (h1 n)
  have h2 : Tendsto (fun n ↦ ∫⁻ x, ‖f x - φ n x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ (eLpNorm_one_eq_lintegral_enorm (f := f - φ n)).symm.trans_le (hφ1 n)
    have h3 := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine h3.congr fun n ↦ ?_
    simp
  have h3 : TendstoInMeasure μ φ atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n ↦ (hφi n).aestronglyMeasurable)
      hf.aestronglyMeasurable (h2.congr fun n ↦ ?_)
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun x ↦ enorm_sub_rev _ _
  obtain ⟨ns, hns, h4⟩ := h3.exists_seq_tendsto_ae
  exact ⟨fun n ↦ φ (ns n), fun n ↦ hφ _, fun n ↦ hφc _, h2.comp hns.tendsto_atTop, h4⟩

/-- If [the functions φₙ converge to f in mean](hyp:hφ,h), then [the lower limit of their integral
norms is at most that of f](goal). -/
lemma liminf_lintegral_enorm_le {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) {φ : ℕ → X → E}
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖f x - φ n x‖ₑ ∂μ) atTop (𝓝 0)) :
    liminf (fun n ↦ ∫⁻ x, ‖φ n x‖ₑ ∂μ) atTop ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have h1 : Tendsto (fun n ↦ (∫⁻ x, ‖f x‖ₑ ∂μ) + ∫⁻ x, ‖f x - φ n x‖ₑ ∂μ) atTop
      (𝓝 (∫⁻ x, ‖f x‖ₑ ∂μ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h
  rw [← h1.liminf_eq]
  refine liminf_le_liminf (.of_forall fun n ↦ ?_)
  rw [← lintegral_add_left' hf.enorm]
  refine lintegral_mono fun x ↦ ?_
  have h2 := enorm_sub_le (a := f x) (b := f x - φ n x)
  rwa [sub_sub_cancel] at h2

/-! ### Inversion of integrable functions -/

section Integrable

variable {μ : Measure G} [IsHaarMeasure μ] [μ.Regular]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For [an integrable function f](hyp:hf), [the function m(x) f(x⁻¹) is integrable, and its
integral norm is at most that of f](goal). -/
lemma integrable_modularCharacter_smul_inv_and_le {f : G → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ (modularCharacter x : ℝ) • f x⁻¹) μ ∧
      ∫⁻ x, ‖(modularCharacter x : ℝ) • f x⁻¹‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (modularCharacter x : ℝ) • f x⁻¹) μ :=
    (NNReal.continuous_coe.comp continuous_modularCharacter).aestronglyMeasurable.smul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv μ))
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := exists_seq_compactSupport hf
  have h3 (n : ℕ) : ∫⁻ x, ‖(modularCharacter x : ℝ) • φ n x⁻¹‖ₑ ∂μ = ∫⁻ x, ‖φ n x‖ₑ ∂μ := by
    have h4 := lintegral_modularCharacter_mul_inv μ (hφ n).norm (hφc n).norm
      fun x ↦ norm_nonneg _
    simpa only [← ofReal_norm, norm_smul, NNReal.norm_eq] using h4
  have h4 : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (modularCharacter x : ℝ) • φ n x⁻¹) atTop
      (𝓝 ((modularCharacter x : ℝ) • f x⁻¹)) := by
    filter_upwards [(quasiMeasurePreserving_inv μ).ae h2] with x hx
    exact hx.const_smul _
  have h6 : ∫⁻ x, ‖(modularCharacter x : ℝ) • f x⁻¹‖ₑ ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    refine le_trans ?_ (liminf_lintegral_enorm_le hf.aestronglyMeasurable h1)
    simp only [← h3]
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun n ↦ ?_)
    · filter_upwards [h4] with x hx
      exact (hx.enorm.liminf_eq).ge
    · exact ((((NNReal.continuous_coe.comp continuous_modularCharacter).smul
        ((hφ n).comp continuous_inv))).enorm).measurable.aemeasurable
  exact ⟨⟨hm, h6.trans_lt hf.2⟩, h6⟩

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- [Applying inversion and the modular character twice gives back the function](goal). -/
lemma modularCharacter_smul_inv_twice [LocallyCompactSpace G] (f : G → E) (x : G) :
    (modularCharacter x : ℝ) • (modularCharacter x⁻¹ : ℝ) • f x⁻¹⁻¹ = f x := by
  rw [smul_smul, ← NNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, NNReal.coe_one, one_smul,
    inv_inv]

/-- For [an integrable function f](hyp:hf), [the function m(x) f(x⁻¹) is integrable](goal). -/
lemma integrable_modularCharacter_smul_inv {f : G → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ (modularCharacter x : ℝ) • f x⁻¹) μ :=
  (integrable_modularCharacter_smul_inv_and_le hf).1

/-- For [an integrable function f](hyp:hf), [the functions f(x) and m(x) f(x⁻¹) have the same
integral norm](goal). -/
lemma lintegral_enorm_modularCharacter_smul_inv {f : G → E} (hf : Integrable f μ) :
    ∫⁻ x, ‖(modularCharacter x : ℝ) • f x⁻¹‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine le_antisymm (integrable_modularCharacter_smul_inv_and_le hf).2 ?_
  have h1 := (integrable_modularCharacter_smul_inv_and_le
    (integrable_modularCharacter_smul_inv hf)).2
  simpa only [modularCharacter_smul_inv_twice f] using h1

/-- For [an integrable real function f](hyp:hf), [the functions f(x) and m(x) f(x⁻¹) have the same
integral](goal). -/
lemma integral_modularCharacter_smul_inv_real {f : G → ℝ} (hf : Integrable f μ) :
    ∫ x, (modularCharacter x : ℝ) • f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  obtain ⟨φ, hφ, hφc, h1, -⟩ := exists_seq_compactSupport hf
  have hφi (n : ℕ) : Integrable (φ n) μ := (hφ n).integrable_of_hasCompactSupport (hφc n)
  have h2 : Tendsto (fun n ↦ ∫ x, φ n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_L1 f hf.aestronglyMeasurable (.of_forall hφi) (h1.congr fun n ↦ ?_)
    exact lintegral_congr fun x ↦ enorm_sub_rev _ _
  have h3 : Tendsto (fun n ↦ ∫ x, (modularCharacter x : ℝ) • φ n x⁻¹ ∂μ) atTop
      (𝓝 (∫ x, (modularCharacter x : ℝ) • f x⁻¹ ∂μ)) := by
    refine tendsto_integral_of_L1 _
      (integrable_modularCharacter_smul_inv hf).aestronglyMeasurable
      (.of_forall fun n ↦ integrable_modularCharacter_smul_inv (hφi n)) (h1.congr fun n ↦ ?_)
    refine (lintegral_enorm_modularCharacter_smul_inv (hf.sub (hφi n))).symm.trans ?_
    refine lintegral_congr fun x ↦ ?_
    rw [← smul_sub, ← enorm_neg, ← smul_neg]
    exact congrArg (fun z : ℝ ↦ ‖(modularCharacter x : ℝ) • z‖ₑ) (neg_sub _ _)
  refine tendsto_nhds_unique h3 (h2.congr fun n ↦ ?_)
  exact (integral_modularCharacter_mul_inv μ (hφ n) (hφc n)).symm

/-- For [an integrable complex function f](hyp:hf), [the functions f(x) and m(x) f(x⁻¹) have the
same integral](goal). -/
lemma integral_modularCharacter_mul_inv_complex {f : G → ℂ} (hf : Integrable f μ) :
    ∫ x, (modularCharacter x : ℂ) * f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  have h1 := integrable_modularCharacter_smul_inv hf
  have h2 : (fun x ↦ (modularCharacter x : ℂ) * f x⁻¹) =
      fun x ↦ (modularCharacter x : ℝ) • f x⁻¹ := by
    funext x
    rw [Complex.real_smul]
  rw [h2, ← integral_re_add_im h1, ← integral_re_add_im hf]
  have h3 := integral_modularCharacter_smul_inv_real hf.re
  have h4 := integral_modularCharacter_smul_inv_real hf.im
  rw [← h3, ← h4]
  simp

end Integrable

end Papers.PedersenFellMooreRanks.HaarInversion
