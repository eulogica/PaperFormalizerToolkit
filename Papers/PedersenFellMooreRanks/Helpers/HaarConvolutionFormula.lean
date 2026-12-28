module
public import Papers.PedersenFellMooreRanks.Helpers.HaarConvolution

/-!
# The pointwise formula for convolution on L¹ of a locally compact group

For integrable functions f and g on a locally compact group, the convolution of f and g is
x ↦ ∫ f(y) g(y⁻¹x) dy almost everywhere. The group is not assumed second countable, so the product
measurability needed for the usual proof by Fubini's theorem is not available. The formula is
proved for continuous functions with compact support and passed to the limit.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks.HaarConvolution

open MeasureTheory MeasureTheory.Measure Filter Set Topology HaarInversion
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [μ.Regular]

variable (μ) in
omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- For [a bounded continuous function χ](hyp:hχ,hC), the [functional f ↦ ∫ χ(x) f(x) dx on
L¹](goal). -/
noncomputable def testFunctional {χ : G → ℂ} (hχ : Continuous χ) {C : ℝ}
    (hC : ∀ x, ‖χ x‖ ≤ C) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x • χ x ∂μ
      map_add' := fun f g ↦ by
        rw [← integral_add (integrable_smul_of_bounded (L1.integrable_coeFn f) hχ hC)
          (integrable_smul_of_bounded (L1.integrable_coeFn g) hχ hC)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, add_smul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply]
        exact smul_assoc _ _ _ } C fun f ↦ by
    change ‖∫ x, f x • χ x ∂μ‖ ≤ C * ‖f‖
    rw [mul_comm, L1.norm_eq_integral_norm, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
      (.of_forall fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- [The functional of χ at f is the integral of f χ](goal). -/
lemma testFunctional_apply {χ : G → ℂ} (hχ : Continuous χ) {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C)
    (f : Lp ℂ 1 μ) : testFunctional μ hχ hC f = ∫ x, f x • χ x ∂μ := rfl

omit [Group G] [IsTopologicalGroup G] [IsHaarMeasure μ] in
/-- [An integrable function f](hyp:hf) [whose integral against every continuous function with
compact support vanishes](hyp:h) [is zero almost everywhere](goal). -/
lemma ae_eq_zero_of_integral_compactSupport {f : G → ℂ} (hf : Integrable f μ)
    (h : ∀ χ : G → ℂ, Continuous χ → HasCompactSupport χ → ∫ x, χ x * f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hf fun s hs hμs ↦ ?_
  have h1 : Integrable (s.indicator fun _ ↦ (1 : ℂ)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμs.ne)
  obtain ⟨φ, hφ, hφc, -, h2⟩ := exists_seq_compactSupport h1
  -- Truncate the approximating functions so that they are bounded by one.
  let c (z : ℂ) : ℂ := (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z
  have hpos (z : ℂ) : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  have hc : Continuous c := (Complex.continuous_ofReal.comp
    ((continuous_const.max continuous_norm).inv₀ fun z ↦ (hpos z).ne')).mul continuous_id
  have hc1 (z : ℂ) : ‖c z‖ ≤ 1 := by
    change ‖(((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hpos z).le),
      inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  have hc0 : c 0 = 0 := mul_zero _
  have hcs (z : ℂ) (hz : z = 1) : c z = 1 := by simp [c, hz]
  have hcc (n : ℕ) : HasCompactSupport fun x ↦ c (φ n x) := (hφc n).comp_left (g := c) hc0
  have h3 (n : ℕ) : ∫ x, c (φ n x) * f x ∂μ = 0 := h _ (hc.comp (hφ n)) (hcc n)
  have h4 : Tendsto (fun n ↦ ∫ x, c (φ n x) * f x ∂μ) atTop
      (𝓝 (∫ x, s.indicator f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) (fun n ↦ ?_) hf.norm
      (fun n ↦ .of_forall fun x ↦ ?_) ?_
    · have h7 := (hc.comp (hφ n)).integrable_of_hasCompactSupport (μ := μ) (hcc n)
      exact h7.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc1 _)
    · filter_upwards [h2] with x hx
      have h5 := ((hc.tendsto _).comp hx).mul_const (f x)
      have h6 : c (s.indicator (fun _ ↦ (1 : ℂ)) x) * f x = s.indicator f x := by
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hcs _ rfl, one_mul]
        · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs, hc0, zero_mul]
      rw [← h6]
      exact h5
  rw [← integral_indicator hs]
  simp only [h3] at h4
  exact tendsto_nhds_unique h4 tendsto_const_nhds

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- For [a continuous function φ with compact support](hyp:hφ,hφc) and [a continuous function
ψ](hyp:hψ), [the function x ↦ ∫ φ(y) ψ(y⁻¹x) dy is continuous](goal). -/
lemma continuous_convolution_integral {𝕜 : Type*} [RCLike 𝕜] {φ ψ : G → 𝕜} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hψ : Continuous ψ) :
    Continuous fun x ↦ ∫ y, φ y * ψ (y⁻¹ * x) ∂μ := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have h1 : ContinuousOn (fun x ↦ ∫ y, φ y * ψ (y⁻¹ * x) ∂μ) univ := by
    refine continuousOn_integral_of_compact_support (k := tsupport φ) hφc (by fun_prop) ?_
    intro x y _ hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  exact h1.continuousAt univ_mem

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- [If φ and ψ have compact support, then φ(y) ψ(y⁻¹x) vanishes unless x lies in a fixed compact
set](goal). -/
lemma convolution_support [IsTopologicalGroup G] {𝕜 : Type*} [RCLike 𝕜] {φ ψ : G → 𝕜} {x y : G}
    (h : φ y * ψ (y⁻¹ * x) ≠ 0) : x ∈ tsupport φ * tsupport ψ :=
  ⟨y, subset_tsupport _ (left_ne_zero_of_mul h), y⁻¹ * x,
    subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] [μ.Regular] in
/-- For [functions φ and ψ with compact support](hyp:hφc,hψc), [the function x ↦ ∫ φ(y) ψ(y⁻¹x) dy
has compact support](goal). -/
lemma hasCompactSupport_convolution_integral {𝕜 : Type*} [RCLike 𝕜] {φ ψ : G → 𝕜}
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ) :
    HasCompactSupport fun x ↦ ∫ y, φ y * ψ (y⁻¹ * x) ∂μ := by
  have hK : IsCompact (tsupport φ) := hφc
  have hL : IsCompact (tsupport ψ) := hψc
  refine HasCompactSupport.of_support_subset_isCompact (hK.mul hL) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ : ∃ y, φ y * ψ (y⁻¹ * x) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (by simp [h])
  exact convolution_support hy

/-- For [continuous functions φ and ψ with compact support](hyp:hφ,hφc,hψ,hψc), [the convolution of
their classes is the function x ↦ ∫ φ(y) ψ(y⁻¹x) dy almost everywhere](goal). -/
lemma convolution_ae_of_compactSupport {φ ψ : G → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {f g : Lp ℂ 1 μ}
    (hf : f =ᵐ[μ] φ) (hg : g =ᵐ[μ] ψ) :
    convolution μ f g =ᵐ[μ] fun x ↦ ∫ y, φ y * ψ (y⁻¹ * x) ∂μ := by
  have hK : IsCompact (tsupport φ) := hφc
  have hL : IsCompact (tsupport ψ) := hψc
  have hcont := continuous_convolution_integral (μ := μ) hφ hφc hψ
  have hcs := hasCompactSupport_convolution_integral (μ := μ) hφc hψc
  have hint := hcont.integrable_of_hasCompactSupport (μ := μ) hcs
  refine (ae_eq_zero_of_integral_compactSupport
    ((L1.integrable_coeFn (convolution μ f g)).sub hint) fun χ hχ hχc ↦ ?_).mono fun x hx ↦
      sub_eq_zero.mp hx
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hχc
  have hχi (F : G → ℂ) (hF : Integrable F μ) : Integrable (fun x ↦ χ x * F x) μ := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_of_bounded hF hχ hC
  have e1 : ∫ x, χ x * convolution μ f g x ∂μ =
      ∫ y, ∫ x, χ x * (φ y * ψ (y⁻¹ * x)) ∂μ ∂μ := by
    have h1 := (testFunctional μ hχ hC).integral_comp_comm
      (isContractiveRepresentation_leftTranslation.integrable_smul (L1.integrable_coeFn f) g)
    rw [← convolution_apply, testFunctional_apply] at h1
    simp only [smul_eq_mul, mul_comm (convolution μ f g _)] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    rw [map_smul, testFunctional_apply, hy, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    have h2 := (measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp hg
    filter_upwards [leftTranslation_ae y g, h2] with x hx hx2
    rw [hx, smul_eq_mul, show g (y⁻¹ * x) = ψ (y⁻¹ * x) from hx2]
    ring
  have e2 : ∫ y, ∫ x, χ x * (φ y * ψ (y⁻¹ * x)) ∂μ ∂μ =
      ∫ x, ∫ y, χ x * (φ y * ψ (y⁻¹ * x)) ∂μ ∂μ := by
    refine integral_integral_swap_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact (hK.prod (hK.mul hL)) ?_
    rintro ⟨y, x⟩ hxy
    have h1 : φ y * ψ (y⁻¹ * x) ≠ 0 := right_ne_zero_of_mul hxy
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h1), convolution_support h1⟩
  have e3 : ∫ x, ∫ y, χ x * (φ y * ψ (y⁻¹ * x)) ∂μ ∂μ =
      ∫ x, χ x * ∫ y, φ y * ψ (y⁻¹ * x) ∂μ ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ integral_const_mul _ _)
  change ∫ x, χ x * (convolution μ f g x - ∫ y, φ y * ψ (y⁻¹ * x) ∂μ) ∂μ = 0
  simp only [mul_sub]
  rw [integral_sub (hχi _ (L1.integrable_coeFn _)) (hχi _ hint), e1, e2, e3, sub_self]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- For [continuous functions φ and ψ with compact support](hyp:hφ,hφc,hψ,hψc), [the function
x ↦ ∫ |φ(y) ψ(y⁻¹x)| dy is measurable and its integral is the product of the integrals of |φ| and
|ψ|](goal). -/
lemma lintegral_convolution_of_compactSupport {φ ψ : G → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Measurable (fun x ↦ ∫⁻ y, ‖φ y * ψ (y⁻¹ * x)‖ₑ ∂μ) ∧
      ∫⁻ x, ∫⁻ y, ‖φ y * ψ (y⁻¹ * x)‖ₑ ∂μ ∂μ = (∫⁻ x, ‖φ x‖ₑ ∂μ) * ∫⁻ x, ‖ψ x‖ₑ ∂μ := by
  have hK : IsCompact (tsupport φ) := hφc
  have hL : IsCompact (tsupport ψ) := hψc
  have h1 (x : G) : ∫⁻ y, ‖φ y * ψ (y⁻¹ * x)‖ₑ ∂μ =
      ENNReal.ofReal (∫ y, ‖φ y‖ * ‖ψ (y⁻¹ * x)‖ ∂μ) := by
    have h2 : Integrable (fun y ↦ φ y * ψ (y⁻¹ * x)) μ :=
      (hφ.mul (by fun_prop)).integrable_of_hasCompactSupport hφc.mul_right
    rw [← ofReal_integral_norm_eq_lintegral_enorm h2]
    simp only [norm_mul]
  have hcont := continuous_convolution_integral (μ := μ) hφ.norm hφc.norm hψ.norm
  have hcs := hasCompactSupport_convolution_integral (μ := μ) hφc.norm hψc.norm
  simp only [h1]
  refine ⟨hcont.measurable.ennreal_ofReal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrable_of_hasCompactSupport hcs)
    (.of_forall fun x ↦ integral_nonneg fun y ↦ by positivity)]
  have h2 : ∫ x, ∫ y, ‖φ y‖ * ‖ψ (y⁻¹ * x)‖ ∂μ ∂μ = ∫ y, ∫ x, ‖φ y‖ * ‖ψ (y⁻¹ * x)‖ ∂μ ∂μ := by
    refine integral_integral_swap_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact ((hK.mul hL).prod hK) ?_
    rintro ⟨x, y⟩ hxy
    have h3 : φ y * ψ (y⁻¹ * x) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_mul]
      exact hxy
    exact ⟨convolution_support h3, subset_tsupport _ (left_ne_zero_of_mul h3)⟩
  have h3 (y : G) : ∫ x, ‖φ y‖ * ‖ψ (y⁻¹ * x)‖ ∂μ = ‖φ y‖ * ∫ x, ‖ψ x‖ ∂μ := by
    rw [integral_const_mul, integral_mul_left_eq_self (fun x ↦ ‖ψ x‖) y⁻¹]
  rw [h2]
  simp only [h3]
  rw [integral_mul_const, ENNReal.ofReal_mul (integral_nonneg fun x ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm (hφ.integrable_of_hasCompactSupport hφc),
    ofReal_integral_norm_eq_lintegral_enorm (hψ.integrable_of_hasCompactSupport hψc)]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [μ.Regular] in
/-- [The integral norm of φ is at most that of f plus that of f - φ](goal). -/
lemma lintegral_enorm_le_add {f : G → ℂ} (hf : AEStronglyMeasurable f μ) (φ : G → ℂ) :
    ∫⁻ x, ‖φ x‖ₑ ∂μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) + ∫⁻ x, ‖f x - φ x‖ₑ ∂μ := by
  rw [← lintegral_add_left' hf.enorm]
  refine lintegral_mono fun x ↦ ?_
  have h2 := enorm_sub_le (a := f x) (b := f x - φ x)
  rwa [sub_sub_cancel] at h2

/-- For [a group element x](hyp:x), [the map y ↦ y⁻¹x pulls null sets back to null sets](goal). -/
lemma quasiMeasurePreserving_inv_mul (x : G) :
    QuasiMeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ := by
  have h1 : (fun y : G ↦ y⁻¹ * x) = (fun y ↦ y⁻¹) ∘ (x⁻¹ * ·) := by
    funext y
    simp
  rw [h1]
  exact (quasiMeasurePreserving_inv μ).comp
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving

/-- For [integrable functions f and g](hyp:hf,hg), [the function x ↦ ∫ |f(y) g(y⁻¹x)| dy has a
measurable upper bound whose integral is at most the product of the integrals of |f| and
|g|](goal). -/
lemma exists_convolution_bound {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∃ H : G → ℝ≥0∞, Measurable H ∧ (∀ x, ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ ≤ H x) ∧
      ∫⁻ x, H x ∂μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) * ∫⁻ x, ‖g x‖ₑ ∂μ := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := exists_seq_compactSupport hf
  obtain ⟨ψ, hψ, hψc, h3, h4⟩ := exists_seq_compactSupport hg
  have h5 (n : ℕ) := lintegral_convolution_of_compactSupport (μ := μ) (hφ n) (hφc n) (hψ n) (hψc n)
  refine ⟨fun x ↦ liminf (fun n ↦ ∫⁻ y, ‖φ n y * ψ n (y⁻¹ * x)‖ₑ ∂μ) atTop,
    .liminf fun n ↦ (h5 n).1, fun x ↦ ?_, ?_⟩
  · have h6 := quasiMeasurePreserving_inv_mul (μ := μ) x
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun n ↦ ?_)
    · filter_upwards [h2, h6.ae h4] with y hy hy'
      exact ((hy.mul hy').enorm.liminf_eq).ge
    · have h7 : Continuous fun y ↦ φ n y * ψ n (y⁻¹ * x) :=
        (hφ n).mul ((hψ n).comp (by fun_prop))
      exact h7.enorm.measurable.aemeasurable
  · refine (lintegral_liminf_le fun n ↦ (h5 n).1).trans ?_
    have h6 : Tendsto (fun n ↦ ((∫⁻ x, ‖f x‖ₑ ∂μ) + ∫⁻ x, ‖f x - φ n x‖ₑ ∂μ) *
        ((∫⁻ x, ‖g x‖ₑ ∂μ) + ∫⁻ x, ‖g x - ψ n x‖ₑ ∂μ)) atTop
        (𝓝 ((∫⁻ x, ‖f x‖ₑ ∂μ) * ∫⁻ x, ‖g x‖ₑ ∂μ)) := by
      have h7 := tendsto_const_nhds (x := ∫⁻ x, ‖f x‖ₑ ∂μ) |>.add h1
      have h8 := tendsto_const_nhds (x := ∫⁻ x, ‖g x‖ₑ ∂μ) |>.add h3
      rw [add_zero] at h7 h8
      exact ENNReal.Tendsto.mul h7 (.inr hg.2.ne) h8 (.inr hf.2.ne)
    rw [← h6.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [(h5 n).2]
    exact mul_le_mul' (lintegral_enorm_le_add hf.aestronglyMeasurable _)
      (lintegral_enorm_le_add hg.aestronglyMeasurable _)

/-- For [integrable functions f and g](hyp:hf,hg), [y ↦ f(y) g(y⁻¹x) is integrable for almost every
x](goal). -/
lemma ae_integrable_convolution {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ := by
  obtain ⟨H, hH, h1, h2⟩ := exists_convolution_bound hf hg
  filter_upwards [ae_lt_top hH (h2.trans_lt (ENNReal.mul_lt_top hf.2 hg.2)).ne] with x hx
  exact ⟨hf.aestronglyMeasurable.mul
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul x)),
    (h1 x).trans_lt hx⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [μ.Regular] in
/-- If [u is the class of u'](hyp:hu) and [integrable functions θₙ converge to u' in
mean](hyp:hθ,h), then [their classes converge to u](goal). -/
lemma tendsto_toL1_of_lintegral {u : Lp ℂ 1 μ} {u' : G → ℂ} (hu : u =ᵐ[μ] u') {θ : ℕ → G → ℂ}
    (hθ : ∀ n, Integrable (θ n) μ)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖u' x - θ n x‖ₑ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hθ n).toL1 (θ n)) atTop (𝓝 u) := by
  refine tendsto_iff_edist_tendsto_0.mpr (h.congr fun n ↦ ?_)
  rw [edist_comm, L1.edist_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hu, (hθ n).coeFn_toL1] with x hx hx'
  rw [hx, hx', edist_eq_enorm_sub]

/-- For [integrable functions f, g, φ, ψ](hyp:hf,hg,hφ,hψ), [the difference of the convolution
integrals of (f, g) and of (φ, ψ) has a measurable bound with integral at most
‖f - φ‖ ‖g‖ + ‖φ‖ ‖g - ψ‖](goal). -/
lemma exists_convolution_difference_bound {f g φ ψ : G → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hφ : Integrable φ μ) (hψ : Integrable ψ μ) :
    ∃ H : G → ℝ≥0∞, Measurable H ∧
      (∀ x, Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ → Integrable (fun y ↦ φ y * ψ (y⁻¹ * x)) μ →
        ‖(∫ y, f y * g (y⁻¹ * x) ∂μ) - ∫ y, φ y * ψ (y⁻¹ * x) ∂μ‖ₑ ≤ H x) ∧
      ∫⁻ x, H x ∂μ ≤ (∫⁻ x, ‖f x - φ x‖ₑ ∂μ) * (∫⁻ x, ‖g x‖ₑ ∂μ) +
        (∫⁻ x, ‖φ x‖ₑ ∂μ) * ∫⁻ x, ‖g x - ψ x‖ₑ ∂μ := by
  obtain ⟨H₁, hm₁, hb₁, hi₁⟩ := exists_convolution_bound (hf.sub hφ) hg
  obtain ⟨H₂, hm₂, hb₂, hi₂⟩ := exists_convolution_bound hφ (hg.sub hψ)
  refine ⟨fun x ↦ H₁ x + H₂ x, hm₁.add hm₂, fun x h1 h2 ↦ ?_, ?_⟩
  · rw [← integral_sub h1 h2]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine le_trans ?_ (add_le_add (hb₁ x) (hb₂ x))
    have hm : AEMeasurable (fun y ↦ ‖(f - φ) y * g (y⁻¹ * x)‖ₑ) μ :=
      ((hf.sub hφ).aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_inv_mul x))).enorm
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun y ↦ ?_
    refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
    congr 1
    simp only [Pi.sub_apply]
    ring
  · rw [lintegral_add_left hm₁]
    exact add_le_add hi₁ hi₂

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [BorelSpace G] [IsHaarMeasure μ] [μ.Regular] in
/-- [A function r](hyp:r) [whose norm is bounded almost everywhere by measurable
functions Uₙ](hyp:hU,hr) [with integrals tending to zero](hyp:h) [vanishes almost
everywhere](goal). -/
lemma ae_eq_zero_of_bounds {r : G → ℂ} {U : ℕ → G → ℝ≥0∞} (hU : ∀ n, Measurable (U n))
    (hr : ∀ᵐ x ∂μ, ∀ n, ‖r x‖ₑ ≤ U n x) (h : Tendsto (fun n ↦ ∫⁻ x, U n x ∂μ) atTop (𝓝 0)) :
    r =ᵐ[μ] 0 := by
  have h4 : ∫⁻ x, liminf (fun n ↦ U n x) atTop ∂μ = 0 :=
    le_antisymm ((lintegral_liminf_le hU).trans_eq h.liminf_eq) zero_le
  have h5 : Measurable (fun x ↦ liminf (fun n ↦ U n x) atTop) := .liminf hU
  filter_upwards [(lintegral_eq_zero_iff h5).mp h4, hr] with x hx hx'
  refine enorm_eq_zero.mp (le_antisymm ?_ zero_le)
  rw [← show liminf (fun n ↦ U n x) atTop = 0 from hx]
  exact le_liminf_of_le (by isBoundedDefault) (.of_forall hx')

/-- [Convolution is jointly continuous](goal) along [convergent sequences](hyp:hF,hK). -/
lemma tendsto_convolution {F K : ℕ → Lp ℂ 1 μ} {f g : Lp ℂ 1 μ} (hF : Tendsto F atTop (𝓝 f))
    (hK : Tendsto K atTop (𝓝 g)) :
    Tendsto (fun n ↦ convolution μ (F n) (K n)) atTop (𝓝 (convolution μ f g)) := by
  generalize convolution μ = B
  exact (B.continuous₂.tendsto (f, g)).comp (hF.prodMk_nhds hK)

/-- Suppose that [vₙ converges to w in L¹(G)](hyp:h3), that [f' and g' are
integrable](hyp:hfi,hgi), that [continuous functions φₙ and ψₙ with compact support converge to them
in mean](hyp:hφ,hφc,hψ,hψc,h1,h2), and that [vₙ is x ↦ ∫ φₙ(y) ψₙ(y⁻¹x) dy almost
everywhere](hyp:happ). Then [w is x ↦ ∫ f'(y) g'(y⁻¹x) dy almost everywhere](goal). -/
lemma convolution_limit_ae {f' g' : G → ℂ} (hfi : Integrable f' μ) (hgi : Integrable g' μ)
    {φ ψ : ℕ → G → ℂ} (hφ : ∀ n, Continuous (φ n)) (hφc : ∀ n, HasCompactSupport (φ n))
    (hψ : ∀ n, Continuous (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (h1 : Tendsto (fun n ↦ ∫⁻ x, ‖f' x - φ n x‖ₑ ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ ∫⁻ x, ‖g' x - ψ n x‖ₑ ∂μ) atTop (𝓝 0))
    {v : ℕ → Lp ℂ 1 μ} {w : Lp ℂ 1 μ} (h3 : Tendsto v atTop (𝓝 w))
    (happ : ∀ n, v n =ᵐ[μ] fun x ↦ ∫ y, φ n y * ψ n (y⁻¹ * x) ∂μ) :
    w =ᵐ[μ] fun x ↦ ∫ y, f' y * g' (y⁻¹ * x) ∂μ := by
  have hφi (n : ℕ) : Integrable (φ n) μ := (hφ n).integrable_of_hasCompactSupport (hφc n)
  have hψi (n : ℕ) : Integrable (ψ n) μ := (hψ n).integrable_of_hasCompactSupport (hψc n)
  choose H hHm hHb hHi using fun n ↦ exists_convolution_difference_bound hfi hgi (hφi n) (hψi n)
  have hint := ae_integrable_convolution hfi hgi
  have h5 : Tendsto (fun n ↦ ∫⁻ x, ‖v n x - w x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine (tendsto_iff_edist_tendsto_0.mp h3).congr fun n ↦ ?_
    rw [L1.edist_def]
    simp only [edist_eq_enorm_sub]
  have h6 : Tendsto (fun n ↦ ((∫⁻ x, ‖f' x - φ n x‖ₑ ∂μ) * (∫⁻ x, ‖g' x‖ₑ ∂μ) +
      ((∫⁻ x, ‖f' x‖ₑ ∂μ) + ∫⁻ x, ‖f' x - φ n x‖ₑ ∂μ) * ∫⁻ x, ‖g' x - ψ n x‖ₑ ∂μ) +
        ∫⁻ x, ‖v n x - w x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h7 := ENNReal.Tendsto.mul_const (b := ∫⁻ x, ‖g' x‖ₑ ∂μ) h1 (.inr hgi.2.ne)
    have h8 := tendsto_const_nhds (x := ∫⁻ x, ‖f' x‖ₑ ∂μ) |>.add h1
    have h9 := ENNReal.Tendsto.mul h8 (.inr ENNReal.zero_ne_top) h2
      (.inr (by rw [add_zero]; exact hfi.2.ne))
    simpa using (h7.add h9).add h5
  have h4 : (fun x ↦ (∫ y, f' y * g' (y⁻¹ * x) ∂μ) - w x) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_bounds (U := fun n x ↦ H n x + ‖v n x - w x‖ₑ) (fun n ↦ ?_) ?_ ?_
    · exact (hHm n).add
        ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).enorm
    · filter_upwards [hint, ae_all_iff.mpr happ] with x hxi hxa n
      have hxn : Integrable (fun y ↦ φ n y * ψ n (y⁻¹ * x)) μ :=
        ((hφ n).mul ((hψ n).comp (by fun_prop))).integrable_of_hasCompactSupport
          (hφc n).mul_right
      rw [← sub_add_sub_cancel _ (v n x) (w x)]
      refine (enorm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [hxa n]
      exact hHb n x hxi hxn
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ ↦ zero_le)
        fun n ↦ ?_
      change ∫⁻ x, (H n x + ‖v n x - w x‖ₑ) ∂μ ≤ _
      rw [lintegral_add_left (hHm n)]
      refine add_le_add ((hHi n).trans (add_le_add le_rfl ?_)) le_rfl
      exact mul_le_mul' (lintegral_enorm_le_add hfi.aestronglyMeasurable _) le_rfl
  filter_upwards [h4] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- For [representatives f' and g' of classes f and g in L¹(G)](hyp:hf,hg), [the convolution of f
and g is x ↦ ∫ f'(y) g'(y⁻¹x) dy almost everywhere](goal). -/
theorem convolution_ae {f g : Lp ℂ 1 μ} {f' g' : G → ℂ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    convolution μ f g =ᵐ[μ] fun x ↦ ∫ y, f' y * g' (y⁻¹ * x) ∂μ := by
  have hfi : Integrable f' μ := (L1.integrable_coeFn f).congr hf
  have hgi : Integrable g' μ := (L1.integrable_coeFn g).congr hg
  obtain ⟨φ, hφ, hφc, h1, -⟩ := exists_seq_compactSupport hfi
  obtain ⟨ψ, hψ, hψc, h2, -⟩ := exists_seq_compactSupport hgi
  have hφi (n : ℕ) : Integrable (φ n) μ := (hφ n).integrable_of_hasCompactSupport (hφc n)
  have hψi (n : ℕ) : Integrable (ψ n) μ := (hψ n).integrable_of_hasCompactSupport (hψc n)
  exact convolution_limit_ae hfi hgi hφ hφc hψ hψc h1 h2
    (tendsto_convolution (tendsto_toL1_of_lintegral hf hφi h1)
      (tendsto_toL1_of_lintegral hg hψi h2)) fun n ↦
        convolution_ae_of_compactSupport (hφ n) (hφc n) (hψ n) (hψc n)
          (hφi n).coeFn_toL1 (hψi n).coeFn_toL1

end Papers.PedersenFellMooreRanks.HaarConvolution
