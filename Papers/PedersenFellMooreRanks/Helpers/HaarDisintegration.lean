module
public import Papers.PedersenFellMooreRanks.Helpers.HaarInvolution
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Approximate identities in L¹ and representations of the group algebra

Normalized bump functions near the unit of a locally compact group form an approximate identity:
their integrated operators converge strongly to the identity for every strongly continuous
representation by contractions. Conversely, a contractive nondegenerate representation P of the
convolution algebra L¹(G) on a Banach space is the integrated form of a unique representation ρ of
G, characterized by ρ(x) P(f) = P(Lₓ f), where Lₓ f is the translate of f by x.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks.HaarConvolution

open MeasureTheory MeasureTheory.Measure Filter Set Topology HaarInversion
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] [μ.Regular]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [μ.Regular] [T2Space G] in
variable (μ) in
/-- [Every neighbourhood of the unit](hyp:hU) [contains the support of a nonnegative continuous
function with compact support and integral one](goal). -/
lemma exists_bump {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≠ 0 → x ∈ U) ∧
      ∫ x, φ x ∂μ = 1 := by
  obtain ⟨f, h1, h3, h2, h4⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) (isOpen_interior (s := U)).isClosed_compl
      (disjoint_singleton_left.mpr (not_not_intro (mem_interior_iff_mem_nhds.mpr hU)))
  have h5 : 0 < ∫ x, f x ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero h2 (fun x ↦ (h4 x).1)
      (x := 1) (by rw [h1 rfl]; exact one_ne_zero)
  refine ⟨fun x ↦ (∫ x, f x ∂μ)⁻¹ * f x, continuous_const.mul f.continuous, h2.mul_left,
    fun x ↦ mul_nonneg (inv_nonneg.mpr h5.le) (h4 x).1, fun x hx ↦ ?_, ?_⟩
  · by_contra hxU
    exact right_ne_zero_of_mul hx (h3 fun h ↦ hxU (interior_subset h))
  · rw [integral_const_mul, inv_mul_cancel₀ h5.ne']

variable (μ) in
open Classical in
/-- For [a set U](hyp:U), the [approximate unit at U](goal) is the class of a nonnegative continuous
function with support in U and integral one, when U is a neighbourhood of the unit. -/
noncomputable def approximateUnit (U : Set G) : Lp ℂ 1 μ :=
  if h : U ∈ 𝓝 (1 : G) then
    ((((exists_bump μ h).choose_spec.1).integrable_of_hasCompactSupport
      (exists_bump μ h).choose_spec.2.1).ofReal (𝕜 := ℂ)).toL1 _
  else 0

omit [T2Space G] [μ.Regular] in
/-- For [a neighbourhood U of the unit](hyp:hU), [the approximate unit at U is the class of a
nonnegative integrable function vanishing outside U and with integral one](goal). -/
lemma approximateUnit_spec {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ φ : G → ℝ, Integrable φ μ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≠ 0 → x ∈ U) ∧ ∫ x, φ x ∂μ = 1 ∧
      approximateUnit μ U =ᵐ[μ] fun x ↦ (φ x : ℂ) := by
  have h := (exists_bump μ hU).choose_spec
  refine ⟨(exists_bump μ hU).choose, h.1.integrable_of_hasCompactSupport h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2, ?_⟩
  rw [approximateUnit, dif_pos hU]
  exact Integrable.coeFn_toL1 _

omit [T2Space G] [μ.Regular] in
/-- [The approximate units have norm at most one](goal). -/
lemma norm_approximateUnit_le (U : Set G) : ‖approximateUnit μ U‖ ≤ 1 := by
  by_cases hU : U ∈ 𝓝 (1 : G)
  · obtain ⟨φ, h1, h2, -, h3, h4⟩ := approximateUnit_spec (μ := μ) hU
    rw [L1.norm_eq_integral_norm, ← h3]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [h4] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (h2 x)]
  · rw [approximateUnit, dif_neg hU, norm_zero]
    exact zero_le_one

variable (G) in
/-- The [filter of small neighbourhoods of the unit](goal) on the subsets of a topological
group. -/
def unitFilter : Filter (Set G) := (𝓝 (1 : G)).smallSets ⊓ 𝓟 {U | U ∈ 𝓝 (1 : G)}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- [There are arbitrarily small neighbourhoods of the unit](goal). -/
instance unitFilter_neBot : (unitFilter G).NeBot :=
  frequently_mem_iff_neBot.mp (frequently_smallSets_mem (𝓝 (1 : G)))

variable [CompleteSpace E]

/-- For [a strongly continuous representation by contractions](hyp:hρ), [the integrated operators
of the approximate units converge strongly to the identity](goal). -/
lemma IsContractiveRepresentation.tendsto_approximateUnit {ρ : G → E →L[ℂ] E}
    (hρ : IsContractiveRepresentation ρ) (ξ : E) :
    Tendsto (fun U ↦ hρ.integratedForm μ (approximateUnit μ U) ξ) (unitFilter G) (𝓝 ξ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h1 : {y | ‖ρ y ξ - ξ‖ < ε / 2} ∈ 𝓝 (1 : G) := by
    have h2 : Tendsto (fun y ↦ ‖ρ y ξ - ξ‖) (𝓝 1) (𝓝 0) := by
      have h3 : Continuous fun y ↦ ‖ρ y ξ - ξ‖ := ((hρ.continuous ξ).sub continuous_const).norm
      simpa [hρ.map_one] using h3.tendsto (1 : G)
    exact h2.eventually (gt_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ U in unitFilter G, U ⊆ {y | ‖ρ y ξ - ξ‖ < ε / 2} ∧ U ∈ 𝓝 (1 : G) :=
    ((eventually_smallSets_subset.mpr h1).filter_mono inf_le_left).and
      (mem_inf_of_right (mem_principal_self _))
  filter_upwards [h2] with U hU
  obtain ⟨φ, h3, h4, h5, h6, h7⟩ := approximateUnit_spec (μ := μ) hU.2
  have h8 : Integrable (fun y ↦ (φ y : ℂ) • ρ y ξ) μ := hρ.integrable_smul h3.ofReal ξ
  have h9 : Integrable (fun y ↦ (φ y : ℂ) • ξ) μ := h3.ofReal.smul_const ξ
  have h10 : hρ.integratedForm μ (approximateUnit μ U) ξ - ξ =
      ∫ y, (φ y : ℂ) • (ρ y ξ - ξ) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub h8 h9, integral_smul_const, integral_complex_ofReal, h6,
      Complex.ofReal_one, one_smul, hρ.integratedForm_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h7] with y hy
    rw [hy]
  rw [dist_eq_norm, h10]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  calc ‖∫ y, (φ y : ℂ) • (ρ y ξ - ξ) ∂μ‖ ≤ ∫ y, φ y * (ε / 2) ∂μ := by
        refine norm_integral_le_of_norm_le (h3.mul_const _) (.of_forall fun y ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h4 y)]
        by_cases hy : φ y = 0
        · rw [hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hU.1 (h5 y hy)).le (h4 y)
    _ = ε / 2 := by rw [integral_mul_const, h6, one_mul]

/-- [The integrated form of a strongly continuous representation by contractions](hyp:hρ) [is
nondegenerate](goal). -/
theorem IsContractiveRepresentation.nondegenerate {ρ : G → E →L[ℂ] E}
    (hρ : IsContractiveRepresentation ρ) :
    (⨆ f, LinearMap.range (hρ.integratedForm μ f).toLinearMap).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr fun ξ _ ↦ ?_
  refine mem_closure_of_tendsto (hρ.tendsto_approximateUnit (μ := μ) ξ) (.of_forall fun U ↦ ?_)
  exact Submodule.mem_iSup_of_mem (approximateUnit μ U) ⟨ξ, rfl⟩

/-- For [an integrable function f](hyp:f), [the convolutions of the approximate units with f
converge to f](goal). -/
lemma tendsto_approximateUnit_convolution (f : Lp ℂ 1 μ) :
    Tendsto (fun U ↦ convolution μ (approximateUnit μ U) f) (unitFilter G) (𝓝 f) :=
  isContractiveRepresentation_leftTranslation.tendsto_approximateUnit f

/-- For [a group element x](hyp:x), [the translate of a convolution is the convolution of the
translate](goal). -/
lemma leftTranslation_convolution (x : G) (f g : Lp ℂ 1 μ) :
    leftTranslation μ x (convolution μ f g) = convolution μ (leftTranslation μ x f) g :=
  (isContractiveRepresentation_leftTranslation.integratedForm_leftTranslation x f g).symm

omit [CompleteSpace E] in
/-- [Contractions](hyp:hT) of a Banach space [that converge pointwise on a dense
subspace](hyp:hM,h) [converge pointwise to a contraction](goal). -/
lemma exists_strong_limit [CompleteSpace E] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → E →L[ℂ] E} (hT : ∀ i, ‖T i‖ ≤ 1) {M : Submodule ℂ E}
    (hM : M.topologicalClosure = ⊤) (h : ∀ ξ ∈ M, ∃ η, Tendsto (fun i ↦ T i ξ) l (𝓝 η)) :
    ∃ T₀ : E →L[ℂ] E, ‖T₀‖ ≤ 1 ∧ ∀ ξ, Tendsto (fun i ↦ T i ξ) l (𝓝 (T₀ ξ)) := by
  have hle (i : ι) (ξ : E) : ‖T i ξ‖ ≤ ‖ξ‖ := by
    simpa using (T i).le_of_opNorm_le (hT i) ξ
  have h1 (ξ : E) : ∃ η, Tendsto (fun i ↦ T i ξ) l (𝓝 η) := by
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    have hξ : ξ ∈ closure (M : Set E) := by
      rw [← Submodule.topologicalClosure_coe, hM]
      trivial
    obtain ⟨m, hm, hd⟩ := Metric.mem_closure_iff.mp hξ (ε / 4) (by positivity)
    obtain ⟨η, hη⟩ := h m hm
    refine ⟨Metric.ball η (ε / 2), ?_, fun a ha b hb ↦ ?_⟩
    · refine mem_map.mpr ?_
      filter_upwards [Metric.tendsto_nhds.mp hη (ε / 4) (by positivity)] with i hi
      have h2 : dist (T i ξ) (T i m) ≤ dist ξ m := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hle i _
      have h3 := dist_triangle (T i ξ) (T i m) η
      change dist (T i ξ) η < ε / 2
      linarith
    · have h2 := dist_triangle_right a b η
      rw [Metric.mem_ball] at ha hb
      linarith
  choose f hf using h1
  let L : E →ₗ[ℂ] E :=
    { toFun := f
      map_add' := fun ξ η ↦ tendsto_nhds_unique (hf (ξ + η))
        (((hf ξ).add (hf η)).congr fun i ↦ (map_add _ _ _).symm)
      map_smul' := fun c ξ ↦ tendsto_nhds_unique (hf (c • ξ))
        (((hf ξ).const_smul c).congr fun i ↦ (map_smul _ _ _).symm) }
  refine ⟨L.mkContinuous 1 fun ξ ↦ ?_, L.mkContinuous_norm_le zero_le_one _, hf⟩
  rw [one_mul]
  exact le_of_tendsto (hf ξ).norm (.of_forall fun i ↦ hle i ξ)

omit [CompleteSpace E] in
/-- [Bounded operators that agree on the ranges of a nondegenerate family](hyp:hP,h) [are
equal](goal). -/
lemma ext_of_nondegenerate {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : ι → E →L[ℂ] E} (hP : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure = ⊤)
    {A B : E →L[ℂ] F} (h : ∀ f ξ, A (P f ξ) = B (P f ξ)) : A = B := by
  let S : Submodule ℂ E := LinearMap.ker (A - B).toLinearMap
  have h1 : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun f ↦ ?_) (A - B).isClosed_ker
    rintro _ ⟨ξ, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h f ξ))
  ext ξ
  have h2 : ξ ∈ S := h1 (hP ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp h2)

/-! ### Representations of the convolution algebra -/

section Disintegration

variable {P : Lp ℂ 1 μ →L[ℂ] E →L[ℂ] E}

/-- Let [P be a multiplicative map from L¹(G) to bounded operators](hyp:hmul) [that does not
increase norms](hyp:hnorm) and [is nondegenerate](hyp:hP). For [a group element
x](hyp:x), [some contraction sends P(f)ξ to P(Lₓ f)ξ for all f and ξ](goal). -/
lemma exists_translationOperator (hmul : ∀ f g, P (convolution μ f g) = P f * P g)
    (hnorm : ∀ f, ‖P f‖ ≤ ‖f‖)
    (hP : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure = ⊤) (x : G) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ 1 ∧ ∀ f ξ, T (P f ξ) = P (leftTranslation μ x f) ξ := by
  let T (U : Set G) : E →L[ℂ] E := P (leftTranslation μ x (approximateUnit μ U))
  have h1 (f : Lp ℂ 1 μ) (ξ : E) :
      Tendsto (fun U ↦ T U (P f ξ)) (unitFilter G) (𝓝 (P (leftTranslation μ x f) ξ)) := by
    have h2 := (((P.flip ξ) ∘L leftTranslation μ x).continuous.tendsto f).comp
      (tendsto_approximateUnit_convolution f)
    refine h2.congr fun U ↦ ?_
    change P (leftTranslation μ x (convolution μ (approximateUnit μ U) f)) ξ = _
    rw [leftTranslation_convolution, hmul]
    rfl
  have h2 (U : Set G) : ‖T U‖ ≤ 1 :=
    (hnorm _).trans ((isContractiveRepresentation_leftTranslation.norm_le x _).trans
      (norm_approximateUnit_le U))
  have h3 (ξ : E) (hξ : ξ ∈ ⨆ f, LinearMap.range (P f).toLinearMap) :
      ∃ η, Tendsto (fun U ↦ T U ξ) (unitFilter G) (𝓝 η) := by
    refine Submodule.iSup_induction _
      (motive := fun ξ ↦ ∃ η, Tendsto (fun U ↦ T U ξ) (unitFilter G) (𝓝 η)) hξ ?_ ?_ ?_
    · rintro f _ ⟨ξ, rfl⟩
      exact ⟨_, h1 f ξ⟩
    · exact ⟨0, by simp⟩
    · rintro ξ η ⟨ξ', h2⟩ ⟨η', h3⟩
      exact ⟨ξ' + η', (h2.add h3).congr fun U ↦ (map_add _ _ _).symm⟩
  obtain ⟨T₀, h4, h5⟩ := exists_strong_limit h2 hP h3
  exact ⟨T₀, h4, fun f ξ ↦ tendsto_nhds_unique (h5 _) (h1 f ξ)⟩

/-- [A nondegenerate representation P of the convolution algebra L¹(G)](hyp:hmul,hP) [that does not
increase norms](hyp:hnorm) [is the integrated form of a strongly continuous representation of G by
contractions](goal). -/
theorem exists_disintegration (hmul : ∀ f g, P (convolution μ f g) = P f * P g)
    (hnorm : ∀ f, ‖P f‖ ≤ ‖f‖)
    (hP : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure = ⊤) :
    ∃ (ρ : G → E →L[ℂ] E) (hρ : IsContractiveRepresentation ρ), hρ.integratedForm μ = P := by
  choose ρ h1 h2 using exists_translationOperator hmul hnorm hP
  have hL := isContractiveRepresentation_leftTranslation (G := G) (μ := μ)
  have hle (x : G) (ξ : E) : ‖ρ x ξ‖ ≤ ‖ξ‖ := by
    simpa using (ρ x).le_of_opNorm_le (h1 x) ξ
  have hc (ξ : E) (hξ : ξ ∈ ⨆ f, LinearMap.range (P f).toLinearMap) :
      Continuous fun x ↦ ρ x ξ := by
    refine Submodule.iSup_induction _ (motive := fun ξ ↦ Continuous fun x ↦ ρ x ξ) hξ ?_ ?_ ?_
    · rintro f _ ⟨ξ, rfl⟩
      change Continuous fun x ↦ ρ x (P f ξ)
      simp only [h2]
      exact (P.flip ξ).continuous.comp (hL.continuous f)
    · simpa using continuous_const
    · intro ξ η h3 h4
      exact (h3.add h4).congr fun x ↦ (map_add _ _ _).symm
  have hρ : IsContractiveRepresentation ρ := by
    refine ⟨?_, fun x y ↦ ?_, hle, fun ξ ↦ ?_⟩
    · refine ext_of_nondegenerate hP fun f ξ ↦ ?_
      rw [h2, hL.map_one]
      rfl
    · refine ext_of_nondegenerate hP fun f ξ ↦ ?_
      change _ = ρ x (ρ y (P f ξ))
      rw [h2, h2, h2, hL.map_mul]
      rfl
    · refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
      obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
      have hξ : ξ ∈ closure ((⨆ f, LinearMap.range (P f).toLinearMap : Submodule ℂ E) : Set E) := by
        rw [← Submodule.topologicalClosure_coe, hP]
        trivial
      obtain ⟨m, hm, hd⟩ := Metric.mem_closure_iff.mp hξ ε hε
      refine ⟨fun x ↦ ρ x m, hc m hm, fun x ↦ hu (lt_of_le_of_lt ?_ hd)⟩
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hle x _
  refine ⟨ρ, hρ, ?_⟩
  ext1 f
  refine ext_of_nondegenerate hP fun g ξ ↦ ?_
  have h3 : P f (P g ξ) = P.flip ξ (convolution μ f g) := by
    change _ = P (convolution μ f g) ξ
    rw [hmul]
    rfl
  rw [h3, convolution_apply, hρ.integratedForm_apply,
    ← (P.flip ξ).integral_comp_comm (hL.integrable_smul (L1.integrable_coeFn f) g)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change f y • ρ y (P g ξ) = P.flip ξ (f y • leftTranslation μ y g)
  rw [h2, map_smul]
  rfl

omit [CompleteSpace E] in
/-- [Two strongly continuous representations by contractions](hyp:hρ,hσ) [with the same integrated
form](hyp:h) [are equal](goal). -/
theorem IsContractiveRepresentation.ext_of_integratedForm [CompleteSpace E] {ρ σ : G → E →L[ℂ] E}
    (hρ : IsContractiveRepresentation ρ) (hσ : IsContractiveRepresentation σ)
    (h : hρ.integratedForm μ = hσ.integratedForm μ) : ρ = σ := by
  funext x
  refine ext_of_nondegenerate (hρ.nondegenerate (μ := μ)) fun f ξ ↦ ?_
  rw [← hρ.integratedForm_leftTranslation, h, hσ.integratedForm_leftTranslation]

end Disintegration

/-! ### Commutants and invariant subspaces -/

/-- [An operator between two strongly continuous representations by contractions](hyp:hρ,hσ)
[intertwines the operators of all group elements exactly when it intertwines all integrated
operators](goal). -/
theorem IsContractiveRepresentation.intertwines_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {ρ : G → E →L[ℂ] E} {σ : G → F →L[ℂ] F}
    (hρ : IsContractiveRepresentation ρ) (hσ : IsContractiveRepresentation σ) (T : E →L[ℂ] F) :
    (∀ x ξ, T (ρ x ξ) = σ x (T ξ)) ↔
      ∀ f ξ, T (hρ.integratedForm μ f ξ) = hσ.integratedForm μ f (T ξ) := by
  refine ⟨fun h f ξ ↦ ?_, fun h x ξ ↦ ?_⟩
  · rw [hρ.integratedForm_apply, hσ.integratedForm_apply,
      ← T.integral_comp_comm (hρ.integrable_smul (L1.integrable_coeFn f) ξ)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change T (f y • ρ y ξ) = f y • σ y (T ξ)
    rw [map_smul, h]
  · have h1 : T ∘L ρ x = σ x ∘L T := by
      refine ext_of_nondegenerate (hρ.nondegenerate (μ := μ)) fun f ξ ↦ ?_
      change T (ρ x _) = σ x (T _)
      rw [← hρ.integratedForm_leftTranslation, h, hσ.integratedForm_leftTranslation, ← h]
    exact congrArg (fun S : E →L[ℂ] F ↦ S ξ) h1

/-- [A closed subspace](hyp:hV) is [invariant under a strongly continuous representation by
contractions](hyp:hρ) [exactly when it is invariant under all integrated operators](goal). -/
theorem IsContractiveRepresentation.invariant_iff {ρ : G → E →L[ℂ] E}
    (hρ : IsContractiveRepresentation ρ) {V : Submodule ℂ E} (hV : IsClosed (V : Set E)) :
    (∀ x, ∀ ξ ∈ V, ρ x ξ ∈ V) ↔ ∀ f, ∀ ξ ∈ V, hρ.integratedForm μ f ξ ∈ V := by
  refine ⟨fun h f ξ hξ ↦ ?_, fun h x ξ hξ ↦ ?_⟩
  · have : CompleteSpace V := hV.completeSpace_coe
    let σ (x : G) : V →L[ℂ] V := ((ρ x) ∘L V.subtypeL).codRestrict V fun ξ ↦ h x ξ ξ.2
    have hσ : IsContractiveRepresentation σ := by
      refine ⟨?_, fun x y ↦ ?_, fun x ξ ↦ hρ.norm_le x ξ, fun ξ ↦ ?_⟩
      · ext ξ
        exact congrArg (fun S : E →L[ℂ] E ↦ S ξ) hρ.map_one
      · ext ξ
        exact congrArg (fun S : E →L[ℂ] E ↦ S ξ) (hρ.map_mul x y)
      · exact (hρ.continuous ξ).subtype_mk _
    have h1 := (hσ.intertwines_iff (μ := μ) hρ V.subtypeL).mp (fun _ _ ↦ rfl) f ⟨ξ, hξ⟩
    change hρ.integratedForm μ f (V.subtypeL ⟨ξ, hξ⟩) ∈ V
    rw [← h1]
    exact Subtype.mem _
  · refine hV.mem_of_tendsto ((ρ x).continuous.tendsto ξ |>.comp
      (hρ.tendsto_approximateUnit (μ := μ) ξ)) (.of_forall fun U ↦ ?_)
    change ρ x (hρ.integratedForm μ _ ξ) ∈ (V : Set E)
    rw [← hρ.integratedForm_leftTranslation]
    exact h _ ξ hξ

end Papers.PedersenFellMooreRanks.HaarConvolution
