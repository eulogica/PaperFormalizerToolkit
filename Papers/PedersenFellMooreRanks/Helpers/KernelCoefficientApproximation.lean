module
public import Papers.PedersenFellMooreRanks.Helpers.VectorFunctionalApproximation
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarAnalyticClaims

/-!
# Coefficients and weak containment for locally compact groups

Let π be a unitary representation of a locally compact group G and let (σᵢ) be a family of unitary
representations. The kernel of π on the full group C*-algebra contains the intersection of the
kernels of the σᵢ exactly when every diagonal coefficient of π is, uniformly on compact sets, a
limit of finite sums of diagonal coefficients of the σᵢ (Dixmier, C*-algebras, 3.4.4 and 18.1.4).
The passage from weak* approximation on the C*-algebra to uniform approximation on compact sets of G
is Raikov's argument: a vector is moved little by a suitable approximate unit u of L¹(G), and the
translates of u by the elements of a compact set form a compact set.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Measure Set Filter Topology
open scoped InnerProductSpace CStarAlgebra

namespace CoefficientApproximation

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The [canonical map from L¹(G) to the full group C*-algebra](goal), as a linear map. -/
noncomputable def canonical : HaarL1 G →ₗ[ℂ] FullGroupCStarAlgebra G :=
  { toFun := fun f ↦ fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)
    map_add' := fun f g ↦ by simp only [map_add]
    map_smul' := fun c f ↦ by simp only [map_smul, RingHom.id_apply] }

/-- [The canonical map from L¹(G) to the full group C*-algebra does not increase norms](goal). -/
lemma norm_canonical_le (f : HaarL1 G) : ‖canonical G f‖ ≤ ‖f‖ :=
  norm_fullGroupCStarCompletionMap_le G f

/-- [The canonical map from L¹(G) to the full group C*-algebra is continuous](goal). -/
lemma continuous_canonical : Continuous (canonical G) :=
  AddMonoidHomClass.continuous_of_bound (canonical G) 1 fun f ↦ by
    rw [one_mul]
    exact norm_canonical_le G f

variable {G} (σ : StronglyContinuousUnitaryRepresentation.{u, v} G)

/-- [The integrated form of σ at the translate by g of an integrable function f is σ(g) times the
integrated form at f](goal). -/
lemma integratedForm_canonical_translate (g : G) (f : HaarL1 G) (η : σ.H) :
    integratedForm G σ (canonical G (HaarConvolution.leftTranslation haar g f)) η =
      σ.op g (integratedForm G σ (canonical G f) η) := by
  have h1 (f : HaarL1 G) : integratedForm G σ (canonical G f) =
      σ.isContractiveRepresentation.integratedForm _ f := integratedForm_canonical G σ f
  rw [h1, h1]
  exact σ.isContractiveRepresentation.integratedForm_leftTranslation g f η

/-- [The integrated form at an integrable function f has diagonal coefficients
∫ f(x) ⟨η, σ(x)η⟩ dx](goal). -/
lemma inner_integratedForm_canonical (f : HaarL1 G) (η : σ.H) :
    ⟪η, integratedForm G σ (canonical G f) η⟫_ℂ = ∫ x, f x * ⟪η, σ.op x η⟫_ℂ ∂haar := by
  have h1 : integratedForm G σ (canonical G f) =
      σ.isContractiveRepresentation.integratedForm _ f := integratedForm_canonical G σ f
  rw [h1, σ.isContractiveRepresentation.integratedForm_apply]
  refine ((innerSL ℂ η).integral_comp_comm (σ.isContractiveRepresentation.integrable_smul
    (L1.integrable_coeFn f) η)).symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  change ⟪η, f x • σ.op x η⟫_ℂ = _
  rw [inner_smul_right]

/-- [The coefficient of a vector η at g differs from the value of its vector functional at the
translate by g of an integrable function f by at most ‖η‖ times the distance from η to its image
under f](goal). -/
lemma norm_coefficient_sub_le (g : G) (f : HaarL1 G) (η : σ.H) :
    ‖⟪η, σ.op g η⟫_ℂ -
      ⟪η, integratedForm G σ (canonical G (HaarConvolution.leftTranslation haar g f)) η⟫_ℂ‖ ≤
        ‖η‖ * ‖η - integratedForm G σ (canonical G f) η‖ := by
  rw [integratedForm_canonical_translate, ← inner_sub_right, ← map_sub]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [σ.norm_op])

/-- [The square of the distance from a vector to its image under an element b of a C*-algebra is
given by the vector functional at b and at b*b](goal). -/
lemma norm_sub_sq_eq {A : Type u} [NonUnitalCStarAlgebra A] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : A) (η : K) :
    ‖η - ρ b η‖ ^ 2 = ‖η‖ ^ 2 - 2 * (⟪η, ρ b η⟫_ℂ).re + (⟪η, ρ (star b * b) η⟫_ℂ).re := by
  have h1 : ⟪η, ρ (star b * b) η⟫_ℂ = ((‖ρ b η‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, Complex.ofReal_re]
  exact norm_sub_sq (𝕜 := ℂ) η (ρ b η)

/-- [A vector functional has norm at most the square of the norm of the vector](goal). -/
lemma norm_vectorFunctional_le {A : Type u} [NonUnitalCStarAlgebra A] {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (b : A) (η : K) : ‖⟪η, ρ b η⟫_ℂ‖ ≤ ‖η‖ ^ 2 * ‖b‖ := by
  calc ‖⟪η, ρ b η⟫_ℂ‖ ≤ ‖η‖ * ‖ρ b η‖ := norm_inner_le_norm _ _
    _ ≤ ‖η‖ * (‖b‖ * ‖η‖) := by
      refine mul_le_mul_of_nonneg_left (((ρ b).le_opNorm η).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le ρ b) (norm_nonneg _)
    _ = ‖η‖ ^ 2 * ‖b‖ := by ring

variable {I : Type w} (τ : I → StronglyContinuousUnitaryRepresentation.{u, v} G)

/-- [A finite sum of vector functionals of total mass at most m](hyp:hm) [is bounded by m](goal). -/
lemma norm_sum_vectorFunctional_le {n : ℕ} {i : Fin n → I} (η : ∀ j, (τ (i j)).H) {m : ℝ}
    (hm : ∑ j, ‖η j‖ ^ 2 ≤ m) (b : FullGroupCStarAlgebra G) :
    ‖∑ j, ⟪η j, integratedForm G (τ (i j)) b (η j)⟫_ℂ‖ ≤ m * ‖b‖ :=
  calc _ ≤ ∑ j, ‖η j‖ ^ 2 * ‖b‖ := norm_sum_le_of_le _ fun _ _ ↦ norm_vectorFunctional_le _ b _
    _ = (∑ j, ‖η j‖ ^ 2) * ‖b‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ m * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)

/-- [For a finite sum of coefficients](hyp:η), [its distance at g from the sum of the vector
functionals at the translate of f by g satisfies the Cauchy-Schwarz bound](goal). -/
lemma norm_sum_coefficient_sub_sq_le {n : ℕ} {i : Fin n → I} (η : ∀ j, (τ (i j)).H) (g : G)
    (f : HaarL1 G) :
    ‖∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ - ∑ j, ⟪η j, integratedForm G (τ (i j))
      (canonical G (HaarConvolution.leftTranslation haar g f)) (η j)⟫_ℂ‖ ^ 2 ≤
        (∑ j, ‖η j‖ ^ 2) * ∑ j, ‖η j - integratedForm G (τ (i j)) (canonical G f) (η j)‖ ^ 2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖η j‖)
    fun j ↦ ‖η j - integratedForm G (τ (i j)) (canonical G f) (η j)‖)
  rw [← Finset.sum_sub_distrib]
  gcongr
  exact norm_sum_le_of_le _ fun j _ ↦ norm_coefficient_sub_le _ g f _

variable {τ}

/-- Raikov's argument. [If the kernel of π contains the intersection of the kernels of the
τᵢ](hyp:hker), then [the coefficient of a unit vector](hyp:hξ) [is approximated uniformly on a
compact set](hyp:hQ,hε) [by finite sums of coefficients of the τᵢ](goal). -/
theorem exists_approximation_of_norm_one (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (hker : ∀ a, (∀ i, integratedForm G (τ i) a = 0) → integratedForm G π a = 0)
    {ξ : π.H} (hξ : ‖ξ‖ = 1) {Q : Set G} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → I) (η : ∀ j, (τ (i j)).H), ∀ g ∈ Q,
      ‖⟪ξ, π.op g ξ⟫_ℂ - ∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ‖ < ε := by
  classical
  let δ : ℝ := ε / 7
  have hδ : 0 < δ := by positivity
  obtain ⟨f, hf⟩ : ∃ f : HaarL1 G, ‖ξ - integratedForm G π (canonical G f) ξ‖ < δ := by
    have h1 := π.isContractiveRepresentation.tendsto_approximateUnit (μ := haar) ξ
    obtain ⟨U, hU⟩ := (Metric.tendsto_nhds.mp h1 δ hδ).exists
    refine ⟨HaarConvolution.approximateUnit haar U, ?_⟩
    have h2 : integratedForm G π (canonical G (HaarConvolution.approximateUnit haar U)) =
      π.isContractiveRepresentation.integratedForm _ _ := integratedForm_canonical G π _
    rw [h2, ← dist_eq_norm, dist_comm]
    exact hU
  let c (g : G) : FullGroupCStarAlgebra G :=
    canonical G (HaarConvolution.leftTranslation haar g f)
  have hc : Continuous c := (continuous_canonical G).comp
    (HaarConvolution.isContractiveRepresentation_leftTranslation.continuous f)
  obtain ⟨t, -, ht, hcov⟩ := (hQ.image hc).finite_cover_balls hδ
  let b := canonical G f
  obtain ⟨n, i, η, hm, hη⟩ := exists_sum_vectorFunctionals (fun i ↦ integratedForm G (τ i))
    (integratedForm G π) hker hξ.le (insert b (insert (star b * b) ht.toFinset))
    (ε := min δ (δ ^ 2)) (by positivity)
  refine ⟨n, i, η, fun g hg ↦ ?_⟩
  let F (a : FullGroupCStarAlgebra G) : ℂ := ∑ j, ⟪η j, integratedForm G (τ (i j)) a (η j)⟫_ℂ
  let ω (a : FullGroupCStarAlgebra G) : ℂ := ⟪ξ, integratedForm G π a ξ⟫_ℂ
  have hF (a a') : F (a - a') = F a - F a' := by
    simp only [F, map_sub, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  have hω (a a') : ω (a - a') = ω a - ω a' := by
    simp only [ω, map_sub, sub_apply, inner_sub_right]
  have h1 : ‖⟪ξ, π.op g ξ⟫_ℂ - ω (c g)‖ ≤ δ := by
    refine (norm_coefficient_sub_le π g f ξ).trans ?_
    rw [hξ, one_mul]
    exact hf.le
  have h2 : ‖ω (c g) - F (c g)‖ ≤ 3 * δ := by
    obtain ⟨a, ha, hag⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem c hg))
    rw [mem_ball_iff_norm] at hag
    have h3 : ‖ω a - F a‖ ≤ δ :=
      (hη a (by simp [ha])).le.trans (min_le_left _ _)
    have h4 : ‖ω (c g - a)‖ ≤ δ := by
      refine (norm_vectorFunctional_le _ _ _).trans ?_
      rw [hξ, one_pow, one_mul]
      exact hag.le
    have h5 : ‖F (c g - a)‖ ≤ δ := by
      refine (norm_sum_vectorFunctional_le τ η hm _).trans ?_
      rw [one_mul]
      exact hag.le
    have h6 : ω (c g) - F (c g) = ω (c g - a) + (ω a - F a) - F (c g - a) := by
      rw [hF, hω]
      ring
    rw [h6]
    calc _ ≤ ‖ω (c g - a)‖ + ‖ω a - F a‖ + ‖F (c g - a)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 3 * δ := by linarith
  have h7 : ‖∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ - F (c g)‖ ≤ 2 * δ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    refine (norm_sum_coefficient_sub_sq_le τ η g f).trans ?_
    have h8 : ∑ j, ‖η j - integratedForm G (τ (i j)) (canonical G f) (η j)‖ ^ 2 =
        ∑ j, ‖η j‖ ^ 2 - 2 * (F b).re + (F (star b * b)).re := by
      simp only [F, norm_sub_sq_eq, Complex.re_sum, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.mul_sum, b]
    have h9 : ‖ω b - F b‖ ≤ δ ^ 2 := (hη b (by simp)).le.trans (min_le_right _ _)
    have h10 : ‖ω (star b * b) - F (star b * b)‖ ≤ δ ^ 2 :=
      (hη _ (by simp)).le.trans (min_le_right _ _)
    have h11 : ‖ξ - integratedForm G π b ξ‖ ^ 2 ≤ δ ^ 2 := by gcongr
    rw [norm_sub_sq_eq, hξ] at h11
    have h12 := (Complex.abs_re_le_norm _).trans h9
    have h13 := (Complex.abs_re_le_norm _).trans h10
    rw [Complex.sub_re, abs_le] at h12 h13
    have h14 : ∑ j, ‖η j - integratedForm G (τ (i j)) (canonical G f) (η j)‖ ^ 2 ≤ 4 * δ ^ 2 := by
      rw [h8]
      change 1 ^ 2 - 2 * (ω b).re + (ω (star b * b)).re ≤ δ ^ 2 at h11
      linarith [h12.1, h12.2, h13.1, h13.2]
    calc _ ≤ 1 * (4 * δ ^ 2) := mul_le_mul hm h14 (Finset.sum_nonneg fun _ _ ↦ by positivity)
          zero_le_one
      _ = (2 * δ) ^ 2 := by ring
  have h15 : ⟪ξ, π.op g ξ⟫_ℂ - ∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ =
      (⟪ξ, π.op g ξ⟫_ℂ - ω (c g)) + (ω (c g) - F (c g)) -
        (∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ - F (c g)) := by ring
  rw [h15]
  calc _ ≤ ‖⟪ξ, π.op g ξ⟫_ℂ - ω (c g)‖ + ‖ω (c g) - F (c g)‖ +
        ‖∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ - F (c g)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 6 * δ := by linarith
    _ < ε := by simp only [δ]; linarith

/-- [If the kernel of π contains the intersection of the kernels of the τᵢ](hyp:hker), then [every
diagonal coefficient of π is approximated uniformly on a compact set](hyp:hQ,hε) [by finite sums of
diagonal coefficients of the τᵢ](goal). -/
theorem exists_approximation (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (hker : ∀ a, (∀ i, integratedForm G (τ i) a = 0) → integratedForm G π a = 0)
    (ξ : π.H) {Q : Set G} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → I) (η : ∀ j, (τ (i j)).H), ∀ g ∈ Q,
      ‖⟪ξ, π.op g ξ⟫_ℂ - ∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ‖ < ε := by
  by_cases hξ : ξ = 0
  · exact ⟨0, Fin.elim0, fun j ↦ j.elim0, fun g _ ↦ by simpa [hξ] using hε⟩
  have h1 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let ζ : π.H := (‖ξ‖ : ℂ)⁻¹ • ξ
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1.ne']
  have h2 : ξ = (‖ξ‖ : ℂ) • ζ := by
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h1.ne'), one_smul]
  obtain ⟨n, i, η, hη⟩ := exists_approximation_of_norm_one π hker hζ hQ
    (ε := ε / ‖ξ‖ ^ 2) (by positivity)
  refine ⟨n, i, fun j ↦ (‖ξ‖ : ℂ) • η j, fun g hg ↦ ?_⟩
  have h3 {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T : K →L[ℂ] K) (v : K) :
      ⟪(‖ξ‖ : ℂ) • v, T ((‖ξ‖ : ℂ) • v)⟫_ℂ = (‖ξ‖ : ℂ) ^ 2 * ⟪v, T v⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  have h4 : ⟪ξ, π.op g ξ⟫_ℂ = (‖ξ‖ : ℂ) ^ 2 * ⟪ζ, π.op g ζ⟫_ℂ := by
    rw [← h3, ← h2]
  simp only [h3]
  rw [h4, ← Finset.mul_sum, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, norm_norm]
  calc ‖ξ‖ ^ 2 * _ < ‖ξ‖ ^ 2 * (ε / ‖ξ‖ ^ 2) :=
        mul_lt_mul_of_pos_left (hη g hg) (by positivity)
    _ = ε := by field_simp

/-- [An integrable function on a locally compact group](hyp:hf) [is approximated in L¹ by
integrable functions vanishing outside compact sets](goal), to any [positive error](hyp:hδ). No
normality of the group is used. -/
lemma exists_integrable_isCompact {f : G → ℂ} (hf : Integrable f (haar : Measure G)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (φ : G → ℂ) (Q : Set G), Integrable φ (haar : Measure G) ∧ IsCompact Q ∧
      (∀ x ∉ Q, φ x = 0) ∧ ∫ x, ‖f x - φ x‖ ∂haar ≤ δ := by
  let P (φ : G → ℂ) : Prop := Integrable φ (haar : Measure G) ∧
    ∃ Q : Set G, IsCompact Q ∧ ∀ x ∉ Q, φ x = 0
  have hP1 (c : ℂ) ⦃s : Set G⦄ (hs : MeasurableSet s) (hμs : (haar : Measure G) s < ⊤) {ε : ENNReal}
      (hε : ε ≠ 0) :
      ∃ φ : G → ℂ, eLpNorm (φ - s.indicator fun _ ↦ c) 1 (haar : Measure G) ≤ ε ∧ P φ := by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc], integrable_zero _ _ _, ∅, isCompact_empty, fun _ _ ↦ rfl⟩
    have hc' : ‖c‖ₑ ≠ 0 := by simpa using hc
    obtain ⟨K, hKs, hK, hμK⟩ := hs.exists_isCompact_sdiff_lt hμs.ne (ε := ε / ‖c‖ₑ)
      (ENNReal.div_ne_zero.mpr ⟨hε, enorm_ne_top⟩)
    refine ⟨K.indicator fun _ ↦ c, ?_, ?_, K, hK, fun x hx ↦ indicator_of_notMem hx _⟩
    · have h1 : (K.indicator fun _ ↦ c) - (s.indicator fun _ ↦ c) =
          -((s \ K).indicator fun _ ↦ c) := by
        rw [indicator_sdiff hKs]
        abel
      rw [h1, eLpNorm_neg, eLpNorm_indicator_const (hs.diff hK.measurableSet) one_ne_zero
        ENNReal.one_ne_top, ENNReal.toReal_one, div_one, ENNReal.rpow_one, mul_comm]
      exact (ENNReal.mul_lt_of_lt_div hμK).le
    · exact (integrable_indicator_iff hK.measurableSet).mpr
        (integrableOn_const hK.measure_lt_top.ne)
  have hP2 (φ ψ : G → ℂ) : P φ → P ψ → P (φ + ψ) := by
    rintro ⟨h1, Q, hQ, h2⟩ ⟨h3, R, hR, h4⟩
    refine ⟨h1.add h3, Q ∪ R, hQ.union hR, fun x hx ↦ ?_⟩
    rw [Pi.add_apply, h2 x fun h ↦ hx (.inl h), h4 x fun h ↦ hx (.inr h), add_zero]
  obtain ⟨φ, h1, h2, Q, hQ, h3⟩ := (memLp_one_iff_integrable.mpr hf).induction_dense
    ENNReal.one_ne_top P hP1 hP2 (fun φ h ↦ h.1.aestronglyMeasurable)
      (ε := ENNReal.ofReal δ) (by simpa using hδ)
  refine ⟨φ, Q, h2, hQ, h3, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm] at h1
  refine (integral_norm_eq_lintegral_enorm (hf.sub h2).aestronglyMeasurable).trans_le ?_
  exact ENNReal.toReal_le_of_le_ofReal hδ.le h1

/-- [The canonical image of a compactly supported integrable function is close to a given element of
the full group C*-algebra](goal), to any [positive error](hyp:hδ). -/
lemma exists_hasCompactSupport_canonical (a : FullGroupCStarAlgebra G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : HaarL1 G) (Q : Set G), IsCompact Q ∧ (∀ᵐ x ∂haar, x ∉ Q → f x = 0) ∧
      ‖a - canonical G f‖ ≤ δ := by
  obtain ⟨h, hh⟩ := (fullGroupCStarL1_denseRange G).exists_dist_lt a (half_pos hδ)
  obtain ⟨φ, Q, hφ4, hQ, hφ1, hφ2⟩ :=
    exists_integrable_isCompact (L1.integrable_coeFn h) (half_pos hδ)
  refine ⟨hφ4.toL1 φ, Q, hQ, ?_, ?_⟩
  · filter_upwards [hφ4.coeFn_toL1] with x hx hxQ
    rw [hx]
    exact hφ1 x hxQ
  · have h1 : ‖h - hφ4.toL1 φ‖ ≤ δ / 2 := by
      rw [L1.norm_eq_integral_norm]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) hφ2
      filter_upwards [Lp.coeFn_sub h (hφ4.toL1 φ), hφ4.coeFn_toL1] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have h2 : a - canonical G (hφ4.toL1 φ) =
        (a - canonical G h) + canonical G (h - hφ4.toL1 φ) := by
      rw [map_sub]
      abel
    rw [h2]
    calc _ ≤ ‖a - canonical G h‖ + ‖canonical G (h - hφ4.toL1 φ)‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add ((dist_eq_norm a _).symm.trans_le hh.le)
          ((norm_canonical_le G _).trans h1)
      _ = δ := add_halves δ

/-- [If every diagonal coefficient of π is approximated uniformly on compact sets by finite sums of
diagonal coefficients of the τᵢ](hyp:happ), then [π annihilates every element of the full group
C*-algebra annihilated by all the τᵢ](hyp:ha) [as well](goal). -/
theorem integratedForm_eq_zero_of_approximation
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (happ : ∀ (ξ : π.H) (Q : Set G), IsCompact Q → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (i : Fin n → I) (η : ∀ j, (τ (i j)).H), ∀ g ∈ Q,
        ‖⟪ξ, π.op g ξ⟫_ℂ - ∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ‖ < ε)
    {a : FullGroupCStarAlgebra G} (ha : ∀ i, integratedForm G (τ i) a = 0) :
    integratedForm G π a = 0 := by
  ext ξ
  rw [zero_apply, ← norm_eq_zero, ← sq_eq_zero_iff]
  let c := star a * a
  have hc (i : I) : integratedForm G (τ i) c = 0 := by rw [map_mul, ha, mul_zero]
  have h1 : ⟪ξ, integratedForm G π c ξ⟫_ℂ = ((‖integratedForm G π a ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ‖⟪ξ, integratedForm G π c ξ⟫_ℂ‖ = ‖integratedForm G π a ξ‖ ^ 2 := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← h2]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  let m : ℝ := 2 * ‖ξ‖ ^ 2 + 2
  let δ : ℝ := min 1 (ε / m)
  have hm : 0 < m := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨f, Q, hQ, hfQ, hf⟩ := exists_hasCompactSupport_canonical c hδ
  have h3 : 0 < δ / (1 + ‖f‖) := by positivity
  obtain ⟨n, i, η, hη⟩ := happ ξ (insert 1 Q) (hQ.insert 1) _ h3
  have h10 : δ / (1 + ‖f‖) ≤ 1 := (div_le_self hδ.le (by linarith [norm_nonneg f])).trans
    (min_le_left _ _)
  have h4 : ∑ j, ‖η j‖ ^ 2 ≤ ‖ξ‖ ^ 2 + 1 := by
    have h11 := hη 1 (mem_insert _ _)
    simp only [π.map_one, StronglyContinuousUnitaryRepresentation.map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K] at h11
    have h12 : ((‖ξ‖ : ℂ) ^ 2 - ∑ j, (‖η j‖ : ℂ) ^ 2) =
        ((‖ξ‖ ^ 2 - ∑ j, ‖η j‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have h13 := (h11.trans_le h10).le
    erw [h12] at h13
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h13
    linarith [h13.1]
  let F (a : FullGroupCStarAlgebra G) : ℂ := ∑ j, ⟪η j, integratedForm G (τ (i j)) a (η j)⟫_ℂ
  have hF (a a') : F (a - a') = F a - F a' := by
    simp only [F, map_sub, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  have h5 : F c = 0 := by simp [F, hc]
  have h6 : ‖⟪ξ, integratedForm G π (canonical G f) ξ⟫_ℂ - F (canonical G f)‖ ≤ δ := by
    have h11 (σ : StronglyContinuousUnitaryRepresentation.{u, v} G) (v : σ.H) :
        Integrable (fun x ↦ f x * ⟪v, σ.op x v⟫_ℂ) (haar : Measure G) := by
      have h12 := (innerSL ℂ v).integrable_comp
        (σ.isContractiveRepresentation.integrable_smul (L1.integrable_coeFn f) v)
      refine h12.congr (.of_forall fun x ↦ ?_)
      change ⟪v, f x • σ.op x v⟫_ℂ = _
      rw [inner_smul_right]
    simp only [F, inner_integratedForm_canonical]
    rw [← integral_finsetSum _ fun j _ ↦ h11 _ _,
      ← integral_sub (h11 _ _) (integrable_finsetSum _ fun j _ ↦ h11 _ _)]
    calc _ ≤ ∫ x, ‖f x‖ * (δ / (1 + ‖f‖)) ∂haar := by
          refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _) ?_
          filter_upwards [hfQ] with x hx
          rw [← Finset.mul_sum, ← mul_sub, norm_mul]
          by_cases hxQ : x ∈ Q
          · exact mul_le_mul_of_nonneg_left (hη x (mem_insert_of_mem _ hxQ)).le (norm_nonneg _)
          · rw [hx hxQ, norm_zero, zero_mul, zero_mul]
      _ = ‖f‖ * (δ / (1 + ‖f‖)) := by rw [integral_mul_const, ← L1.norm_eq_integral_norm]
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg f]
  have h7 : ⟪ξ, integratedForm G π c ξ⟫_ℂ =
      ⟪ξ, integratedForm G π (c - canonical G f) ξ⟫_ℂ +
        (⟪ξ, integratedForm G π (canonical G f) ξ⟫_ℂ - F (canonical G f)) -
          F (c - canonical G f) := by
    rw [hF, h5, map_sub, sub_apply, inner_sub_right]
    ring
  have h8 : ‖⟪ξ, integratedForm G π (c - canonical G f) ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 * δ :=
    (norm_vectorFunctional_le _ _ _).trans (by gcongr)
  have h9 : ‖F (c - canonical G f)‖ ≤ (‖ξ‖ ^ 2 + 1) * δ :=
    (norm_sum_vectorFunctional_le τ η h4 _).trans (by gcongr)
  rw [h7, zero_add]
  calc _ ≤ ‖ξ‖ ^ 2 * δ + δ + (‖ξ‖ ^ 2 + 1) * δ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h8 h6)) h9)
    _ = m * δ := by ring
    _ ≤ m * (ε / m) := mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
    _ = ε := mul_div_cancel₀ _ hm.ne'

/-- [The kernel of π on the full group C*-algebra contains the intersection of the kernels of the
τᵢ if and only if every diagonal coefficient of π is approximated uniformly on compact sets by
finite sums of diagonal coefficients of the τᵢ](goal) (Dixmier 1977, 3.4.4 and 18.1.4). -/
theorem kernel_le_iff_approximation (τ : I → StronglyContinuousUnitaryRepresentation.{u, v} G)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) :
    (∀ a, (∀ i, integratedForm G (τ i) a = 0) → integratedForm G π a = 0) ↔
      ∀ (ξ : π.H) (Q : Set G), IsCompact Q → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (i : Fin n → I) (η : ∀ j, (τ (i j)).H), ∀ g ∈ Q,
          ‖⟪ξ, π.op g ξ⟫_ℂ - ∑ j, ⟪η j, (τ (i j)).op g (η j)⟫_ℂ‖ < ε :=
  ⟨fun h ξ _ hQ _ hε ↦ exists_approximation π h ξ hQ hε,
    fun h _ ha ↦ integratedForm_eq_zero_of_approximation π h ha⟩

end CoefficientApproximation

end Papers.PedersenFellMooreRanks
