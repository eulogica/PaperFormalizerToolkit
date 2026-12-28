module
public import Papers.PedersenFellMooreRanks.Helpers.HaarDisintegration
public import Papers.PedersenFellMooreRanks.Helpers.HaarUniversalCStarCompletion
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarStateGNS

/-!
# Unitary representations from representations of the Haar L1 algebra

Every nondegenerate *-representation of the Haar L1 algebra on a Hilbert space is the integrated
form of a unique strongly continuous unitary representation of the group. Consequently the universal
seminorm of an integrable function dominates its norm under every bounded *-homomorphism to a
C*-algebra.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped InnerProductSpace CStarAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

local notation "haarG" => (Measure.haar (G := G))

/-- For [a *-homomorphism from a C*-algebra to the bounded operators of a Hilbert space](hyp:φ) and
[a vector](hyp:ξ), [the orbit map a ↦ φ(a)ξ is continuous](goal). -/
theorem continuous_starHom_apply {A : Type v} [NonUnitalCStarAlgebra A] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Continuous fun a ↦ φ a ξ :=
  (ContinuousLinearMap.apply ℂ H ξ).continuous.comp (map_continuous φ)

/-- [Two Haar group algebra packages have the same convolution](goal), since both are given by the
convolution integral. -/
theorem HaarL1GroupAlgebraData.convolution_eq (L1 : HaarL1GroupAlgebraData G) (f g : HaarL1 G) :
    L1.convolution f g = HaarConvolution.convolution haarG f g := by
  refine Lp.ext ?_
  let own (f : HaarL1 G) : HaarL1Representative G f := ⟨f, .rfl, Lp.aestronglyMeasurable f⟩
  filter_upwards [L1.convolution_formula f g (own f) (own g),
    HaarConvolution.convolution_ae (own f).ae_eq.symm (own g).ae_eq.symm] with x h1 h2
  exact h1.trans h2.symm

/-- [The involution of a Haar group algebra package is x ↦ m(x) conj f(x⁻¹)](goal), where m is the
modular character. -/
theorem HaarL1GroupAlgebraData.involution_eq (L1 : HaarL1GroupAlgebraData G) (f : HaarL1 G) :
    L1.involution f = HaarConvolution.involution haarG f := by
  refine Lp.ext ?_
  let own (f : HaarL1 G) : HaarL1Representative G f := ⟨f, .rfl, Lp.aestronglyMeasurable f⟩
  filter_upwards [L1.involution_formula f (own f),
    HaarConvolution.involution_ae (own f).ae_eq.symm] with x h1 h2
  exact h1.trans h2.symm

/-- [The integrated operator of f in a unitary representation is the operator
ξ ↦ ∫ f(y) π(y)ξ dy](goal). -/
theorem integratedL1FormFor_eq (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) :
    integratedL1FormFor G L1 π = π.isContractiveRepresentation.integratedForm haarG := by
  ext f ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  have h1 := (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).coefficient_formula f
    ⟨f, .rfl, Lp.aestronglyMeasurable f⟩ ξ η
  refine h1.trans ?_
  rw [HaarConvolution.IsContractiveRepresentation.integratedForm_apply,
    ← integral_inner (π.isContractiveRepresentation.integrable_smul
      (MeasureTheory.L1.integrable_coeFn f) ξ)]
  exact integral_congr_ae (.of_forall fun y ↦ (inner_smul_right _ _ _).symm)

/-- For [a strongly continuous representation of a group by contractions of a Hilbert
space](hyp:hρ), the [associated unitary representation](goal) has the same operators: a contraction
with contractive inverse is unitary. -/
noncomputable def unitaryOfContractive {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : G → H →L[ℂ] H}
    (hρ : HaarConvolution.IsContractiveRepresentation ρ) :
    StronglyContinuousUnitaryRepresentation.{u, v} G where
  H := H
  op := ρ
  map_one := hρ.map_one
  map_mul := hρ.map_mul
  isUnitary := by
    have h1 (x : G) : star (ρ x) * ρ x = 1 := by
      have h2 (ξ : H) : ‖ρ x ξ‖ = ‖ξ‖ := by
        refine le_antisymm (hρ.norm_le x ξ) ?_
        have h3 := hρ.norm_le x⁻¹ (ρ x ξ)
        rwa [← mul_apply_eq_comp, ← hρ.map_mul, inv_mul_cancel, hρ.map_one, one_apply_eq_self] at h3
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp h2
    have h4 (x : G) : star (ρ x) = ρ x⁻¹ := by
      have h5 : ρ x * ρ x⁻¹ = 1 := by rw [← hρ.map_mul, mul_inv_cancel, hρ.map_one]
      calc star (ρ x) = star (ρ x) * (ρ x * ρ x⁻¹) := by rw [h5, mul_one]
        _ = ρ x⁻¹ := by rw [← mul_assoc, h1, one_mul]
    exact fun x ↦ ⟨h1 x, by rw [h4, ← hρ.map_mul, mul_inv_cancel, hρ.map_one]⟩
  stronglyContinuous := hρ.continuous

/-- [A nondegenerate map P from the Haar L1 algebra to the bounded operators of a Hilbert
space](hyp:hP) [that is multiplicative](hyp:hmul) and [does not increase norms](hyp:hnorm) [is the
integrated form of a strongly continuous representation of the group by contractions](goal). -/
theorem exists_contractive_of_nondegenerate (L1 : HaarL1GroupAlgebraData G) {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : HaarL1 G →L[ℂ] (H →L[ℂ] H)} (hmul : ∀ f g, P (L1.convolution f g) = P f * P g)
    (hnorm : ∀ f, ‖P f‖ ≤ ‖f‖)
    (hP : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure = ⊤) :
    ∃ (ρ : G → H →L[ℂ] H) (hρ : HaarConvolution.IsContractiveRepresentation ρ),
      hρ.integratedForm haarG = P :=
  HaarConvolution.exists_disintegration (fun f g ↦ by rw [← L1.convolution_eq, hmul]) hnorm hP

/-- Let [P be a *-representation of the Haar L1 algebra on a Hilbert space](hyp:hmul,hstar) [that
does not increase norms](hyp:hnorm). Then [for some strongly continuous unitary representation π of
the group, on a Hilbert space in the same universe, the norm of P(f) is at most that of π(f) for
every integrable f](goal). The representation P may be degenerate. -/
theorem exists_unitary_dominating (L1 : HaarL1GroupAlgebraData G) {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : HaarL1 G →L[ℂ] (H →L[ℂ] H)} (hmul : ∀ f g, P (L1.convolution f g) = P f * P g)
    (hstar : ∀ f, P (L1.involution f) = star (P f)) (hnorm : ∀ f, ‖P f‖ ≤ ‖f‖) :
    ∃ π : StronglyContinuousUnitaryRepresentation.{u, v} G,
      ∀ f, ‖P f‖ ≤ ‖integratedL1FormFor G L1 π f‖ := by
  let M : Submodule ℂ H := ⨆ f, LinearMap.range (P f).toLinearMap
  let K : Submodule ℂ H := M.topologicalClosure
  have hK : IsClosed (K : Set H) := M.isClosed_topologicalClosure
  have : CompleteSpace K := hK.completeSpace_coe
  have hmem (f : HaarL1 G) (ξ : H) : P f ξ ∈ K :=
    M.le_topologicalClosure (Submodule.mem_iSup_of_mem f ⟨ξ, rfl⟩)
  have hle (f : HaarL1 G) (ξ : H) : ‖P f ξ‖ ≤ ‖f‖ * ‖ξ‖ := (P f).le_of_opNorm_le (hnorm f) ξ
  let Q : HaarL1 G →L[ℂ] (K →L[ℂ] K) := LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun ξ ↦ ⟨P f ξ, hmem f ξ⟩
          map_add' := fun ξ η ↦ Subtype.ext (map_add (P f) (ξ : H) η)
          map_smul' := fun c ξ ↦ Subtype.ext (map_smul (P f) c (ξ : H)) }
      map_add' := fun f g ↦ by
        ext ξ
        change P (f + g) ξ = P f ξ + P g ξ
        rw [map_add]
        rfl
      map_smul' := fun c f ↦ by
        ext ξ
        change P (c • f) ξ = c • P f ξ
        rw [map_smul]
        rfl } 1 fun f ξ ↦ by
    rw [one_mul]
    exact hle f ξ
  have hQ (f : HaarL1 G) (ξ : K) : (Q f ξ : H) = P f ξ := rfl
  have hQmul (f g : HaarL1 G) : Q (L1.convolution f g) = Q f * Q g := by
    ext ξ
    change P (L1.convolution f g) ξ = P f (P g ξ)
    rw [hmul]
    rfl
  have hQnorm (f : HaarL1 G) : ‖Q f‖ ≤ ‖f‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ hle f ξ
  have hQnd : (⨆ f, LinearMap.range (Q f).toLinearMap).topologicalClosure = ⊤ := by
    let S : Submodule ℂ K := (⨆ f, LinearMap.range (Q f).toLinearMap).topologicalClosure
    have h1 (f : HaarL1 G) (ξ : H) : (⟨P f ξ, hmem f ξ⟩ : K) ∈ S := by
      have h2 := ((P.flip ξ).continuous.tendsto f).comp
        (HaarConvolution.tendsto_approximateUnit_convolution (μ := haarG) f)
      have h3 : Tendsto (fun U ↦ Q (HaarConvolution.approximateUnit haarG U) ⟨P f ξ, hmem f ξ⟩)
          (HaarConvolution.unitFilter G) (𝓝 (⟨P f ξ, hmem f ξ⟩ : K)) := by
        refine tendsto_subtype_rng.mpr (h2.congr fun U ↦ ?_)
        change P (HaarConvolution.convolution haarG
          (HaarConvolution.approximateUnit haarG U) f) ξ = _
        rw [← L1.convolution_eq, hmul]
        rfl
      refine mem_closure_of_tendsto h3 (.of_forall fun U ↦ ?_)
      exact Submodule.mem_iSup_of_mem (HaarConvolution.approximateUnit haarG U) ⟨_, rfl⟩
    have h2 : IsClosed ((S.map K.subtype : Submodule ℂ H) : Set H) := by
      rw [Submodule.map_coe]
      exact hK.isClosedEmbedding_subtypeVal.isClosedMap _
        (Submodule.isClosed_topologicalClosure _)
    have h3 : K ≤ S.map K.subtype := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun f ↦ ?_) h2
      rintro _ ⟨ξ, rfl⟩
      exact ⟨_, h1 f ξ, rfl⟩
    refine eq_top_iff.mpr fun ξ _ ↦ ?_
    obtain ⟨η, hη, h4⟩ := h3 ξ.2
    rwa [← Subtype.ext h4]
  obtain ⟨ρ, hρ, h1⟩ := exists_contractive_of_nondegenerate L1 hQmul hQnorm hQnd
  refine ⟨unitaryOfContractive hρ, fun f ↦ ?_⟩
  have h2 : integratedL1FormFor G L1 (unitaryOfContractive hρ) f = Q f := by
    rw [integratedL1FormFor_eq]
    exact congrArg (fun T : HaarL1 G →L[ℂ] (K →L[ℂ] K) ↦ T f) h1
  have h3 : ‖Q f‖ = ‖integratedL1FormFor G L1 (unitaryOfContractive hρ) f‖ :=
    congrArg norm h2.symm
  rw [← h3]
  have h4 : ‖P f‖ * ‖P f‖ ≤ ‖Q f‖ * ‖P f‖ := by
    rw [← CStarRing.norm_self_mul_star]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ ↦ ?_
    rw [← hstar]
    calc ‖P f (P (L1.involution f) ζ)‖ = ‖Q f ⟨P (L1.involution f) ζ, hmem _ ζ⟩‖ := rfl
      _ ≤ ‖Q f‖ * ‖P (L1.involution f) ζ‖ := (Q f).le_opNorm _
      _ ≤ ‖Q f‖ * (‖P f‖ * ‖ζ‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Q f).opNorm_nonneg
        rw [← norm_star (P f), ← hstar]
        exact (P (L1.involution f)).le_opNorm ζ
      _ = ‖Q f‖ * ‖P f‖ * ‖ζ‖ := by ring
  by_cases h5 : ‖P f‖ = 0
  · rw [h5]
    exact (Q f).opNorm_nonneg
  · exact le_of_mul_le_mul_right h4 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h5))

/-- If [the powers a^(2^n) are at most C b^(2^n) for every n](hyp:h), with [b
nonnegative](hyp:hb), then [a is at most b](goal). -/
lemma le_of_pow_two_pow_le {a b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ 2 ^ n ≤ C * b ^ 2 ^ n) : a ≤ b := by
  by_contra hab
  push Not at hab
  rcases hb.eq_or_lt with rfl | hb
  · have h1 := h 0
    simp only [pow_zero, pow_one, mul_zero] at h1
    exact absurd h1 (not_le.mpr hab)
  · have h1 : Tendsto (fun n : ℕ ↦ (a / b) ^ 2 ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).mpr hab)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨n, hn⟩ := (h1.eventually_gt_atTop C).exists
    refine absurd (h n) (not_le.mpr ?_)
    rwa [div_pow, lt_div_iff₀ (by positivity)] at hn

namespace HaarUniversal

omit [T2Space G] in
/-- [A bounded *-homomorphism from the Haar L1 algebra to a C*-algebra](hyp:hφ) [does not increase
norms](goal). -/
theorem norm_le_of_bounded (L1 : HaarL1GroupAlgebraData G) {D : Type v} [NonUnitalCStarAlgebra D]
    (φ : Algebra G L1 →⋆ₙₐ[ℂ] D) {C : ℝ}
    (hφ : ∀ f, ‖φ f‖ ≤ C * ‖(show HaarL1 G from f)‖) (f : Algebra G L1) :
    ‖φ f‖ ≤ ‖(show HaarL1 G from f)‖ := by
  let b : ℕ → Algebra G L1 := fun n ↦ n.rec (star f * f) fun _ x ↦ x * x
  have hbs (n : ℕ) : IsSelfAdjoint (b n) := by
    induction n with
    | zero => exact .star_mul_self f
    | succ n ih => exact (ih.commute_iff ih).mp (Commute.refl _)
  have h1 (n : ℕ) : ‖φ (b n)‖ = ‖φ (b 0)‖ ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      change ‖φ (b n * b n)‖ = _
      have h2 : IsSelfAdjoint (φ (b n)) := (hbs n).map φ
      rw [map_mul, h2.norm_mul_self, ih, ← pow_mul, ← pow_succ]
  have h2 (n : ℕ) : ‖(show HaarL1 G from b n)‖ ≤ ‖(show HaarL1 G from b 0)‖ ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (L1.convolution_norm_le (b n) (b n)).trans ?_
      rw [pow_succ, pow_mul, ← pow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) ih 2
  have h3 : ‖φ (b 0)‖ ≤ ‖(show HaarL1 G from b 0)‖ := by
    have hC : 0 ≤ max C 0 := le_max_right _ _
    refine le_of_pow_two_pow_le (C := max C 0) (norm_nonneg _) fun n ↦ ?_
    rw [← h1]
    exact (hφ _).trans (mul_le_mul (le_max_left _ _) (h2 n) (norm_nonneg _) hC)
  have h4 : ‖(show HaarL1 G from b 0)‖ ≤ ‖(show HaarL1 G from f)‖ ^ 2 := by
    refine (L1.convolution_norm_le _ _).trans (le_of_eq ?_)
    rw [pow_two]
    exact congrArg (· * _) (L1.involution_norm_eq f)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  refine le_trans (le_of_eq ?_) (h3.trans h4)
  change _ = ‖φ (star f * f)‖
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, pow_two]

/-- [The norm of an integrable function under a bounded *-homomorphism to a C*-algebra](hyp:hφ) [is
at most its universal operator seminorm](goal). The C*-algebra may lie in any universe. -/
theorem norm_le_seminorm (L1 : HaarL1GroupAlgebraData G) {D : Type v} [NonUnitalCStarAlgebra D]
    (φ : Algebra G L1 →⋆ₙₐ[ℂ] D) {C : ℝ}
    (hφ : ∀ f, ‖φ f‖ ≤ C * ‖(show HaarL1 G from f)‖) (f : Algebra G L1) :
    ‖φ f‖ ≤ seminorm G L1 f := by
  obtain ⟨σ, hσ⟩ :=
    GroupApproximation.CStarState.exists_state_norm_le_gnsRep (φ f : Unitization ℂ D)
  have h1 (g : HaarL1 G) : ‖(σ.gnsRep).hom (φ g : Unitization ℂ D)‖ ≤ ‖g‖ :=
    (σ.norm_gnsRep_apply_le _).trans ((Unitization.norm_inr (𝕜 := ℂ) _).trans_le
      (norm_le_of_bounded L1 φ hφ g))
  let P : HaarL1 G →L[ℂ] (σ.GNSSpace →L[ℂ] σ.GNSSpace) := LinearMap.mkContinuous
    { toFun := fun g ↦ (σ.gnsRep).hom (φ g : Unitization ℂ D)
      map_add' := fun g h ↦ by
        rw [← map_add, ← Unitization.inr_add]
        exact congrArg (fun d : D ↦ (σ.gnsRep).hom (d : Unitization ℂ D)) (map_add φ g h)
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← map_smul, ← Unitization.inr_smul]
        exact congrArg (fun d : D ↦ (σ.gnsRep).hom (d : Unitization ℂ D)) (map_smul φ c g) } 1
    fun g ↦ (h1 g).trans_eq (one_mul _).symm
  have hP (g : HaarL1 G) : P g = (σ.gnsRep).hom (φ g : Unitization ℂ D) := rfl
  have hmul (g h : HaarL1 G) : P (L1.convolution g h) = P g * P h := by
    rw [hP, hP, hP, ← map_mul, ← Unitization.inr_mul]
    exact congrArg (fun d : D ↦ (σ.gnsRep).hom (d : Unitization ℂ D))
      (map_mul φ (show Algebra G L1 from g) (show Algebra G L1 from h))
  have hstar (g : HaarL1 G) : P (L1.involution g) = star (P g) := by
    have h2 : P (L1.involution g) = (σ.gnsRep).hom (star (φ g : Unitization ℂ D)) := by
      rw [hP, ← Unitization.inr_star]
      exact congrArg (fun d : D ↦ (σ.gnsRep).hom (d : Unitization ℂ D)) (map_star φ g)
    rw [h2, hP]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
    rw [← inner_conj_symm, ← (σ.gnsRep).isAdjoint_star (φ g : Unitization ℂ D) y x,
      inner_conj_symm]
  obtain ⟨π, hπ⟩ := exists_unitary_dominating L1 hmul hstar h1
  calc ‖φ f‖ = ‖(φ f : Unitization ℂ D)‖ := (Unitization.norm_inr (𝕜 := ℂ) _).symm
    _ ≤ ‖P f‖ := hσ
    _ ≤ _ := hπ f
    _ ≤ _ := operator_le_anyUniverse G L1 π f

end HaarUniversal

end Papers.PedersenFellMooreRanks
