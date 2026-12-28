module
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Haar integrals on a product of two groups

Let P be a locally compact group isomorphic to G × L. For continuous functions with compact
support, the iterated integral over G and L is a positive multiple of the Haar integral over P.
No countability is assumed, so the Haar measure of P need not be a product measure. The iterated
integral is a positive linear functional; by the Riesz–Markov–Kakutani theorem it is given by a
regular measure, which is invariant, and invariant measures are unique up to a factor.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open MeasureTheory MeasureTheory.Measure Topology Set
open scoped CompactlySupported

set_option linter.unusedSectionVars false

namespace HaarProduct

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {L : Type v} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  {P : Type w} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
  (e : G × L ≃ₜ* P)

/-- [A function with compact support on the product](hyp:hφ) [vanishes outside the product of two
compact sets](goal). -/
lemma exists_compact_factors {E : Type*} [Zero E] {φ : P → E} (hφ : HasCompactSupport φ) :
    ∃ (K : Set G) (M : Set L), IsCompact K ∧ IsCompact M ∧
      ∀ g l, φ (e (g, l)) ≠ 0 → g ∈ K ∧ l ∈ M := by
  have h1 : IsCompact (e.symm '' tsupport φ) := hφ.isCompact.image e.symm.continuous
  refine ⟨_, _, h1.image continuous_fst, h1.image continuous_snd, fun g l h ↦ ?_⟩
  have h2 : (g, l) ∈ e.symm '' tsupport φ :=
    ⟨e (g, l), subset_tsupport _ h, e.symm_apply_apply _⟩
  exact ⟨⟨_, h2, rfl⟩, ⟨_, h2, rfl⟩⟩

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For [a continuous function](hyp:hc) [with compact support on the product](hyp:hφ), [the
integral over the second factor is a continuous function on the first](goal). -/
lemma continuous_inner {φ : P → E} (hc : Continuous φ) (hφ : HasCompactSupport φ) :
    Continuous fun g ↦ ∫ l, φ (e (g, l)) ∂(haar : Measure L) := by
  obtain ⟨K, M, -, hM, h⟩ := exists_compact_factors e hφ
  have h0 : Continuous fun p : G × L ↦ φ (e p) := hc.comp e.continuous
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support hM h0.continuousOn fun g l _ hl ↦ ?_
  by_contra h1
  exact hl (h g l h1).2

/-- For [a function with compact support on the product](hyp:hφ), [the integral over the second
factor has compact support](goal). -/
lemma hasCompactSupport_inner {φ : P → E} (hφ : HasCompactSupport φ) :
    HasCompactSupport fun g ↦ ∫ l, φ (e (g, l)) ∂(haar : Measure L) := by
  obtain ⟨K, M, hK, -, h⟩ := exists_compact_factors e hφ
  refine HasCompactSupport.of_support_subset_isCompact hK fun g hg ↦ ?_
  by_contra h1
  refine hg (integral_eq_zero_of_ae (.of_forall fun l ↦ ?_))
  by_contra h2
  exact h1 (h g l h2).1

/-- For [a continuous function](hyp:hc) [with compact support on the product](hyp:hφ), [the
function on each copy of the second factor is integrable](goal). -/
lemma integrable_slice {φ : P → E} (hc : Continuous φ) (hφ : HasCompactSupport φ) (g : G) :
    Integrable (fun l ↦ φ (e (g, l))) (haar : Measure L) := by
  obtain ⟨K, M, -, hM, h⟩ := exists_compact_factors e hφ
  have h0 : Continuous fun l ↦ φ (e (g, l)) := hc.comp (e.continuous.comp (by fun_prop))
  refine h0.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact hM fun l hl ↦ (h g l hl).2

/-- For [a continuous function](hyp:hc) [with compact support on the product](hyp:hφ), [the inner
integral is integrable over the first factor](goal). -/
lemma integrable_inner {φ : P → E} (hc : Continuous φ) (hφ : HasCompactSupport φ) :
    Integrable (fun g ↦ ∫ l, φ (e (g, l)) ∂(haar : Measure L)) (haar : Measure G) :=
  (continuous_inner e hc hφ).integrable_of_hasCompactSupport (hasCompactSupport_inner e hφ)

end Inner

/-- The [iterated integral](goal) as a positive linear functional on the real continuous functions
with compact support on the product. -/
noncomputable def iterated : C_c(P, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := ∫ g, ∫ l, φ (e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G)
  map_add' φ ψ := by
    refine Eq.trans ?_ (integral_add (integrable_inner e (φ := φ) φ.continuous φ.hasCompactSupport)
      (integrable_inner e (φ := ψ) ψ.continuous ψ.hasCompactSupport))
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    exact integral_add (integrable_slice e φ.continuous φ.hasCompactSupport g)
      (integrable_slice e ψ.continuous ψ.hasCompactSupport g)
  map_smul' c φ := by
    simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, integral_const_mul]
  monotone' φ ψ h := by
    refine integral_mono (integrable_inner e φ.continuous φ.hasCompactSupport)
      (integrable_inner e ψ.continuous ψ.hasCompactSupport) fun g ↦ ?_
    exact integral_mono (integrable_slice e φ.continuous φ.hasCompactSupport g)
      (integrable_slice e ψ.continuous ψ.hasCompactSupport g) fun l ↦ h _

/-- [The iterated integral does not change when the function is translated from the left by an
element of the product](goal). -/
lemma iterated_translate (p : P) (φ : P → ℝ) :
    ∫ g, ∫ l, φ (p * e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G) =
      ∫ g, ∫ l, φ (e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective p
  have h1 (g : G) (l : L) : e (a, b) * e (g, l) = e (a * g, b * l) := by
    rw [← map_mul, Prod.mk_mul_mk]
  simp only [h1]
  have h2 (g : G) : ∫ l, φ (e (a * g, b * l)) ∂(haar : Measure L) =
      ∫ l, φ (e (a * g, l)) ∂(haar : Measure L) :=
    integral_mul_left_eq_self (fun l ↦ φ (e (a * g, l))) b
  simp only [h2]
  exact integral_mul_left_eq_self
    (fun g ↦ ∫ l, φ (e (g, l)) ∂(haar : Measure L)) a

/-- [The measure given by the iterated integral is invariant under left translations](goal). -/
lemma isMulLeftInvariant_rieszMeasure :
    (RealRMK.rieszMeasure (iterated e)).IsMulLeftInvariant := by
  refine ⟨fun p ↦ ?_⟩
  have h0 : (Measure.map (p * ·) (RealRMK.rieszMeasure (iterated e))).Regular :=
    Regular.map (Homeomorph.mulLeft p)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  let ψ : C_c(P, ℝ) := ⟨⟨fun x ↦ φ (p * x), by fun_prop⟩,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft p)⟩
  have h1 : ∫ x, φ x ∂(Measure.map (p * ·) (RealRMK.rieszMeasure (iterated e))) =
      ∫ x, ψ x ∂(RealRMK.rieszMeasure (iterated e)) :=
    integral_map (by fun_prop) φ.continuous.aestronglyMeasurable
  rw [h1, RealRMK.integral_rieszMeasure (iterated e) ψ,
    RealRMK.integral_rieszMeasure (iterated e) φ]
  exact iterated_translate e p φ

/-- [For some positive number c, the iterated integral over the two factors is c times the Haar
integral over the product, for all real continuous functions with compact support](goal). -/
theorem exists_iterated_eq_real : ∃ c : ℝ, 0 < c ∧ ∀ φ : P → ℝ, Continuous φ →
    HasCompactSupport φ →
      ∫ g, ∫ l, φ (e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G) =
        c * ∫ x, φ x ∂(haar : Measure P) := by
  have h0 := isMulLeftInvariant_rieszMeasure e
  let c : NNReal := haarScalarFactor (RealRMK.rieszMeasure (iterated e)) (haar : Measure P)
  have h1 (φ : P → ℝ) (hc : Continuous φ) (hφ : HasCompactSupport φ) :
      ∫ g, ∫ l, φ (e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G) =
        (c : ℝ) * ∫ x, φ x ∂(haar : Measure P) := by
    have h2 := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport
      (RealRMK.rieszMeasure (iterated e)) (haar : Measure P) hc hφ
    have h3 := RealRMK.integral_rieszMeasure (iterated e) ⟨⟨φ, hc⟩, hφ⟩
    rw [integral_smul_nnreal_measure] at h2
    exact h3.symm.trans h2
  refine ⟨c, lt_of_le_of_ne c.2 fun h ↦ ?_, h1⟩
  obtain ⟨f, hf, hf0, hf1⟩ : ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  obtain ⟨k, hk, hk0, hk1⟩ : ∃ f : C(L, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  let φ : P → ℝ := fun x ↦ f (e.symm x).1 * k (e.symm x).2
  have hφ : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf.isCompact.prod hk.isCompact).image e.continuous) fun x hx ↦ ?_
    refine ⟨e.symm x, ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, e.apply_symm_apply x⟩
    · exact left_ne_zero_of_mul hx
    · exact right_ne_zero_of_mul hx
  have h2 := h1 φ (by fun_prop) hφ
  rw [← h, zero_mul] at h2
  simp only [φ, e.symm_apply_apply, integral_const_mul, integral_mul_const] at h2
  have h3 := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := (haar : Measure G)) hf hf0 hf1
  have h4 := k.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := (haar : Measure L)) hk hk0 hk1
  exact absurd h2 (mul_pos h3 h4).ne'

/-- [For some positive number c, the iterated integral over the two factors is c times the Haar
integral over the product, for all complex continuous functions with compact support](goal). -/
theorem exists_iterated_eq : ∃ c : ℝ, 0 < c ∧ ∀ φ : P → ℂ, Continuous φ →
    HasCompactSupport φ →
      ∫ g, ∫ l, φ (e (g, l)) ∂(haar : Measure L) ∂(haar : Measure G) =
        c * ∫ x, φ x ∂(haar : Measure P) := by
  obtain ⟨c, hc0, hc⟩ := exists_iterated_eq_real e
  refine ⟨c, hc0, fun φ hφ hφc ↦ ?_⟩
  have h1 : Integrable φ (haar : Measure P) := hφ.integrable_of_hasCompactSupport hφc
  have hre := hc (fun x ↦ (φ x).re) (by fun_prop) (hφc.comp_left (g := Complex.re) rfl)
  have him := hc (fun x ↦ (φ x).im) (by fun_prop) (hφc.comp_left (g := Complex.im) rfl)
  have h2 (g : G) := integrable_slice e hφ hφc g
  have h3 := integrable_inner e hφ hφc
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm h3, ← Complex.reCLM.integral_comp_comm h1]
    refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) hre
    exact (Complex.reCLM.integral_comp_comm (h2 g)).symm
  · rw [Complex.im_ofReal_mul, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm h3, ← Complex.imCLM.integral_comp_comm h1]
    refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) him
    exact (Complex.imCLM.integral_comp_comm (h2 g)).symm

end HaarProduct

end Papers.PedersenFellMooreRanks
