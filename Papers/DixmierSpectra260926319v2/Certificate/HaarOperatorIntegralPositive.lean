module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positivity of an operator integral

A norm-continuous family of representations of a C*-algebra on a compact
space can be integrated entry by entry. Positivity in the matrix norm gives
the complete positivity of the resulting linear map.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped CStarAlgebra

private def cstarMatrixEntryCLM {E : Type*} [NonUnitalCStarAlgebra E]
    {n : ℕ} (i j : Fin n) : CStarMatrix (Fin n) (Fin n) E →L[ℂ] E :=
  let e : Matrix (Fin n) (Fin n) E ≃L[ℂ] CStarMatrix (Fin n) (Fin n) E :=
    CStarMatrix.ofMatrixL
  let row : Matrix (Fin n) (Fin n) E →L[ℂ] (Fin n → E) :=
    ContinuousLinearMap.proj i
  let entry : (Fin n → E) →L[ℂ] E := ContinuousLinearMap.proj j
  (entry.comp row).comp e.symm.toContinuousLinearMap

private theorem continuous_cstarMatrix_map_of_continuous_entries
    {X A E : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra E]
    {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) A) (T : X → A → E)
    (hT : ∀ a, Continuous (fun x => T x a)) :
    Continuous (fun x => M.map (T x)) := by
  let F : X → Matrix (Fin n) (Fin n) E := fun x => Matrix.of fun i j => T x (M i j)
  have hF : Continuous F := continuous_matrix fun i j => hT (M i j)
  let e : Matrix (Fin n) (Fin n) E ≃L[ℂ] CStarMatrix (Fin n) (Fin n) E :=
    CStarMatrix.ofMatrixL
  exact e.continuous.comp hF

/-- Matrix-level positivity of the integral of a norm-continuous family
of representations. -/
theorem cstarMatrix_map_nonneg_of_representation_integral
    {X A E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (ρ : X → A →⋆ₐ[ℂ] E) (hρ : ∀ a, Continuous (fun x => ρ x a))
    (Φ : A →ₗ[ℂ] E) (hΦ : ∀ a, Φ a = ∫ x, ρ x a ∂μ)
    (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) :
    0 ≤ M.map Φ := by
  let J : X → CStarMatrix (Fin n) (Fin n) E := fun x => M.map (ρ x)
  have hJ : Continuous J :=
    continuous_cstarMatrix_map_of_continuous_entries M (fun x a => ρ x a) hρ
  have hInt : Integrable J μ := hJ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace J)
  have hPos (x : X) : 0 ≤ J x :=
    map_nonneg (CStarMatrix.mapₙₐ (ρ x).toNonUnitalStarAlgHom) hM
  have hEntry : M.map Φ = ∫ x, J x ∂μ := by
    apply CStarMatrix.ext
    intro i j
    let ev := cstarMatrixEntryCLM (E := E) i j
    change Φ (M i j) = ev (∫ x, J x ∂μ)
    rw [← ev.integral_comp_comm hInt]
    exact hΦ (M i j)
  rw [hEntry]
  let Mat := CStarMatrix (Fin n) (Fin n) E
  letI : IsScalarTower ℝ Mat Mat := ⟨by
    intro r a b
    change (r • a) * b = r • (a * b)
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_mul_assoc]⟩
  letI : SMulCommClass ℝ Mat Mat := ⟨by
    intro r a b
    change r • (a * b) = a * (r • b)
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), mul_smul_comm]⟩
  letI : StarModule ℝ Mat := ⟨by
    intro r a
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul]
    change star (r : ℂ) • star a = (r : ℂ) • star a
    rw [Complex.star_def, Complex.conj_ofReal]⟩
  let hOrdered : IsOrderedModule ℝ Mat := IsOrderedModule.of_smul_nonneg fun r hr a ha => by
    rw [StarOrderedRing.nonneg_iff] at hr ha ⊢
    exact smul_mem_closure_star_mul hr ha
  change (0 : Mat) ≤ ∫ x, J x ∂μ
  exact @integral_nonneg X Mat _ _ _ μ _ _ hOrdered _ J hPos

/-- The vector integral law determines the operator-valued integral when
the operator field is norm continuous. -/
theorem operator_eq_integral_of_integral_apply
    {X A H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : X → A → (H →L[ℂ] H)) (hT : ∀ a, Continuous (fun x => T x a))
    (Φ : A → (H →L[ℂ] H)) (hΦ : ∀ a v, Φ a v = ∫ x, T x a v ∂μ) (a : A) :
    Φ a = ∫ x, T x a ∂μ := by
  have hInt : Integrable (fun x => T x a) μ :=
    (hT a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply ContinuousLinearMap.ext
  intro v
  calc
    Φ a v = ∫ x, T x a v ∂μ := hΦ a v
    _ = (∫ x, T x a ∂μ) v :=
      (ContinuousLinearMap.apply ℂ H v).integral_comp_comm hInt

/-- An injective star homomorphism reflects the positive cone. -/
private theorem nonneg_of_injective_star_hom_apply_nonneg
    {A E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra E]
    [PartialOrder A] [PartialOrder E] [StarOrderedRing A] [StarOrderedRing E]
    (f : A →⋆ₙₐ[ℂ] E) (hf : Function.Injective f) {a : A} (ha : 0 ≤ f a) :
    0 ≤ a := by
  have hfa : IsSelfAdjoint (f a) := .of_nonneg ha
  have hsa : IsSelfAdjoint a := by
    change star a = a
    apply hf
    rw [map_star]
    exact hfa
  have hg : Continuous (fun r : ℝ => r⁺) := continuous_posPart
  have hMap : f (a⁺) = (f a)⁺ := by
    rw [CFC.posPart_def, CFC.posPart_def]
    exact f.map_cfcₙ (·⁺ : ℝ → ℝ) a hg.continuousOn (by simp)
      (map_continuous f) hsa hfa
  exact (CFC.posPart_eq_self a).mp (hf (hMap.trans ((CFC.posPart_eq_self (f a)).mpr ha)))

/-- Matrix order reflects along an injective coefficient star homomorphism. -/
theorem cstarMatrix_nonneg_of_injective_star_hom_map_nonneg
    {A E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra E]
    [PartialOrder A] [PartialOrder E] [StarOrderedRing A] [StarOrderedRing E]
    (f : A →⋆ₙₐ[ℂ] E) (hf : Function.Injective f)
    {n : ℕ} {M : CStarMatrix (Fin n) (Fin n) A} (hM : 0 ≤ M.map f) :
    0 ≤ M := by
  let F := CStarMatrix.mapₙₐ (n := Fin n) f
  have hF : Function.Injective F := by
    intro P Q hPQ
    apply CStarMatrix.ext
    intro i j
    exact hf (congrArg (fun R : CStarMatrix (Fin n) (Fin n) E => R i j) hPQ)
  exact nonneg_of_injective_star_hom_apply_nonneg F hF hM

end Papers.DixmierSpectra260926319v2.Certificate
