module

public import Toolkit.Staging.MeasurableFields.Decomposition
public import Toolkit.Staging.CStarTensorNorms.EssentialRepresentation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Commutation with a generating family of restrictions, and weak measurability

An operator on L²(X, H) that commutes with the restrictions to the sets of a generating π-system
commutes with all restrictions. A function with values in a separable Hilbert space is measurable if
its inner products with all vectors are.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.MeasurableFields

open MeasureTheory TopologicalSpace Filter Topology
open Toolkit.Foundations.Operator.Nuclearity
open scoped ENNReal InnerProductSpace

universe u v w

variable {X : Type u} [mX : MeasurableSpace X] {μ : Measure X}

/-- [Two integrable functions](hyp:hF,hG) with [the same integrals over the sets of a π-system that
contains the whole space](hyp:h) and [generates the σ-algebra](hyp:hgen,hpi) [have the same
integrals over all measurable sets](goal). -/
theorem setIntegral_eq_of_generateFrom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝒞 : Set (Set X)} (hgen : mX = MeasurableSpace.generateFrom 𝒞)
    (hpi : IsPiSystem 𝒞) (huniv : Set.univ ∈ 𝒞) {F G : X → E} (hF : Integrable F μ)
    (hG : Integrable G μ) (h : ∀ A ∈ 𝒞, ∫ x in A, F x ∂μ = ∫ x in A, G x ∂μ) {A : Set X}
    (hA : MeasurableSet A) : ∫ x in A, F x ∂μ = ∫ x in A, G x ∂μ := by
  have h1 : ∫ x, F x ∂μ = ∫ x, G x ∂μ := by
    have h2 := h _ huniv
    rwa [setIntegral_univ, setIntegral_univ] at h2
  induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => rw [setIntegral_empty, setIntegral_empty]
  | basic A hA => exact h A hA
  | compl A hA ih =>
    have h2 := integral_add_compl hA hF
    have h3 := integral_add_compl hA hG
    rw [ih] at h2
    exact add_left_cancel (h2.trans (h1.trans h3.symm))
  | iUnion A hd hA ih =>
    rw [integral_iUnion hA hd hF.integrableOn, integral_iUnion hA hd hG.integrableOn]
    exact tsum_congr ih

variable {H : Type v} {K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SeparableSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [SeparableSpace K]

/-- [The inner product with a restriction is an integral over the set](goal). -/
theorem inner_restriction {A : Set X} (hA : MeasurableSet A) (f g : Lp H 2 μ) :
    ⟪g, restriction H μ hA f⟫_ℂ = ∫ x in A, ⟪g x, f x⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restriction hA f] with x hx
  rw [hx]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, inner_zero_right]

/-- [An operator that commutes with the restrictions to the sets of a π-system that contains the
whole space](hyp:h) and [generates the σ-algebra](hyp:hgen,hpi) [commutes with the restrictions to
all measurable sets](goal). -/
theorem commute_restriction_of_generateFrom [CompleteSpace H] [CompleteSpace K] {𝒞 : Set (Set X)}
    (hgen : mX = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞) (huniv : Set.univ ∈ 𝒞)
    {S : Lp H 2 μ →L[ℂ] Lp K 2 μ} (h : ∀ A ∈ 𝒞, ∀ (hA : MeasurableSet A) (f : Lp H 2 μ),
      S (restriction H μ hA f) = restriction K μ hA (S f)) {A : Set X} (hA : MeasurableSet A)
    (f : Lp H 2 μ) : S (restriction H μ hA f) = restriction K μ hA (S f) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_restriction, inner_restriction]
  refine setIntegral_eq_of_generateFrom hgen hpi huniv (L2.integrable_inner _ _)
    (L2.integrable_inner _ _) (fun B hB ↦ ?_) hA
  have hB' : MeasurableSet B := hgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  rw [← inner_restriction hB', ← inner_restriction hB', ContinuousLinearMap.adjoint_inner_left,
    h B hB]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [SeparableSpace K] in
/-- [A function with values in a separable Hilbert space](hyp:F) is measurable if [its inner
products with all vectors are](hyp:h). -/
theorem stronglyMeasurable_of_inner [CompleteSpace H] {Y : Type*} [MeasurableSpace Y] {F : Y → H}
    (h : ∀ v, StronglyMeasurable fun y ↦ ⟪v, F y⟫_ℂ) : StronglyMeasurable F := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable s := b.orthonormal.countable_index
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset s))
    (f := fun t y ↦ ∑ i ∈ t, ⟪b i, F y⟫_ℂ • b i) (fun t ↦ ?_)
    (tendsto_pi_nhds.mpr fun y ↦ ?_)
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (h (b i)).smul_const _
  · have h1 := b.hasSum_repr (F y)
    simp only [b.repr_apply_apply] at h1
    exact h1

omit [SeparableSpace K] in
/-- [The adjoint of a strongly measurable field of operators](hyp:hT) [is strongly
measurable](goal). -/
theorem stronglyMeasurable_adjoint [CompleteSpace H] [CompleteSpace K] {Y : Type*}
    [MeasurableSpace Y] {T : Y → H →L[ℂ] K} (hT : ∀ v, StronglyMeasurable fun y ↦ T y v) (v : K) :
    StronglyMeasurable fun y ↦ ContinuousLinearMap.adjoint (T y) v := by
  refine stronglyMeasurable_of_inner fun w ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_right]
  exact (hT w).inner stronglyMeasurable_const

end Toolkit.Foundations.Operator.MeasurableFields
