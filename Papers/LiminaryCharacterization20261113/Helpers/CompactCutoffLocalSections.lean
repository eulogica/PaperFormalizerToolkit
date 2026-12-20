module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.LiminaryCharacterization20261113.Helpers.RepresentationDimensions
public import Papers.LiminaryCharacterization20261113.Helpers.Spectra
public import Toolkit.Foundations.Operator.CompactOperators

/-!
# Compact positive cutoffs and liminary local sections

A continuous scalar cutoff that vanishes near zero has compact CFC image when
applied to a compact selfadjoint operator. A plateau CFC acts as the identity
on the cutoff's closed range. Restricting that compact operator to its fixed
space shows that the range is finite-dimensional. In a type I liminary
algebra, a positive lift of a nonzero compact projection then gives the
required local section.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra Topology

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On [a complex Hilbert space](hyp:H), the [star subalgebra of operators compact
together with their adjoints](goal) consists of bounded linear operators for which
both the operator and its Hilbert adjoint are compact. -/
noncomputable def biCompactOperatorSubalgebra :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T : H →L[ℂ] H | IsCompactOperator T ∧
    IsCompactOperator (star T : H →L[ℂ] H)}
  zero_mem' := by
    constructor
    · exact isCompactOperator_zero
    · rw [star_zero]
      convert (isCompactOperator_zero : IsCompactOperator (0 : H → H)) using 1
      rfl
  add_mem' {T S} hT hS := by
    constructor
    · exact hT.1.add hS.1
    · rw [star_add]
      convert hT.2.add hS.2 using 1 <;> rfl
  smul_mem' r T hT :=
    ⟨hT.1.smul r, by
      rw [star_smul]
      convert hT.2.smul (star r) using 1 <;> rfl⟩
  mul_mem' {T S} hT hS := by
    constructor
    · change IsCompactOperator (T ∘ S)
      exact hT.1.comp_clm S
    · rw [star_mul]
      change IsCompactOperator ((star S : H →L[ℂ] H) ∘ (star T : H →L[ℂ] H))
      exact hS.2.comp_clm (star T)
  star_mem' hT := ⟨hT.2, by simpa only [star_star] using hT.1⟩

/-- [The star subalgebra of operators whose operators and adjoints are compact
is closed in the operator norm topology](goal). -/
theorem biCompactOperatorSubalgebra_isClosed :
    IsClosed (biCompactOperatorSubalgebra (H := H) : Set (H →L[ℂ] H)) := by
  change IsClosed ({T : H →L[ℂ] H | IsCompactOperator T} ∩
    star ⁻¹' {T : H →L[ℂ] H | IsCompactOperator T})
  exact isClosed_setOfPred_isCompactOperator.inter
    (isClosed_setOfPred_isCompactOperator.preimage continuous_star)

/-- If [an operator is compact](hyp:hT) and [selfadjoint](hyp:hself), then
[applying any real scalar function through the nonunital continuous functional
calculus gives a compact operator](goal). -/
theorem isCompactOperator_cfcₙ_of_selfAdjoint (T : H →L[ℂ] H)
    (hT : IsCompactOperator T) (hself : IsSelfAdjoint (T : H →L[ℂ] H))
    (f : ℝ → ℝ) : IsCompactOperator (cfcₙ f T : H →L[ℂ] H) := by
  let S := biCompactOperatorSubalgebra (H := H)
  letI : IsClosed (S : Set (H →L[ℂ] H)) := biCompactOperatorSubalgebra_isClosed
  have hm : T ∈ S := ⟨hT, by simpa only [hself.star_eq] using hT⟩
  exact (cfcₙ_mem (𝕜' := ℂ) f hm).1

/-- For [a real scale](hyp:ε) and [a real input](hyp:x), the [spectral-gap
plateau value](goal) is the smaller of one and the absolute value of the input
divided by the scale. -/
noncomputable def spectralGapPlateau (ε x : ℝ) : ℝ := min 1 (|x| / ε)

/-- [The spectral-gap plateau is continuous as a function of its real input
for every real scale](goal). -/
theorem spectralGapPlateau_continuous (ε : ℝ) :
    Continuous (spectralGapPlateau ε) :=
  continuous_const.min (continuous_abs.div_const ε)

/-- [The spectral-gap plateau equals zero at the origin for every real scale](goal). -/
theorem spectralGapPlateau_zero (ε : ℝ) : spectralGapPlateau ε 0 = 0 := by
  simp [spectralGapPlateau]

/-- If [the scale is positive](hyp:hε) and [a real function vanishes whenever
the absolute value of its input is at most that scale](hyp:hf), then
[multiplying the function by the spectral-gap plateau leaves its value unchanged
at every real input](goal). -/
theorem spectralGapPlateau_mul_eq (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : ∀ x, |x| ≤ ε → f x = 0) (x : ℝ) :
    spectralGapPlateau ε x * f x = f x := by
  by_cases hx : |x| ≤ ε
  · rw [hf x hx, mul_zero]
  · have hbound : 1 ≤ |x| / ε :=
      (le_div_iff₀ hε).mpr (by simpa using (not_le.mp hx).le)
    rw [spectralGapPlateau, min_eq_left hbound, one_mul]

/-- Suppose [an operator is compact](hyp:hT) and [selfadjoint](hyp:hself),
[a radius is positive](hyp:hε), [a real scalar function is continuous](hyp:hf), and
[that function vanishes on inputs whose absolute value is at most the radius](hyp:hvanish).
Then [the closure of the range obtained by applying this function to the operator
through the nonunital continuous functional calculus is finite-dimensional](goal). -/
theorem finiteDimensional_closedRange_cfcₙ_of_compact (T : H →L[ℂ] H)
    (hT : IsCompactOperator T) (hself : IsSelfAdjoint T)
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Continuous f)
    (hvanish : ∀ x, |x| ≤ ε → f x = 0) :
    FiniteDimensional ℂ (cfcₙ f T).range.topologicalClosure := by
  have hf0 : f 0 = 0 := hvanish 0 (by simpa using hε.le)
  apply Toolkit.Foundations.Operator.finiteDimensional_closure_range_of_isCompactOperator_mul_eq
    (cfcₙ (spectralGapPlateau ε) T) (cfcₙ f T)
    (isCompactOperator_cfcₙ_of_selfAdjoint T hT hself _)
  rw [← cfcₙ_mul (spectralGapPlateau ε) f T
    (spectralGapPlateau_continuous ε).continuousOn (spectralGapPlateau_zero ε)
    hf.continuousOn hf0]
  apply cfcₙ_congr
  intro x _
  exact spectralGapPlateau_mul_eq ε hε f hvanish x

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- At [a real input](hyp:x), the [finite-rank scalar cutoff](goal) is the larger
of zero and twice the input minus one. -/
noncomputable def liminaryFiniteRankCutoffScalar (x : ℝ) : ℝ :=
  max 0 (2 * x - 1)

/-- [The finite-rank scalar cutoff is continuous on the real line](goal). -/
theorem liminaryFiniteRankCutoffScalar_continuous :
    Continuous liminaryFiniteRankCutoffScalar :=
  continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)

/-- If [a real input has absolute value at most one half](hyp:hx), then
[its finite-rank scalar cutoff is zero](goal). -/
theorem liminaryFiniteRankCutoffScalar_vanish (x : ℝ)
    (hx : |x| ≤ (1 / 2 : ℝ)) : liminaryFiniteRankCutoffScalar x = 0 := by
  have h := (le_abs_self x).trans hx
  exact max_eq_left (by linarith)

/-- [The finite-rank scalar cutoff takes the value zero at zero](goal). -/
theorem liminaryFiniteRankCutoffScalar_zero :
    liminaryFiniteRankCutoffScalar 0 = 0 := by
  norm_num [liminaryFiniteRankCutoffScalar]

/-- [The finite-rank scalar cutoff takes the value one at one](goal). -/
theorem liminaryFiniteRankCutoffScalar_one :
    liminaryFiniteRankCutoffScalar 1 = 1 := by
  norm_num [liminaryFiniteRankCutoffScalar]

/-- For [a complex C-star algebra, not necessarily unital](hyp:A), and
[an element of that algebra](hyp:a), the [finite-rank cutoff](goal) is obtained
by [using the spectral order](step:1), [using its compatible ordered ring
structure](step:2), and [applying the scalar function given by the maximum of
zero and twice the input minus one through nonunital continuous functional calculus](step:3). -/
noncomputable def liminaryFiniteRankCutoff (a : A) : A := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact cfcₙ liminaryFiniteRankCutoffScalar a

/-- [The finite-rank cutoff of every element of the C-star algebra is positive](goal). -/
theorem liminaryFiniteRankCutoff_positive (a : A) :
    Positive (liminaryFiniteRankCutoff a) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  change 0 ≤ cfcₙ liminaryFiniteRankCutoffScalar a
  exact cfcₙ_nonneg fun x _ ↦ le_max_left 0 (2 * x - 1)

/-- If [an algebra element is selfadjoint](hyp:ha), then
[applying a complex star algebra homomorphism after taking its finite-rank cutoff
equals taking the finite-rank cutoff of its image](goal). -/
theorem map_linaryFiniteRankCutoff {B : Type v} [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (a : A) (ha : IsSelfAdjoint a) :
    φ (liminaryFiniteRankCutoff a) =
      liminaryFiniteRankCutoff (φ a) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  change φ (cfcₙ liminaryFiniteRankCutoffScalar a) =
    cfcₙ liminaryFiniteRankCutoffScalar (φ a)
  exact φ.map_cfcₙ liminaryFiniteRankCutoffScalar a
    liminaryFiniteRankCutoffScalar_continuous.continuousOn
    liminaryFiniteRankCutoffScalar_zero (map_continuous φ) ha (ha.map φ)

/-- If [an element is a selfadjoint projection](hyp:hp), then
[its finite-rank cutoff equals the element itself](goal). -/
theorem liminaryFiniteRankCutoff_eq_of_isStarProjection (p : A)
    (hp : IsStarProjection p) :
    liminaryFiniteRankCutoff p = p := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  change cfcₙ liminaryFiniteRankCutoffScalar p = p
  calc
    cfcₙ liminaryFiniteRankCutoffScalar p = cfcₙ (id : ℝ → ℝ) p := by
      apply cfcₙ_congr
      intro x hx
      have h := hp.isIdempotentElem.quasispectrum_subset ℝ hx
      rcases Set.mem_insert_iff.mp h with h | h
      · subst x
        exact liminaryFiniteRankCutoffScalar_zero
      · have hx1 : x = 1 := Set.mem_singleton_iff.mp h
        subst x
        exact liminaryFiniteRankCutoffScalar_one
    _ = p := cfcₙ_id' ℝ p hp.isSelfAdjoint

/-- If [the C-star algebra is liminary](hyp:hA) and [an element is positive](hyp:ha),
then [the image of its finite-rank cutoff in any irreducible Hilbert space
representation has finite-dimensional range closure](goal). -/
theorem finiteDimensional_linaryFiniteRankCutoff_range
    (hA : IsLiminary A) (π : HilbertRepresentation.{u, u} A)
    (a : A) (ha : Positive a) :
    FiniteDimensional ℂ
      ((LinearMap.range (π.ρ (liminaryFiniteRankCutoff a)).toLinearMap).topologicalClosure) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hself : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  rw [map_linaryFiniteRankCutoff π.ρ a hself]
  exact finiteDimensional_closedRange_cfcₙ_of_compact (π.ρ a) (hA π a)
    (hself.map π.ρ) (1 / 2) (by norm_num) liminaryFiniteRankCutoffScalar
    liminaryFiniteRankCutoffScalar_continuous liminaryFiniteRankCutoffScalar_vanish

/-- If [the C-star algebra is liminary](hyp:hA) and [an element is positive](hyp:ha),
then [the represented rank of its finite-rank cutoff is not infinite at any
point of the spectrum](goal). -/
theorem elementWeight_linaryFiniteRankCutoff_ne_top (hA : IsLiminary A)
    (a : A) (ha : Positive a) (t : Spectrum A) :
    elementWeight (liminaryFiniteRankCutoff a) t ≠ ⊤ := by
  refine Quotient.inductionOn t ?_
  intro π
  change Helpers.hilbertDimension
    (LinearMap.range (π.ρ (liminaryFiniteRankCutoff a)).toLinearMap).topologicalClosure ≠ ⊤
  simp [Helpers.hilbertDimension, finiteDimensional_linaryFiniteRankCutoff_range hA π a ha]

/-- For any algebra element, [the spectral points where its represented rank
is positive are exactly those where its represented operator is nonzero](goal). -/
theorem elementWeight_support_eq_kernelOpen (a : A) :
    {t : Spectrum A | 0 < elementWeight a t} = kernelOpen a := by
  ext t
  refine Quotient.inductionOn t ?_
  intro π
  change 0 < π.closedRangeDimension a ↔ π.ρ a ≠ 0
  exact π.closedRangeDimension_pos_iff_nonzero a

/-- For any algebra element, [the set of spectral points where its represented
rank is positive is open](goal). -/
theorem elementWeight_support_isOpen (a : A) :
    IsOpen {t : Spectrum A | 0 < elementWeight a t} := by
  rw [elementWeight_support_eq_kernelOpen]
  have hopen : IsOpen (primitiveKernelOpen (A := A) a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  change IsOpen (primitiveKernelMap (A := A) ⁻¹' primitiveKernelOpen a)
  rw [primitiveKernelMap_preimage_open]
  exact hopen.preimage primitiveKernelMap_continuous

/-- [Every nontrivial complex Hilbert space admits a nonzero compact operator
that is a selfadjoint projection](goal). -/
theorem exists_nonzero_compact_starProjection [Nontrivial H] :
    ∃ p : H →L[ℂ] H, IsCompactOperator p ∧ IsStarProjection p ∧ p ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let y := (‖x‖⁻¹ : ℂ) • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  have hy0 : y ≠ 0 := by
    intro h
    simp [h] at hy
  refine ⟨InnerProductSpace.rankOne ℂ y y, ?_,
    InnerProductSpace.isStarProjection_rankOne_self hy,
    InnerProductSpace.rankOne_ne_zero hy0 hy0⟩
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℂ y)).comp_clm (innerSL ℂ y)

/-- If [the C-star algebra is of type I](hyp:hA), then [for every irreducible
Hilbert space representation there is a positive algebra element whose finite-rank
cutoff has nonzero image in that representation](goal). -/
theorem exists_positive_nonzero_linaryFiniteRankCutoff
    (hA : IsTypeI A) (π : HilbertRepresentation.{u, u} A) :
    ∃ a : A, Positive a ∧ π.ρ (liminaryFiniteRankCutoff a) ≠ 0 := by
  letI : Nontrivial π.H := π.nontrivial
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨p, hcompact, hp, hp0⟩ :=
    exists_nonzero_compact_starProjection (H := π.H)
  obtain ⟨x, hx⟩ := hA π p hcompact
  have hpos : Positive (star x * x) := by
    change 0 ≤ star x * x
    exact star_mul_self_nonneg _
  have heq : π.ρ (star x * x) = p := by
    rw [map_mul, map_star, hx, hp.isSelfAdjoint.star_eq]
    exact hp.isIdempotentElem
  refine ⟨star x * x, hpos, ?_⟩
  rw [map_linaryFiniteRankCutoff π.ρ _ (IsSelfAdjoint.of_nonneg hpos), heq,
    liminaryFiniteRankCutoff_eq_of_isStarProjection p hp]
  exact hp0

/-- If [the C-star algebra is of type I](hyp:hTypeI) and [liminary](hyp:hA), then
[every spectral point has an open neighborhood and a positive algebra element
whose represented rank is strictly positive and finite throughout that neighborhood](goal). -/
theorem localSections_of_limininary (hTypeI : IsTypeI A)
    (hA : IsLiminary A) (t : Spectrum A) :
    ∃ U a, LocalSection A t U a := by
  obtain ⟨a, ha, hnonzero⟩ :=
    exists_positive_nonzero_linaryFiniteRankCutoff hTypeI (Quotient.out t)
  have ht : 0 < elementWeight (liminaryFiniteRankCutoff a) t := by
    have hclass : Quotient.mk _ (Quotient.out t) = t := Quotient.out_eq t
    rw [← hclass]
    exact ((Quotient.out t).closedRangeDimension_pos_iff_nonzero _).mpr hnonzero
  refine ⟨{s | 0 < elementWeight (liminaryFiniteRankCutoff a) s},
    liminaryFiniteRankCutoff a, ?_⟩
  exact ⟨⟨elementWeight_support_isOpen _, ht⟩,
    liminaryFiniteRankCutoff_positive a,
    fun s hs ↦ ⟨hs,
      lt_top_iff_ne_top.mpr (elementWeight_linaryFiniteRankCutoff_ne_top hA a ha s)⟩⟩

end Papers.LiminaryCharacterization20261113
