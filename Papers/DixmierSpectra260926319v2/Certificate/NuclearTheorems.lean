module

public import Papers.DixmierSpectra260926319v2.Certificate.AmenableGroupSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.CuntzSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedExactnessInputs
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicNonNuclearity
public import Toolkit.Staging.NuclearCompressions.UniquenessApproximation

/-!
# The theorems on nuclear C*-algebras

The theorems of the paper on nuclear C*-algebras, for nuclearity in its original sense: a C*-algebra
is nuclear if there is a unique C*-norm on its algebraic tensor product with each C*-algebra. By the
theorem of Choi and Effros and of Kirchberg this is the completely positive approximation property,
for which the theorems are proved in the preceding modules.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Staging.NuclearCompressions
open DiscreteFullGroupCStar

universe u v w

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

section Nuclear

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

section Spectra

variable {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
  {B : Type v} [NonUnitalCStarAlgebra B] [SeparableSpace B]

/-- **The nuclear upper bound**: [the spectrum of a separable nuclear C*-algebra](hyp:hA) [embeds in
the spectrum of the CAR algebra, with Borel lifts](goal). -/
theorem nuclear_spectrumBorelEmbeds_car (hA : HasUniqueCStarTensorNorm.{u, u} A) :
    SpectrumBorelEmbeds A CARAlgebra :=
  spectrumBorelEmbeds_car_of_nuclear
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA)

/-- [A separable nuclear C*-algebra that is not of type I](hyp:hA,hA') [has the spectrum of the CAR
algebra, with Borel lifts in both directions](goal). -/
theorem nuclear_spectrumBorelEquiv_car (hA : HasUniqueCStarTensorNorm.{u, u} A)
    (hA' : ¬ IsTypeI A) : SpectrumBorelEquiv A CARAlgebra :=
  spectrumBorelEquiv_car_of_nuclear
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA) hA'

/-- **Theorem E**: [two separable nuclear C*-algebras that are not of type I](hyp:hA,hB,hA',hB'),
[the CAR algebra and the Cuntz algebra 𝒪₂ have isomorphic spectra, with Borel lifts in both
directions](goal). -/
theorem nuclear_spectrumBorelEquiv (hA : HasUniqueCStarTensorNorm.{u, u} A)
    (hB : HasUniqueCStarTensorNorm.{v, v} B) (hA' : ¬ IsTypeI A) (hB' : ¬ IsTypeI B) :
    SpectrumBorelEquiv A B ∧ SpectrumBorelEquiv B CARAlgebra ∧
      SpectrumBorelEquiv CARAlgebra (CuntzAlgebra 2) :=
  spectrumBorelEquiv_nuclear_car_cuntzTwo
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA)
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hB) hA' hB'

/-- **Comparability**: [the spectra of two separable nuclear C*-algebras](hyp:hA,hB) [are
comparable](goal). -/
theorem nuclear_spectrumBorelEmbeds_or (hA : HasUniqueCStarTensorNorm.{u, u} A)
    (hB : HasUniqueCStarTensorNorm.{v, v} B) :
    SpectrumBorelEmbeds A B ∨ SpectrumBorelEmbeds B A :=
  spectrumBorelEmbeds_or_of_nuclear
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA)
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hB)

/-- **Minimality**: [the spectrum of a separable nuclear C*-algebra](hyp:hA) [embeds in the spectrum
of every separable C*-algebra that is not of type I](hyp:hB), [with Borel lifts](goal). -/
theorem nuclear_spectrumBorelEmbeds (hA : HasUniqueCStarTensorNorm.{u, u} A) (hB : ¬ IsTypeI B) :
    SpectrumBorelEmbeds A B :=
  spectrumBorelEmbeds_of_nuclear
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA) hB

/-- **The two spectra of simple nuclear C*-algebras**: for [a separable nuclear C*-algebra](hyp:hA)
[whose only closed two-sided ideals are 0 and the algebra](hyp:hS), [either any two pure states give
equivalent representations, or the spectrum is isomorphic to that of the CAR algebra with Borel
lifts](goal). -/
theorem nuclear_simple_dichotomy (hA : HasUniqueCStarTensorNorm.{u, u} A)
    (hS : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) :
    (∀ f g : {p : WeakDual ℂ A // IsPureState p}, pureStateGNSEquivalent f g) ∨
      SpectrumBorelEquiv A CARAlgebra :=
  simple_nuclear_dichotomy (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hA) hS

end Spectra

section Targets

variable {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

/-- **Theorem F, the collapse**: [the probability of an ergodic probability-preserving](hyp:hP)
action of [a group with property (T)](hyp:hT) without atoms [collapses the orbit relation to the
equivalence of the pure states of D](goal), if [D is a separable nuclear C*-algebra](hyp:hD). -/
theorem nuclear_collapsingMeasure (hD : HasUniqueCStarTensorNorm.{u, u} D)
    (hT : DiscretePropertyT.{v, w} Γ) (hA : Measurable fun z : Γ × X ↦ z.1 • z.2)
    (hP : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ) [NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) :=
  collapsingMeasure_nuclear (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hD) hT hA
    hP

/-- **Theorem F, the incomparability**: for [a separable nuclear C*-algebra D](hyp:hD) that is [not
of type I](hyp:hI), [neither of the equivalence of the pure states of D and the orbit relation of an
ergodic probability-preserving](hyp:hP) action of [a group with property (T)](hyp:hT) without atoms
[is Borel reducible to the other](goal). -/
theorem nuclear_not_borelReduces_orbit (hD : HasUniqueCStarTensorNorm.{u, u} D)
    (hI : ¬ IsTypeI D) (hT : DiscretePropertyT.{v, w} Γ)
    (hA : Measurable fun z : Γ × X ↦ z.1 • z.2)
    (hP : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ) [NullSingletonClass μ] :
    ¬ BorelReduces (fun x y : X ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) (fun x y : X ↦ y ∈ MulAction.orbit Γ x) :=
  nuclear_incomparable_orbit (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hD) hI hT
    hA hP

/-- [The equivalence of the pure states of a separable nuclear C*-algebra](hyp:hD) that is [not of
type I](hyp:hI) and [the universal countable Borel equivalence relation are incomparable](goal). -/
theorem nuclear_not_borelReduces_paperEInfinity (hD : HasUniqueCStarTensorNorm.{u, u} D)
    (hI : ¬ IsTypeI D) :
    ¬ BorelReduces paperEInfinity (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) paperEInfinity :=
  nuclear_incomparable_paperEInfinity
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hD) hI

end Targets

section Strict

attribute [local instance] sl3DyadicCollapseAction sl3DyadicCollapseContinuousAction
  sl3DyadicCollapseGroupCountable

local notation "𝓑" => ReducedPointCrossedProduct SL3Integer SL3DyadicCompletion

variable (D : Type u) [NonUnitalCStarAlgebra D] [SeparableSpace D]

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- [The equivalence of the pure states of a separable nuclear C*-algebra](hyp:hD) [is strictly
below that of the pure states of the simple exact crossed product B](goal). -/
theorem nuclear_strictBorelReduces_crossedProduct (hD : HasUniqueCStarTensorNorm.{u, u} D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := 𝓑)) :=
  nuclear_strictBorelReduces_sl3Dyadic D
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hD)

/-- [The equivalence of the pure states of a separable nuclear C*-algebra](hyp:hD) [is strictly
below that of the pure states of C*(F)](goal), for the free group F on countably many generators. -/
theorem nuclear_strictBorelReduces_freeGroup (hD : HasUniqueCStarTensorNorm.{u, u} D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D))
      (pureStateGNSEquivalent (A := FreeCStar.{0})) :=
  nuclear_strictBorelReduces_freeCStar D
    (completelyPositiveApproximation_of_hasUniqueCStarTensorNorm hD)

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- [The crossed product B does not have the completely positive approximation property](goal). -/
theorem sl3DyadicCrossedProduct_not_completelyPositiveApproximation [PartialOrder 𝓑]
    [StarOrderedRing 𝓑] : ¬ CompletelyPositiveApproximationProperty 𝓑 := fun h ↦
  sl3DyadicCrossedProduct_not_nuclear
    (hasUniqueCStarTensorNorm_of_completelyPositiveApproximation h)

end Strict

end Nuclear

section Examples

/-- [A C*-algebra with the completely positive approximation property](hyp:hA) [is exact](goal). -/
theorem cstarExact_of_completelyPositiveApproximation {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hA : CompletelyPositiveApproximationProperty A) :
    CStarExact.{u, v} A :=
  murphy1990_theorem_6_5_2_exact_of_nuclear
    (hasUniqueCStarTensorNorm_of_completelyPositiveApproximation hA)

/-- [The algebra generated by a finite Cuntz family of at least two elements](hyp:h,hGen) [is
nuclear](goal). -/
theorem nuclear_of_isCuntzFamily {ι : Type w} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {D : Type u} [CStarAlgebra D] [Nontrivial D] {T : ι → D} (h : IsCuntzFamily T)
    (hGen : GeneratesCStarAlgebra T) : HasUniqueCStarTensorNorm.{u, v} D := by
  let _ := CStarAlgebra.spectralOrder D
  have := CStarAlgebra.spectralOrderedRing D
  exact hasUniqueCStarTensorNorm_of_completelyPositiveApproximation
    (h.unitalApproximationProperty hGen).contractive

/-- **The Cuntz algebras** 𝒪ₙ with [n at least 2](hyp:hn) [are nuclear](goal). -/
theorem cuntzAlgebra_nuclear (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    HasUniqueCStarTensorNorm.{0, v} (CuntzAlgebra n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact nuclear_of_isCuntzFamily (CuntzAlgebra.isCuntzFamily n) (CuntzAlgebra.generates n)

/-- **Amenable groups**: [the full C*-algebra of a countable amenable group](hyp:hG) [is
nuclear](goal). -/
theorem maximalGroupCStar_nuclear {G : Type u} [Group G] [Countable G]
    (hG : DiscreteGroupAmenable G) : HasUniqueCStarTensorNorm.{u + 1, v} (MaximalGroupCStar G) := by
  let _ := CStarAlgebra.spectralOrder (MaximalGroupCStar G)
  have := CStarAlgebra.spectralOrderedRing (MaximalGroupCStar G)
  exact hasUniqueCStarTensorNorm_of_completelyPositiveApproximation
    hG.unitalApproximationProperty.contractive

end Examples

end Papers.DixmierSpectra260926319v2.Certificate
