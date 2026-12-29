module

public import Papers.DixmierSpectra260926319v2.Certificate.NuclearSpectra
public import Papers.DixmierSpectra260926319v2.Certificate.EllTwoRelation
public import Papers.DixmierSpectra260926319v2.Certificate.UnitaryDualStrictComparison

/-!
# Nuclear targets

The collapse theorem for ergodic actions of groups with property (T) holds for the spectrum of each
separable C*-algebra with the completely positive approximation property, since this spectrum
reduces to that of the CAR algebra. Hence no such spectrum lies above the spectrum of the
crossed product B = C(K) ⋊ SL₃(ℤ), or above the unitary dual of a free group on countably many
generators, and all these comparisons are strict.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open DiscreteFullGroupCStar

universe u v w

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

/-- [An embedding of spectra with Borel lifts](hyp:h) [gives a Borel reduction](goal). -/
theorem SpectrumBorelEmbeds.borelReduces {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [SeparableSpace A] [SeparableSpace B] (h : SpectrumBorelEmbeds A B) :
    BorelReduces (pureStateGNSEquivalent (A := A)) (pureStateGNSEquivalent (A := B)) := by
  obtain ⟨e⟩ := h
  refine ⟨e.forwardLift, e.measurable_forwardLift, fun f g ↦ ?_⟩
  have h1 (f : {p : WeakDual ℂ A // IsPureState p}) := e.forwardLift_quotient f
  constructor
  · intro hfg
    refine (BorelQuotientPresentation.quotientMap_eq_iff (pureStateGNSBorelPresentation B)).mp ?_
    rw [h1, h1]
    exact congrArg e.map
      ((BorelQuotientPresentation.quotientMap_eq_iff (pureStateGNSBorelPresentation A)).mpr hfg)
  · intro hfg
    refine (BorelQuotientPresentation.quotientMap_eq_iff (pureStateGNSBorelPresentation A)).mp ?_
    refine e.map_embedding.injective ?_
    rw [← h1, ← h1]
    exact (BorelQuotientPresentation.quotientMap_eq_iff (pureStateGNSBorelPresentation B)).mpr hfg

section Targets

variable {D : Type u} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [SeparableSpace D]

/-- [The equivalence of the pure states of a separable C*-algebra with the completely positive
approximation property](hyp:hD) [reduces to that of the pure states of the CAR algebra](goal). -/
theorem borelReduces_car_of_nuclear [hM : MeasurableSpace (WeakDual ℂ D)]
    [hB : BorelSpace (WeakDual ℂ D)] (hD : CompletelyPositiveApproximationProperty D) :
    BorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := CARAlgebra)) := by
  obtain rfl := hB.measurable_eq
  exact (spectrumBorelEmbeds_car_of_nuclear hD).borelReduces

section Rigidity

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

/-- **The collapse theorem for nuclear targets**: [the probability of an ergodic
probability-preserving](hyp:hPreserving) action of [a group with property (T)](hyp:hT) without atoms
[collapses the orbit relation to the equivalence of the pure states of D](goal), if [D is a
separable C*-algebra with the completely positive approximation property](hyp:hD). -/
theorem collapsingMeasure_nuclear [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    (hD : CompletelyPositiveApproximationProperty D) (hT : DiscretePropertyT.{v, w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) [NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) :=
  (collapsingMeasure_pureState hasTraceAveraging_car hT hAction hPreserving).of_borelReduces
    (borelReduces_car_of_nuclear hD) pureStateGNSEquivalent_equivalence

/-- **Incomparability for nuclear algebras**: for [a separable C*-algebra D with the completely
positive approximation property](hyp:hD) that is [not of type I](hyp:hI), [neither of the
equivalence of the pure states of D and the orbit relation of an ergodic
probability-preserving](hyp:hPreserving) action of [a group with property (T)](hyp:hT) without atoms
[is Borel reducible to the other](goal). -/
theorem nuclear_incomparable_orbit [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    (hD : CompletelyPositiveApproximationProperty D) (hI : ¬ IsTypeI D)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) [NullSingletonClass μ] :
    ¬ BorelReduces (fun x y : X ↦ y ∈ MulAction.orbit Γ x) (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) (fun x y : X ↦ y ∈ MulAction.orbit Γ x) :=
  ⟨(collapsingMeasure_nuclear hD hT hAction hPreserving).not_borelReduces
    pureStateGNSEquivalent_equivalence,
    not_borelReduces_pureState_of_countable hI (fun x ↦ MulAction.mem_orbit_self x)
      fun x ↦ countable_range fun g : Γ ↦ g • x⟩

end Rigidity

/-- **Incomparability with the universal countable relation**: for [a separable C*-algebra D with
the completely positive approximation property](hyp:hD) that is [not of type I](hyp:hI), [neither of
the equivalence of the pure states of D and the universal countable Borel equivalence relation is
Borel reducible to the other](goal). -/
theorem nuclear_incomparable_paperEInfinity [MeasurableSpace (WeakDual ℂ D)]
    [BorelSpace (WeakDual ℂ D)] (hD : CompletelyPositiveApproximationProperty D)
    (hI : ¬ IsTypeI D) :
    ¬ BorelReduces paperEInfinity (pureStateGNSEquivalent (A := D)) ∧
      ¬ BorelReduces (pureStateGNSEquivalent (A := D)) paperEInfinity := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact not_borelReduces_paperEInfinity_pureState hasTraceAveraging_car
      (h.trans (borelReduces_car_of_nuclear hD))
  · exact (pureState_incomparable_paperEInfinity hasTraceAveraging_car carAlgebra_not_isTypeI).2
      ((borelReduces_car_of_not_isTypeI hI).trans h)

end Targets

/-! ### Strict comparisons -/

section Strict

attribute [local instance] sl3DyadicCollapseAction sl3DyadicCollapseContinuousAction
  sl3DyadicCollapseGroupCountable

local notation "𝓑" => ReducedPointCrossedProduct SL3Integer SL3DyadicCompletion

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **One measure for all nuclear targets**: [there is one probability on the pure states of the
crossed product B that collapses their equivalence to that of the pure states of every separable
C*-algebra with the completely positive approximation property](goal). -/
theorem sl3Dyadic_exists_collapsingMeasure_nuclear :
    ∃ ν : Measure {p : WeakDual ℂ 𝓑 // IsPureState p}, IsProbabilityMeasure ν ∧
      ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
        [SeparableSpace D] [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)],
        CompletelyPositiveApproximationProperty D →
        CollapsingMeasure ν (pureStateGNSEquivalent (A := 𝓑))
          (pureStateGNSEquivalent (A := D)) := by
  obtain ⟨ν, hν, h⟩ := sl3Dyadic_exists_collapsingMeasure.{0}
  exact ⟨ν, hν, fun D _ _ _ _ _ _ hD ↦ (h CARAlgebra hasTraceAveraging_car).of_borelReduces
    (borelReduces_car_of_nuclear hD) pureStateGNSEquivalent_equivalence⟩

/-- **One measure on the dual of the free group**: [there is one probability on the irreducible
unitary representations of the free group F on countably many generators, supported on the
representations of infinite dimension, that collapses unitary equivalence to the equivalence of the
pure states of every separable C*-algebra with the completely positive approximation
property](goal). -/
theorem freeGroup_exists_collapsingMeasure_nuclear :
    ∃ η : Measure (UnitaryDualCode (FreeGroup ℕ)), IsProbabilityMeasure η ∧
      η {ρ | ρ.1 = none} = 1 ∧
      ∀ (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
        [SeparableSpace D] [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)],
        CompletelyPositiveApproximationProperty D →
        CollapsingMeasure η (UnitaryDualEquivalent (G := FreeGroup ℕ))
          (pureStateGNSEquivalent (A := D)) := by
  obtain ⟨η, hη, h1, h⟩ := freeGroup_exists_collapsingMeasure_averaging.{0}
  exact ⟨η, hη, h1, fun D _ _ _ _ _ _ hD ↦ (h CARAlgebra hasTraceAveraging_car).of_borelReduces
    (borelReduces_car_of_nuclear hD) pureStateGNSEquivalent_equivalence⟩

variable (D : Type u) [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [SeparableSpace D]

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- [The equivalence of the pure states of the crossed product B is not Borel reducible to that of
the pure states of a separable C*-algebra with the completely positive approximation
property](goal). -/
theorem sl3Dyadic_not_borelReduces_nuclear (hD : CompletelyPositiveApproximationProperty D) :
    ¬ BorelReduces (pureStateGNSEquivalent (A := 𝓑)) (pureStateGNSEquivalent (A := D)) := by
  obtain ⟨ν, hν, h⟩ := sl3Dyadic_exists_collapsingMeasure_nuclear.{u}
  exact (h D hD).not_borelReduces pureStateGNSEquivalent_equivalence

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **Nuclear spectra lie strictly below that of a simple exact algebra**: [the equivalence of the
pure states of a separable C*-algebra with the completely positive approximation property](hyp:hD)
[is strictly below that of the pure states of the crossed product B](goal). -/
theorem nuclear_strictBorelReduces_sl3Dyadic (hD : CompletelyPositiveApproximationProperty D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D)) (pureStateGNSEquivalent (A := 𝓑)) := by
  have : SeparableSpace 𝓑 := sl3Dyadic_crossedProduct_separableSpace
  exact ⟨(spectrumBorelEmbeds_of_nuclear hD sl3DyadicCrossedProduct_not_isTypeI).borelReduces,
    sl3Dyadic_not_borelReduces_nuclear D hD⟩

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **Nuclear spectra lie strictly below the dual of the free group**: [the equivalence of the pure
states of a separable C*-algebra with the completely positive approximation property](hyp:hD) [is
strictly below that of the pure states of C*(F)](goal). -/
theorem nuclear_strictBorelReduces_freeCStar (hD : CompletelyPositiveApproximationProperty D) :
    StrictBorelReduces (pureStateGNSEquivalent (A := D))
      (pureStateGNSEquivalent (A := FreeCStar.{0})) := by
  have : SeparableSpace 𝓑 := sl3Dyadic_crossedProduct_separableSpace
  exact ⟨(spectrumBorelEmbeds_freeCStar D).borelReduces, fun h ↦
    sl3Dyadic_not_borelReduces_nuclear D hD
      ((spectrumBorelEmbeds_freeCStar 𝓑).borelReduces.trans h)⟩

end Strict

end Papers.DixmierSpectra260926319v2.Certificate
