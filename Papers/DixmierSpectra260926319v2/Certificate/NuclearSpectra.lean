module

public import Papers.DixmierSpectra260926319v2.Certificate.CARCompressionLimit
public import Papers.DixmierSpectra260926319v2.Certificate.UniversalSimpleSpectrum
public import Toolkit.Staging.NuclearCompressions.UnitizationApproximation

/-!
# The spectra of nuclear C*-algebras

The spectrum of each separable C*-algebra with the completely positive approximation property
embeds in the spectrum of the CAR algebra. Hence all separable C*-algebras with this property that
are not of type I have the same spectrum, with Borel lifts to pure states in both directions. The
proof uses that such an algebra, if it has a unit, is a compression of the CAR algebra. It does not
use the Cuntz algebras, the classification of nuclear algebras, or groupoids.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator Toolkit.Staging.GlimmTower
open Toolkit.Foundations.Operator.Nuclearity Toolkit.Staging.NuclearCompressions
open scoped InnerProductSpace

universe u v

local notation "Pure[" A "]" => {f : WeakDual ℂ A // IsPureState f}

section Compression

variable {A : Type u} [CStarAlgebra A] {D : Type v} [CStarAlgebra D] {Ψ : A →L[ℂ] D} {e : ℕ → A}

/-- [The composition of the pure states of D with the map of a compression](goal). -/
noncomputable def pullPure (h : IsCompression Ψ e) (φ : Pure[D]) : Pure[A] :=
  ⟨IsCompression.pull Ψ φ.val, h.isPureState_pull φ.property (isPureState_apply_one φ)⟩

theorem continuous_pullPure (h : IsCompression Ψ e) : Continuous (pullPure h) := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  exact (WeakDual.eval_continuous (Ψ a)).comp continuous_subtype_val

/-- [Composition with the map of a compression preserves and reflects the equivalence of the
representations of pure states](goal). -/
theorem pureStateGNSEquivalent_pullPure_iff (h : IsCompression Ψ e) (φ ψ : Pure[D]) :
    pureStateGNSEquivalent φ ψ ↔ pureStateGNSEquivalent (pullPure h φ) (pullPure h ψ) := by
  rw [pureStateGNSEquivalent_iff_exists_conj, pureStateGNSEquivalent_iff_exists_conj]
  constructor
  · rintro ⟨d, hd⟩
    let G := pureStateGNS (pullPure h ψ)
    obtain ⟨η, hη⟩ := h.exists_vector ψ.property.2.1 hd G.rep.val.hom G.eval
    have h0 : G.vector ≠ 0 := norm_ne_zero_iff.mp (by rw [G.norm_vector]; exact one_ne_zero)
    obtain ⟨c, hc⟩ := (irreducibleRepresentation_isIrreducibleAction G.rep).exists_apply_eq h0 η
    refine ⟨c, fun a ↦ ?_⟩
    change IsCompression.pull Ψ φ.val a = _
    rw [← hη a, ← hc]
    exact (inner_conj G.rep.val.hom c a G.vector).trans (G.eval _)
  · rintro ⟨c, hc⟩
    exact ⟨Ψ c, h.conj_of_pull φ.property.2.1 (isPureState_apply_one φ) hc⟩

end Compression

/-- **Reduction to the CAR algebra**: [for a separable unital C*-algebra with the unital
approximation property](hyp:hD) [there is a continuous map of its pure states into the pure states
of the CAR algebra that preserves and reflects the equivalence of the representations](goal). -/
theorem exists_continuous_reduction_car {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] (hD : UnitalApproximationProperty D) :
    ∃ F : Pure[D] → Pure[CARAlgebra], Continuous F ∧
      ∀ φ ψ, pureStateGNSEquivalent φ ψ ↔ pureStateGNSEquivalent (F φ) (F ψ) := by
  obtain ⟨Ψ, e, h⟩ := exists_isCompression_car hD
  exact ⟨pullPure h, continuous_pullPure h, pureStateGNSEquivalent_pullPure_iff h⟩

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

/-- [The spectrum of a separable unital C*-algebra with the unital approximation
property](hyp:hD) [embeds in the spectrum of the CAR algebra, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_car_of_unital {D : Type u} [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] (hD : UnitalApproximationProperty D) :
    SpectrumBorelEmbeds D CARAlgebra := by
  obtain ⟨F, hF, h⟩ := exists_continuous_reduction_car hD
  obtain ⟨e, -⟩ := classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (pureStateGNSBorelPresentation D) (pureStateGNSBorelPresentation CARAlgebra)
    (stronglyIdealistic_pureStateGNSSetoid D) F hF.measurable h
  exact ⟨e⟩

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [SeparableSpace A] {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B]

/-- **The nuclear upper bound**: [the spectrum of a separable C*-algebra, with or without unit,
that has the completely positive approximation property](hyp:hA) [embeds in the spectrum of the CAR
algebra, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_car_of_nuclear (hA : CompletelyPositiveApproximationProperty A) :
    SpectrumBorelEmbeds A CARAlgebra := by
  let _ : PolishSpace (Unitization ℂ A) := polishSpace_complexUnitization
  exact (spectrumBorelEmbeds_unitization A).trans
    (spectrumBorelEmbeds_car_of_unital (unitalApproximationProperty_unitization hA))

/-- **The common spectrum of the nuclear algebras**: [a separable C*-algebra with the completely
positive approximation property that is not of type I](hyp:hA,hA') [has the spectrum of the CAR
algebra, with Borel lifts in both directions](goal). -/
theorem spectrumBorelEquiv_car_of_nuclear (hA : CompletelyPositiveApproximationProperty A)
    (hA' : ¬ IsTypeI A) : SpectrumBorelEquiv A CARAlgebra :=
  (spectrumBorelEmbeds_car_of_nuclear hA).antisymm (spectrumBorelEmbeds_car hA')

/-- **Dixmier's question for nuclear algebras**: [any two separable C*-algebras with the completely
positive approximation property that are not of type I](hyp:hA,hB,hA',hB') [have isomorphic spectra,
with Borel lifts in both directions](goal). -/
theorem spectrumBorelEquiv_of_nuclear (hA : CompletelyPositiveApproximationProperty A)
    (hB : CompletelyPositiveApproximationProperty B) (hA' : ¬ IsTypeI A) (hB' : ¬ IsTypeI B) :
    SpectrumBorelEquiv A B :=
  (spectrumBorelEmbeds_car_of_nuclear hA |>.trans (spectrumBorelEmbeds_car hB')).antisymm
    (spectrumBorelEmbeds_car_of_nuclear hB |>.trans (spectrumBorelEmbeds_car hA'))

/-- **Minimality**: [the spectrum of a separable C*-algebra with the completely positive
approximation property](hyp:hA) [embeds in the spectrum of every separable C*-algebra that is not of
type I](hyp:hB), [with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_of_nuclear {B : Type v} [NonUnitalCStarAlgebra B] [SeparableSpace B]
    (hA : CompletelyPositiveApproximationProperty A) (hB : ¬ IsTypeI B) :
    SpectrumBorelEmbeds A B :=
  (spectrumBorelEmbeds_car_of_nuclear hA).trans (spectrumBorelEmbeds_car hB)

end Papers.DixmierSpectra260926319v2.Certificate
