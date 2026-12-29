module

public import Papers.DixmierSpectra260926319v2.Certificate.NuclearCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.IdealisticEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateTypeISmooth
public import Papers.DixmierSpectra260926319v2.Certificate.LocalHyperfiniteRetraction
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSimplicity

/-!
# Comparability of nuclear spectra

The spectra of any two separable C*-algebras with the completely positive approximation property
are comparable: one of them embeds in the other, with Borel lifts to pure states. The spectra of the
algebras of type I are standard Borel spaces and lie strictly below the spectrum of the CAR
algebra, which is that of all the other algebras. For simple algebras only two spectra occur: that
with one point, and that of the CAR algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity

universe u v

attribute [local instance] weakDualBorel borelSpace_weakDualBorel polishSpace_pureStateWeakStar

local notation "Pure[" A "]" => {f : WeakDual ℂ A // IsPureState f}

/-- [Every standard Borel space admits an injective Borel map into an uncountable one](goal). -/
theorem exists_measurable_injective_of_not_countable {X : Type u} {Y : Type v} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (hY : ¬ Countable Y) :
    ∃ f : X → Y, Measurable f ∧ Function.Injective f := by
  let e : (ℕ → Bool) ≃ᵐ Y := (PolishSpace.measurableEquivNatBoolOfNotCountable hY).symm
  obtain ⟨c, hc⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  exact ⟨e ∘ c, e.measurable.comp hc.1, e.injective.comp hc.2⟩

/-- [Of two standard Borel spaces, one admits an injective Borel map into the other](goal). -/
theorem exists_measurable_injective_or (X : Type u) (Y : Type v) [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] :
    (∃ f : X → Y, Measurable f ∧ Function.Injective f) ∨
      ∃ f : Y → X, Measurable f ∧ Function.Injective f := by
  by_cases hY : Countable Y
  · by_cases hX : Countable X
    · rcases le_total (Cardinal.lift.{v} (Cardinal.mk X)) (Cardinal.lift.{u} (Cardinal.mk Y)) with
        h | h
      · obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp h
        exact Or.inl ⟨f, measurable_of_countable f, f.injective⟩
      · obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp h
        exact Or.inr ⟨f, measurable_of_countable f, f.injective⟩
    · exact Or.inr (exists_measurable_injective_of_not_countable hX)
  · exact Or.inl (exists_measurable_injective_of_not_countable hY)

section TypeI

variable {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
variable {D : Type v} [NonUnitalCStarAlgebra D] [SeparableSpace D]

/-- [A Borel reduction between the equivalences of the pure states of two separable
C*-algebras](hyp:h) [gives an embedding of the spectra with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_of_borelReduces
    (h : BorelReduces (pureStateGNSEquivalent (A := A)) (pureStateGNSEquivalent (A := D))) :
    SpectrumBorelEmbeds A D := by
  obtain ⟨f, hf, hfQ⟩ := h
  obtain ⟨e, -⟩ := classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (pureStateGNSBorelPresentation A) (pureStateGNSBorelPresentation D)
    (stronglyIdealistic_pureStateGNSSetoid_nonUnital A) f hf hfQ
  exact ⟨e⟩

/-- **The spectra of the algebras of type I are standard**: for [a separable C*-algebra of type
I](hyp:hA) there are [a Borel map c of the pure states onto a Borel set of the Cantor space that is
a complete invariant of the equivalence of the representations, and a Borel section of c](goal). -/
theorem exists_borel_transversal (hA : IsTypeI A) :
    ∃ c : Pure[A] → ℕ → Bool, Measurable c ∧ (∀ f g, pureStateGNSEquivalent f g ↔ c f = c g) ∧
      MeasurableSet (range c) ∧ ∃ s : range c → Pure[A], Measurable s ∧ ∀ t, c (s t) = t.val := by
  obtain ⟨c, hc, hcQ⟩ := borelReduces_eq_of_isTypeI hA
  obtain ⟨h1, s, hs, h2⟩ := hasSmoothQuotientSelectors_of_idealistic
    (pureStateGNSBorelPresentation A) (stronglyIdealistic_pureStateGNSSetoid_nonUnital A) univ
    MeasurableSet.univ (fun _ _ _ _ ↦ mem_univ _) (fun x ↦ c x.val) (hc.comp measurable_subtype_coe)
    fun x y ↦ hcQ x.val y.val
  have h3 : range (fun x : (univ : Set Pure[A]) ↦ c x.val) = range c := by
    ext t
    simp
  rw [h3] at h1
  exact ⟨c, hc, hcQ, h1, fun t ↦ (s ⟨t.val, h3.symm ▸ t.property⟩).val,
    measurable_subtype_coe.comp (hs.comp measurable_subtype_coe.subtype_mk), fun t ↦ h2 _⟩

/-- [An injective Borel map between the ranges of complete invariants c and d](hyp:hj,hji) of the
pure states of A and D [gives an embedding of the spectra](goal), if [d has a Borel
section](hyp:hs,hsd). -/
theorem spectrumBorelEmbeds_of_transversal {c : Pure[A] → ℕ → Bool} {d : Pure[D] → ℕ → Bool}
    (hc : Measurable c) (hcQ : ∀ f g, pureStateGNSEquivalent f g ↔ c f = c g)
    (hdQ : ∀ f g, pureStateGNSEquivalent f g ↔ d f = d g) {s : range d → Pure[D]}
    (hs : Measurable s) (hsd : ∀ t, d (s t) = t.val) {j : range c → range d} (hj : Measurable j)
    (hji : Function.Injective j) : SpectrumBorelEmbeds A D := by
  refine spectrumBorelEmbeds_of_borelReduces
    ⟨fun f ↦ s (j ⟨c f, mem_range_self f⟩), hs.comp (hj.comp hc.subtype_mk), fun f g ↦ ?_⟩
  rw [hcQ, hdQ, hsd, hsd, Subtype.coe_inj, hji.eq_iff, Subtype.mk.injEq]

/-- [The spectra of two separable C*-algebras of type I](hyp:hA,hD) [are comparable](goal). -/
theorem spectrumBorelEmbeds_or_of_isTypeI (hA : IsTypeI A) (hD : IsTypeI D) :
    SpectrumBorelEmbeds A D ∨ SpectrumBorelEmbeds D A := by
  obtain ⟨c, hc, hcQ, hcR, s, hs, hsc⟩ := exists_borel_transversal hA
  obtain ⟨d, hd, hdQ, hdR, t, ht, htd⟩ := exists_borel_transversal hD
  have := hcR.standardBorel
  have := hdR.standardBorel
  rcases exists_measurable_injective_or (range c) (range d) with ⟨j, hj, hji⟩ | ⟨j, hj, hji⟩
  · exact Or.inl (spectrumBorelEmbeds_of_transversal hc hcQ hdQ ht htd hj hji)
  · exact Or.inr (spectrumBorelEmbeds_of_transversal hd hdQ hcQ hs hsc hj hji)

/-- [The spectrum of a separable C*-algebra with the completely positive approximation property of
type I](hyp:hA) [lies strictly below that of the CAR algebra](goal). -/
theorem not_spectrumBorelEmbeds_car_of_isTypeI (hA : IsTypeI A) :
    ¬ SpectrumBorelEmbeds CARAlgebra A := fun h ↦
  not_borelReduces_car_eq (h.borelReduces.trans (borelReduces_eq_of_isTypeI hA))

end TypeI

/-- **Comparability**: [the spectra of two separable C*-algebras with the completely positive
approximation property](hyp:hA,hD) [are comparable](goal). -/
theorem spectrumBorelEmbeds_or_of_nuclear {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [SeparableSpace A] {D : Type v} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] [SeparableSpace D] (hA : CompletelyPositiveApproximationProperty A)
    (hD : CompletelyPositiveApproximationProperty D) :
    SpectrumBorelEmbeds A D ∨ SpectrumBorelEmbeds D A := by
  by_cases h1 : IsTypeI D
  · by_cases h2 : IsTypeI A
    · exact spectrumBorelEmbeds_or_of_isTypeI h2 h1
    · exact Or.inr (spectrumBorelEmbeds_of_nuclear hD h2)
  · exact Or.inl (spectrumBorelEmbeds_of_nuclear hA h1)

/-- **Simple algebras of type I**: [any two pure states](goal) of [a C*-algebra of type I](hyp:hA)
[whose only closed two-sided ideals are 0 and the algebra](hyp:hS) give equivalent
representations. -/
theorem pureStateGNSEquivalent_of_simple {A : Type u} [NonUnitalCStarAlgebra A] (hA : IsTypeI A)
    (hS : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) (f g : Pure[A]) :
    pureStateGNSEquivalent f g := by
  have h1 (π : IrreducibleRepresentation A) : π.val.kernel = ⊥ := by
    refine (hS _ ?_).resolve_right π.kernel_ne_top
    have h2 : (π.val.kernel : Set A) = π.val.hom ⁻¹' {0} := by
      ext x
      exact π.val.mem_kernel_iff x
    rw [h2]
    exact isClosed_singleton.preimage π.val.continuous_hom
  exact unitaryEquivalent_of_kernel_eq hA _ _ ((h1 _).trans (h1 _).symm)

/-- **The two spectra of simple nuclear algebras**: for [a separable C*-algebra with the completely
positive approximation property](hyp:hA) [whose only closed two-sided ideals are 0 and the
algebra](hyp:hS), [either any two pure states give equivalent representations, or the spectrum is
isomorphic to that of the CAR algebra with Borel lifts](goal). -/
theorem simple_nuclear_dichotomy {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [SeparableSpace A] (hA : CompletelyPositiveApproximationProperty A)
    (hS : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) :
    (∀ f g : Pure[A], pureStateGNSEquivalent f g) ∨ SpectrumBorelEquiv A CARAlgebra := by
  by_cases h : IsTypeI A
  · exact Or.inl (pureStateGNSEquivalent_of_simple h hS)
  · exact Or.inr (spectrumBorelEquiv_car_of_nuclear hA h)

end Papers.DixmierSpectra260926319v2.Certificate
