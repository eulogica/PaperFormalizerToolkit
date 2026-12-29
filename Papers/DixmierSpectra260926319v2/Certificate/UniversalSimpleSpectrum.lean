module

public import Papers.DixmierSpectra260926319v2.Certificate.CARStructuralProperties
public import Papers.DixmierSpectra260926319v2.Certificate.CARSubquotientReduction
public import Papers.DixmierSpectra260926319v2.Certificate.FockAlgebra
public import Papers.DixmierSpectra260926319v2.Certificate.FreeCStarQuotientComparison
public import Papers.DixmierSpectra260926319v2.Certificate.FreeGroupCStarNonexactness
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedClasswiseResults
public import Papers.DixmierSpectra260926319v2.PaperCantorBernstein
public import Toolkit.Staging.CStarTensorNorms.EssentialRepresentation

/-!
# A simple C*-algebra with a universal spectrum

Let F be the free group on countably many generators. The Fock algebra of a representation of C*(F)
without compact operators is separable, unital, simple, purely infinite and not exact, and its
spectrum is isomorphic to that of C*(F), with Borel lifts in both directions. The spectrum of every
separable C*-algebra embeds in it. Therefore the question of Dixmier for quotient measurable spectra
concerns only this algebra and the CAR algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open DiscreteFullGroupCStar MeasurableCantorBernstein

universe u v w

/-! ### Comparison of spectra -/

/-- [The Borel structure of the weak* topology](goal). -/
@[reducible] noncomputable def weakDualBorel (A : Type u) [NonUnitalCStarAlgebra A] :
    MeasurableSpace (WeakDual ℂ A) := borel _

attribute [local instance] weakDualBorel polishSpace_pureStateWeakStar

theorem borelSpace_weakDualBorel (A : Type u) [NonUnitalCStarAlgebra A] :
    BorelSpace (WeakDual ℂ A) := ⟨rfl⟩

attribute [local instance] borelSpace_weakDualBorel

/-- [The spectrum of A embeds in the spectrum of B as a measurable space, and the embedding and its
inverse have Borel lifts to pure states](goal). -/
def SpectrumBorelEmbeds (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [SeparableSpace A] [SeparableSpace B] : Prop :=
  Nonempty (ClasswiseBorelEmbedding (pureStateGNSBorelPresentation A)
    (pureStateGNSBorelPresentation B))

/-- [The spectra of A and B are isomorphic measurable spaces, and the isomorphism and its inverse
have Borel lifts to pure states](goal). -/
def SpectrumBorelEquiv (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [SeparableSpace A] [SeparableSpace B] : Prop :=
  Nonempty (ClasswiseBorelEquivalence (pureStateGNSBorelPresentation A)
    (pureStateGNSBorelPresentation B))

/-- [The spectrum of A embeds in the spectrum of B as a measurable space](goal). -/
def SpectrumMeasurableEmbeds (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : Prop :=
  ∃ f : Quotient (pureStateGNSSetoid A) → Quotient (pureStateGNSSetoid B), MeasurableEmbedding f

/-- [The spectra of A and B are isomorphic measurable spaces](goal). -/
def SpectrumMeasurableEquiv (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] : Prop :=
  Nonempty (Quotient (pureStateGNSSetoid A) ≃ᵐ Quotient (pureStateGNSSetoid B))

section Comparison

variable {A : Type u} {B : Type v} {D : Type w} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]

theorem SpectrumMeasurableEmbeds.trans (h : SpectrumMeasurableEmbeds A B)
    (h' : SpectrumMeasurableEmbeds B D) : SpectrumMeasurableEmbeds A D := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g ∘ f, hg.comp hf⟩

theorem SpectrumMeasurableEmbeds.antisymm (h : SpectrumMeasurableEmbeds A B)
    (h' : SpectrumMeasurableEmbeds B A) : SpectrumMeasurableEquiv A B := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨paper_lem_cb_measurable_clause hf hg⟩

theorem SpectrumMeasurableEquiv.symm (h : SpectrumMeasurableEquiv A B) :
    SpectrumMeasurableEquiv B A := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

theorem SpectrumMeasurableEquiv.trans (h : SpectrumMeasurableEquiv A B)
    (h' : SpectrumMeasurableEquiv B D) : SpectrumMeasurableEquiv A D := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨e.trans e'⟩

theorem SpectrumMeasurableEquiv.embeds (h : SpectrumMeasurableEquiv A B) :
    SpectrumMeasurableEmbeds A B := by
  obtain ⟨e⟩ := h
  exact ⟨e, e.measurableEmbedding⟩

variable [SeparableSpace A] [SeparableSpace B] [SeparableSpace D]

theorem SpectrumBorelEmbeds.trans (h : SpectrumBorelEmbeds A B)
    (h' : SpectrumBorelEmbeds B D) : SpectrumBorelEmbeds A D := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  exact ⟨g.comp f⟩

theorem SpectrumBorelEmbeds.antisymm (h : SpectrumBorelEmbeds A B)
    (h' : SpectrumBorelEmbeds B A) : SpectrumBorelEquiv A B := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  exact ⟨classwiseBorelEquivalence f g⟩

theorem SpectrumBorelEmbeds.measurable (h : SpectrumBorelEmbeds A B) :
    SpectrumMeasurableEmbeds A B := by
  obtain ⟨f⟩ := h
  exact ⟨f.map, f.map_embedding⟩

theorem SpectrumBorelEquiv.measurable (h : SpectrumBorelEquiv A B) :
    SpectrumMeasurableEquiv A B := by
  obtain ⟨f⟩ := h
  exact ⟨f.quotientEquiv⟩

end Comparison

/-! ### The universal spectrum -/

/-- For [a surjective *-homomorphism](hyp:hq) from A to D, [the spectrum of D embeds in that of
A](goal). -/
theorem spectrumBorelEmbeds_of_surjective {A : Type u} {D : Type v} [CStarAlgebra A]
    [CStarAlgebra D] [SeparableSpace A] [SeparableSpace D] {q : A →⋆ₐ[ℂ] D}
    (hq : Function.Surjective q) : SpectrumBorelEmbeds D A := by
  exact nonempty_classwiseEmbedding_of_surjective hq

/-- [The spectrum of a separable C*-algebra embeds in that of its unitization](goal). -/
theorem spectrumBorelEmbeds_unitization (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    letI : PolishSpace (Unitization ℂ A) := polishSpace_complexUnitization
    SpectrumBorelEmbeds A (Unitization ℂ A) := by
  let _ : PolishSpace (Unitization ℂ A) := polishSpace_complexUnitization
  obtain ⟨a, ha⟩ := exists_dense_seq (Unitization ℂ A)
  let b : ℕ → Unitization ℂ A := fun n ↦ Nat.casesOn n 1 a
  have hb : DenseRange b := ha.mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩)
  exact ⟨pureStateClasswiseEmbedding_of_unitizationSurjective (.id ℂ (Unitization ℂ A))
    Function.surjective_id b hb rfl b hb rfl⟩

/-- [A separable unital C*-algebra is isomorphic to a C*-algebra of operators on ℓ²](goal). This
gives a copy in the lowest universe. -/
theorem exists_small_copy (A : Type u) [CStarAlgebra A] [Nontrivial A] [SeparableSpace A] :
    ∃ (E : Type) (_ : CStarAlgebra E) (_ : SeparableSpace E), Nonempty (A ≃⋆ₐ[ℂ] E) := by
  obtain ⟨ρ, hρ, -⟩ := exists_faithful_essential_representation A
  have hc : IsClosed (ρ.range : Set (Toolkit.Foundations.Operator.HilbertSumL2 ℕ ℂ →L[ℂ]
      Toolkit.Foundations.Operator.HilbertSumL2 ℕ ℂ)) :=
    (NonUnitalStarAlgHom.isometry ρ hρ).isClosedEmbedding.isClosed_range
  let e : A ≃⋆ₐ[ℂ] ρ.range := StarAlgEquiv.ofInjective ρ hρ
  have hs : SeparableSpace ρ.range := by
    refine e.surjective.denseRange.separableSpace ?_
    exact ((NonUnitalStarAlgHom.isometry ρ hρ).continuous.subtype_mk _)
  exact ⟨ρ.range, StarSubalgebra.cstarAlgebra ρ.range, hs, ⟨e⟩⟩

/-- **Universality of C*(F)**: [the spectrum of every separable C*-algebra embeds in the spectrum of
C*(F), with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_freeCStar (A : Type u) [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    SpectrumBorelEmbeds A FreeCStar.{0} := by
  let _ : PolishSpace (Unitization ℂ A) := polishSpace_complexUnitization
  obtain ⟨E, _, _, ⟨e⟩⟩ := exists_small_copy (Unitization ℂ A)
  have h1 : SpectrumBorelEmbeds (Unitization ℂ A) E :=
    spectrumBorelEmbeds_of_surjective (q := StarAlgHomClass.toStarAlgHom e.symm) e.symm.surjective
  have h2 : SpectrumBorelEmbeds E FreeCStar.{0} := by
    exact nonempty_freeCStar_classwiseEmbedding E
  exact ((spectrumBorelEmbeds_unitization A).trans h1).trans h2

/-! ### The simple algebra -/

noncomputable section

instance : Nontrivial FreeCStar.{0} := by
  obtain ⟨q, -⟩ := freeCStar_exists_surjective (D := ℂ)
  refine ⟨0, 1, fun h ↦ ?_⟩
  have h1 := congrArg q h
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

/-- [A faithful representation of C*(F) on ℓ² in which only 0 acts by a compact operator](goal). -/
def essentialFreeRepresentation : FreeCStar.{0} →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ) :=
  (exists_faithful_essential_representation FreeCStar.{0}).choose

theorem essentialFreeRepresentation_injective :
    Function.Injective essentialFreeRepresentation :=
  (exists_faithful_essential_representation FreeCStar.{0}).choose_spec.1

theorem essentialFreeRepresentation_essential (a : FreeCStar.{0})
    (ha : IsCompactOperator (essentialFreeRepresentation a)) : a = 0 :=
  (exists_faithful_essential_representation FreeCStar.{0}).choose_spec.2 a ha

/-- [The Fock algebra of C*(F)](goal), denoted by U. -/
abbrev UniversalSimpleAlgebra : Type := FockAlgebra essentialFreeRepresentation

/-- [U is simple](goal). -/
theorem universalSimpleAlgebra_simple :
    IsTopologicallySimpleCStarAlgebra UniversalSimpleAlgebra :=
  FockAlgebra.simple _ essentialFreeRepresentation_injective essentialFreeRepresentation_essential

/-- **U is purely infinite**: [for y ≠ 0 there is z with z* y* y z = 1](goal). -/
theorem universalSimpleAlgebra_purelyInfinite {y : UniversalSimpleAlgebra} (hy : y ≠ 0) :
    ∃ z, star z * (star y * y) * z = 1 :=
  FockAlgebra.exists_star_mul_mul_eq_one _ essentialFreeRepresentation_injective
    essentialFreeRepresentation_essential hy

/-- [U is not of type I](goal). -/
theorem universalSimpleAlgebra_not_isTypeI : ¬ IsTypeI UniversalSimpleAlgebra :=
  not_isTypeI_of_simple universalSimpleAlgebra_simple (FockAlgebra.not_finiteDimensional _)

/-- [U is not exact](goal). -/
theorem universalSimpleAlgebra_not_exact : ¬ CStarExact.{0, 1} UniversalSimpleAlgebra :=
  FockAlgebra.not_exact _ essentialFreeRepresentation_injective freeCStar_nonexact

/-- For [a faithful representation ρ of C on ℓ²](hyp:hρ), [the spectrum of C embeds in the spectrum
of each algebra isomorphic to the Fock algebra of ρ, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_fockAlgebra {C : Type u} [CStarAlgebra C] [SeparableSpace C]
    {ρ : C →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)} (hρ : Function.Injective ρ) {E : Type v}
    [CStarAlgebra E] [SeparableSpace E] (e : E ≃⋆ₐ[ℂ] FockAlgebra ρ) : SpectrumBorelEmbeds C E :=
  nonempty_fockAlgebra_classwiseEmbedding ρ hρ e

/-- [The spectrum of C*(F) embeds in the spectrum of U, with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_freeCStar_universalSimpleAlgebra :
    SpectrumBorelEmbeds FreeCStar.{0} UniversalSimpleAlgebra :=
  spectrumBorelEmbeds_fockAlgebra essentialFreeRepresentation_injective (StarAlgEquiv.refl ℂ _)

/-- **The universal simple spectrum**: [the spectra of U and of C*(F) are isomorphic, with Borel
lifts in both directions](goal). -/
theorem spectrumBorelEquiv_universalSimpleAlgebra :
    SpectrumBorelEquiv UniversalSimpleAlgebra FreeCStar.{0} :=
  (spectrumBorelEmbeds_freeCStar _).antisymm spectrumBorelEmbeds_freeCStar_universalSimpleAlgebra

/-- [The spectrum of every separable C*-algebra embeds in the spectrum of U, with Borel
lifts](goal). -/
theorem spectrumBorelEmbeds_universalSimpleAlgebra (A : Type u) [NonUnitalCStarAlgebra A]
    [SeparableSpace A] : SpectrumBorelEmbeds A UniversalSimpleAlgebra :=
  (spectrumBorelEmbeds_freeCStar A).trans spectrumBorelEmbeds_freeCStar_universalSimpleAlgebra

end

/-! ### Equivalent forms of the question -/

/-- [A C*-algebra, with or without unit, is simple if it is not zero and has no closed two-sided
ideals but 0 and itself](goal). -/
def IsSimpleCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- **Lower bound**: the spectrum of the CAR algebra embeds in the spectrum of [every separable
C*-algebra that is not of type I](hyp:hA), [with Borel lifts](goal). -/
theorem spectrumBorelEmbeds_car {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
    (hA : ¬ IsTypeI A) : SpectrumBorelEmbeds CARAlgebra A := by
  obtain ⟨f, hf, h⟩ := borelReduces_car_of_not_isTypeI hA
  obtain ⟨e, -⟩ := classwiseBorelEmbedding_with_forwardLift_of_idealistic_reduction
    (pureStateGNSBorelPresentation CARAlgebra) (pureStateGNSBorelPresentation A)
    (stronglyIdealistic_pureStateGNSSetoid CARAlgebra) f hf h
  exact ⟨e⟩

/-- If [the spectrum of C*(F) embeds in that of the CAR algebra](hyp:h), then [every separable
C*-algebra that is not of type I](hyp:hA) [has the spectrum of the CAR algebra](goal). -/
theorem spectrumMeasurableEquiv_car_of_embeds
    (h : SpectrumMeasurableEmbeds FreeCStar.{0} CARAlgebra) {A : Type u}
    [NonUnitalCStarAlgebra A] [SeparableSpace A] (hA : ¬ IsTypeI A) :
    SpectrumMeasurableEquiv A CARAlgebra :=
  ((spectrumBorelEmbeds_freeCStar A).measurable.trans h).antisymm
    (spectrumBorelEmbeds_car hA).measurable

/-- [The CAR algebra is not of type I](goal). -/
theorem carAlgebra_not_isTypeI : ¬ IsTypeI CARAlgebra :=
  not_isTypeI_of_simple carAlgebra_simple carAlgebra_not_finiteDimensional

/-- **Equivalent forms of the question of Dixmier for measurable spectra**: [the spectra of any two
simple separable C*-algebras not of type I are isomorphic; the same for unital ones; the same
without simplicity; the spectra of C*(F) and of the CAR algebra are isomorphic; the spectra of U and
of the CAR algebra are isomorphic; the spectrum of C*(F) embeds in that of the CAR
algebra](goal). -/
theorem measurable_dixmier_tfae : List.TFAE [
    ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [SeparableSpace A]
      [SeparableSpace B], IsSimpleCStarAlgebra A → IsSimpleCStarAlgebra B →
      ¬ IsTypeI A → ¬ IsTypeI B → SpectrumMeasurableEquiv A B,
    ∀ (A B : Type) [CStarAlgebra A] [CStarAlgebra B] [SeparableSpace A] [SeparableSpace B],
      IsTopologicallySimpleCStarAlgebra A → IsTopologicallySimpleCStarAlgebra B →
      ¬ IsTypeI A → ¬ IsTypeI B → SpectrumMeasurableEquiv A B,
    ∀ (A B : Type) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [SeparableSpace A]
      [SeparableSpace B], ¬ IsTypeI A → ¬ IsTypeI B → SpectrumMeasurableEquiv A B,
    SpectrumMeasurableEquiv FreeCStar.{0} CARAlgebra,
    SpectrumMeasurableEquiv UniversalSimpleAlgebra CARAlgebra,
    SpectrumMeasurableEmbeds FreeCStar.{0} CARAlgebra] := by
  tfae_have 3 → 1 := fun h A B _ _ _ _ _ _ hA hB ↦ h A B hA hB
  tfae_have 1 → 2 := fun h A B _ _ _ _ hA hB hA' hB' ↦ h A B hA hB hA' hB'
  tfae_have 2 → 5 := fun h ↦ h _ _ universalSimpleAlgebra_simple carAlgebra_simple
    universalSimpleAlgebra_not_isTypeI carAlgebra_not_isTypeI
  tfae_have 5 → 4 := fun h ↦ spectrumBorelEquiv_universalSimpleAlgebra.measurable.symm.trans h
  tfae_have 4 → 6 := fun h ↦ h.embeds
  tfae_have 6 → 3 := fun h A B _ _ _ _ hA hB ↦
    (spectrumMeasurableEquiv_car_of_embeds h hA).trans
      (spectrumMeasurableEquiv_car_of_embeds h hB).symm
  tfae_finish

end Papers.DixmierSpectra260926319v2.Certificate
