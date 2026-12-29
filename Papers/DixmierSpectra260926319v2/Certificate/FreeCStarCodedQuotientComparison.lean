module

public import Papers.DixmierSpectra260926319v2.Certificate.FreeCStarQuotientComparison
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientCodeConstruction

/-!
# The ambient coded upper comparison

The pure-state presentations of the original algebra and the full
free-group algebra are realized in Baire space. Their four presentation
reals satisfy the actual projective witness predicate for the upper
comparison.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open BorelRealCode BorelRealCode.Arithmetic TopologicalSpace
open DiscreteFullGroupCStar
open Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra

universe u

variable (D : Type u) [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
  [MeasurableSpace (WeakDual ℂ FreeCStar.{u})] [BorelSpace (WeakDual ℂ FreeCStar.{u})]

local notation "PureD" => {f : WeakDual ℂ D // IsPureState f}

/-- The free-group upper comparison gives a witness for any four codes
that denote the transported pure-state presentations. -/
theorem mem_freeCStar_presentationReals
    {A B : Set (ℕ → ℕ)} [StandardBorelSpace A] [StandardBorelSpace B]
    (eD : PureD ≃ᵐ A)
    (eF : {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} ≃ᵐ B) (codes : PresentationReals)
    (hA : Represents baireGenerator (codes 0) A)
    (hB : Represents baireGenerator (codes 1) B) :
    letI : PolishSpace PureD := polishSpace_pureStateWeakStar D
    letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
      polishSpace_pureStateWeakStar FreeCStar.{u}
    Represents (baireCarrierPairGenerator A A) (codes 2)
      {p | (transportPresentation (pureStateGNSBorelPresentation D) eD).relation.r p.1 p.2} →
    Represents (baireCarrierPairGenerator B B) (codes 3)
      {p | (transportPresentation (pureStateGNSBorelPresentation FreeCStar.{u})
        eF).relation.r p.1 p.2} →
    codes ∈ quotientWitnessPresentationSet := by
  letI : PolishSpace PureD := polishSpace_pureStateWeakStar D
  letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
    polishSpace_pureStateWeakStar FreeCStar.{u}
  intro hE hR
  obtain ⟨C⟩ := nonempty_freeCStar_classwiseEmbedding D
  exact (mem_quotientWitnessPresentationSet_iff
    (transportPresentation (pureStateGNSBorelPresentation D) eD)
    (transportPresentation (pureStateGNSBorelPresentation FreeCStar.{u}) eF)
    codes hA hB hE hR).2 (classwiseEmbedding_has_codedWitness C eD eF)

/-- Ambient existence of the four presentation reals for the paper's upper
comparison, with their denotations and positive witness predicate. -/
theorem exists_freeCStar_presentationReals :
    ∃ (A B : Set (ℕ → ℕ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (eD : PureD ≃ᵐ A) (eF : {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} ≃ᵐ B)
      (codes : PresentationReals),
      letI : StandardBorelSpace A := hA.standardBorel
      letI : StandardBorelSpace B := hB.standardBorel
      letI : PolishSpace PureD := polishSpace_pureStateWeakStar D
      letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
      polishSpace_pureStateWeakStar FreeCStar.{u}
      Represents baireGenerator (codes 0) A ∧ Represents baireGenerator (codes 1) B ∧
      Represents (baireCarrierPairGenerator A A) (codes 2)
        {p | (transportPresentation (pureStateGNSBorelPresentation D) eD).relation.r p.1 p.2} ∧
      Represents (baireCarrierPairGenerator B B) (codes 3)
        {p | (transportPresentation (pureStateGNSBorelPresentation FreeCStar.{u})
          eF).relation.r p.1 p.2} ∧
      codes ∈ quotientWitnessPresentationSet := by
  letI : PolishSpace PureD := polishSpace_pureStateWeakStar D
  letI : PolishSpace {f : WeakDual ℂ FreeCStar.{u} // IsPureState f} :=
    polishSpace_pureStateWeakStar FreeCStar.{u}
  obtain ⟨A, hA, ⟨eD⟩⟩ := exists_baireRealization PureD
  obtain ⟨B, hB, ⟨eF⟩⟩ :=
    exists_baireRealization {f : WeakDual ℂ FreeCStar.{u} // IsPureState f}
  letI : StandardBorelSpace A := hA.standardBorel
  letI : StandardBorelSpace B := hB.standardBorel
  obtain ⟨C⟩ := nonempty_freeCStar_classwiseEmbedding D
  obtain ⟨codes, hA', hB', hE, hR, hc⟩ := classwiseEmbedding_has_presentationReals C eD eF hA hB
  exact ⟨A, B, hA, hB, eD, eF, codes, hA', hB', hE, hR, hc⟩

end Papers.DixmierSpectra260926319v2.Certificate
