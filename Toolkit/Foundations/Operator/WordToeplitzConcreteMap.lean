module

public import Toolkit.Foundations.Operator.HilbertWordGaugeAlgebra
public import Toolkit.Foundations.Operator.WordToeplitzLetterGenerators
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The canonical map to the concrete word Toeplitz algebra

The universal coefficient and unit-column generators map onto the concrete
coefficients and letter creators. The universal evaluation therefore lands
in the concrete norm closure, where its range is dense.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

private theorem image_union_ranges {D B V E : Type*}
    (F : D → B) (C : V → D) (T : E → D) (G : V → B) (P : E → B)
    (hC : F ∘ C = G) (hT : F ∘ T = P) :
    F '' (Set.range C ∪ Set.range T) = Set.range G ∪ Set.range P := by
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, hC, hT]

/-- Dense generators determine the codomain of the represented closure. -/
theorem mapsTo_closedAdjoin_of_dense
    {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (F : D →⋆ₐ[ℂ] B) (S : Set D) (G : Set B)
    (hS : Dense (StarAlgebra.adjoin ℂ S : Set D)) (hG : F '' S = G) :
    ∀ x, F x ∈ (StarAlgebra.adjoin ℂ G).topologicalClosure := by
  intro x
  have hmap := StarSubalgebra.map_topologicalClosure_le
    (StarAlgebra.adjoin ℂ S) F (map_continuous F)
  have hx : x ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure := hS x
  have hmem : F x ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure.map F := ⟨x, hx, rfl⟩
  have hy := hmap hmem
  rwa [StarAlgHom.map_adjoin, hG] at hy

private theorem denseRange_codRestrict_closedAdjoin
    {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (F : D →⋆ₐ[ℂ] B) (S : Set D) (G : Set B) (hG : F '' S = G)
    (hF : ∀ x, F x ∈ (StarAlgebra.adjoin ℂ G).topologicalClosure) :
    DenseRange (F.codRestrict (StarAlgebra.adjoin ℂ G).topologicalClosure hF) := by
  let K := (StarAlgebra.adjoin ℂ G).topologicalClosure
  let f : D →⋆ₐ[ℂ] K := F.codRestrict K hF
  intro b
  change b ∈ closure (Set.range f)
  rw [closure_subtype]
  have hrange : Subtype.val '' Set.range f = Set.range F := by
    rw [← Set.range_comp] <;> rfl
  rw [hrange]
  have hsub : StarAlgebra.adjoin ℂ G ≤ F.range := by
    apply StarAlgebra.adjoin_le
    rw [← hG]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  exact StarSubalgebra.topologicalClosure_mono hsub b.property

private theorem surjective_of_denseRange_starAlgHom
    {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (F : D →⋆ₐ[ℂ] B) (hinj : Function.Injective F) (hdense : DenseRange F) :
    Function.Surjective F := by
  have hclosed : IsClosed (Set.range F) :=
    (NonUnitalStarAlgHom.isometry F hinj).isClosedEmbedding.isClosed_range
  intro b
  have hb : b ∈ closure (Set.range F) := hdense b
  rwa [hclosed.closure_eq] at hb

universe u i j h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {J : Type j} {H : Type h}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L" => HilbertSumL2 I ℂ
local notation "W" => WordHilbertSum I H
local notation "Operators" => W →L[ℂ] W
local notation "Column" => CStarStandardColumn I A

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
-- The typed instantiation constructs the universal carrier and coefficient actions.
theorem image_wordToeplitzLetterGenerators
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
    let F : D →⋆ₐ[ℂ] Operators :=
      wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
    let S : Set D := wordToeplitzLetterGenerators.{u, i, max i h} (I := I) (A := A) ρ hρ
    (F : D → Operators) '' S =
      wordConcreteGeneratorSet (I := I) (J := J) (A := A) (H := H) e π ρ := by
  let X : RightHilbertCorrespondence A Column := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let F : D →⋆ₐ[ℂ] Operators :=
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  let C : A → D := toeplitzCoefficientGenerator.{u, max u i, max i h} X
  let T : I → D := fun k =>
    toeplitzCreationGenerator.{u, max u i, max i h} X (wordToeplitzColumn k (1 : A))
  let G : A →⋆ₐ[ℂ] Operators := wordCoefficientRepresentation e π ρ
  let P : I → Operators := wordCreation (I := I) (H := H)
  change (F : D → Operators) '' (Set.range C ∪ Set.range T) = Set.range G ∪ Set.range P
  have hC : (F : D → Operators) ∘ C = G := funext (fun a =>
    wordToeplitzInduced_coefficient (I := I) (A := A) (J := J) (H := H) ρ hρ e π a)
  have hT : (F : D → Operators) ∘ T = P := funext (fun k =>
    wordToeplitzInduced_creation_single (I := I) (A := A) (J := J) (H := H) ρ hρ e π k)
  exact image_union_ranges (F : D → Operators) C T (G : A → Operators) P hC hT

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
-- The codomain restriction instantiates the generic closure lemma at the universal carrier.
def wordToeplitzToConcrete
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    UniversalToeplitzAlgebra.{u, max u i, max i h}
        (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ) →⋆ₐ[ℂ]
      wordConcreteToeplitzModel (I := I) (J := J) (A := A) (H := H) e π ρ :=
  let X : RightHilbertCorrespondence A Column := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let F : D →⋆ₐ[ℂ] Operators :=
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  let S : Set D := wordToeplitzLetterGenerators.{u, i, max i h} (I := I) (A := A) ρ hρ
  let G : Set Operators := wordConcreteGeneratorSet e π ρ
  let hS : Dense (StarAlgebra.adjoin ℂ S : Set D) :=
    dense_adjoin_wordToeplitzLetterGenerators.{u, i, max i h} (I := I) (A := A) ρ hρ
  let hG : (F : D → Operators) '' S = G :=
    image_wordToeplitzLetterGenerators (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  F.codRestrict (StarAlgebra.adjoin ℂ G).topologicalClosure
    (mapsTo_closedAdjoin_of_dense F S G hS hG)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
-- Keep the universal source and the norm-closed target explicit during elaboration.
theorem denseRange_wordToeplitzToConcrete
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    DenseRange (wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H) ρ hρ e π) := by
  let X : RightHilbertCorrespondence A Column := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let F : D →⋆ₐ[ℂ] Operators :=
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  let S : Set D := wordToeplitzLetterGenerators.{u, i, max i h} (I := I) (A := A) ρ hρ
  let G : Set Operators := wordConcreteGeneratorSet e π ρ
  have hS : Dense (StarAlgebra.adjoin ℂ S : Set D) :=
    dense_adjoin_wordToeplitzLetterGenerators.{u, i, max i h} (I := I) (A := A) ρ hρ
  have hG : (F : D → Operators) '' S = G :=
    image_wordToeplitzLetterGenerators (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  exact denseRange_codRestrict_closedAdjoin F S G hG
    (mapsTo_closedAdjoin_of_dense F S G hS hG)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
-- The closed-range criterion is abstract, with the concrete instances supplied here.
theorem wordToeplitzToConcrete_surjective_of_injective
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hF : Function.Injective (wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H)
      ρ hρ e π)) :
    Function.Surjective (wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H) ρ hρ e π) := by
  let K : StarSubalgebra ℂ Operators := wordConcreteToeplitzModel e π ρ
  letI : IsClosed (K : Set Operators) :=
    StarSubalgebra.isClosed_topologicalClosure (StarAlgebra.adjoin ℂ (wordConcreteGeneratorSet e π ρ))
  letI : CStarAlgebra K := StarSubalgebra.cstarAlgebra K
  let X : RightHilbertCorrespondence A Column := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let F : D →⋆ₐ[ℂ] K :=
    wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  exact surjective_of_denseRange_starAlgHom F hF
    (denseRange_wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H) ρ hρ e π)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
-- The equivalent carriers are the universal C*-algebra and its concrete closed image.
def wordToeplitzConcreteEquivOfInjective
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hF : Function.Injective (wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H)
      ρ hρ e π)) :
    UniversalToeplitzAlgebra.{u, max u i, max i h}
        (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ) ≃⋆ₐ[ℂ]
      wordConcreteToeplitzModel (I := I) (J := J) (A := A) (H := H) e π ρ :=
  StarAlgEquiv.ofBijective
    (wordToeplitzToConcrete (I := I) (A := A) (J := J) (H := H) ρ hρ e π)
    ⟨hF, wordToeplitzToConcrete_surjective_of_injective
      (I := I) (A := A) (J := J) (H := H) ρ hρ e π hF⟩

#print axioms wordToeplitzToConcrete
#print axioms denseRange_wordToeplitzToConcrete
#print axioms wordToeplitzConcreteEquivOfInjective

end Toolkit.Foundations.Operator
