module

public import Papers.DixmierSpectra260926319v2.Certificate.FockGNSCodeInduction
public import Toolkit.Foundations.Operator.WordToeplitzInducedUnitary
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# The Fock map preserves and reflects unitary equivalence of codes

Conjugation to the fixed output carrier preserves the intertwiner test.
The word-model criterion therefore gives a reduction on the entire
measurable sum of irreducible input codes.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace FockCoefficientSOT

theorem transportRepresentation_unitaryEquiv_iff
    {D V W K : Type*} [CStarAlgebra D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : V ≃ₗᵢ[ℂ] K) (F : W ≃ₗᵢ[ℂ] K) (P : RepOn D V) (Q : RepOn D W) :
    (∃ U : K ≃ₗᵢ[ℂ] K, ∀ a v, U (transportRepresentation E P a v) =
      transportRepresentation F Q a (U v)) ↔
    ∃ U : V ≃ₗᵢ[ℂ] W, ∀ a v, U (P a v) = Q a (U v) := by
  constructor
  · rintro ⟨U, h⟩
    refine ⟨(E.trans U).trans F.symm, fun a v => ?_⟩
    apply F.injective
    change F (F.symm (U (E (P a v)))) = F (Q a (F.symm (U (E v))))
    rw [F.apply_symm_apply, transportRepresentation_intertwines E P, h,
      transportRepresentation_intertwines F Q, F.apply_symm_apply]
  · rintro ⟨U, h⟩
    refine ⟨(E.symm.trans U).trans F, fun a v => ?_⟩
    change F (U (E.symm (transportRepresentation E P a v))) =
      transportRepresentation F Q a (F (U (E.symm v)))
    have he : E.symm (transportRepresentation E P a v) = P a (E.symm v) := by
      apply E.injective
      rw [E.apply_symm_apply, transportRepresentation_intertwines E P, E.apply_symm_apply]
    rw [he, h, transportRepresentation_intertwines F Q]

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => GNSModel ℕ

variable (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)

local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) Unit (wordToeplitzCorrespondence ρ hρ)

set_option maxHeartbeats 1000000 in
-- Comparing the two universal algebras unfolds large definitions.
theorem fockGNSCodeInduction_unitaryEquivalent_iff (π σ : GNSIrreducibleCodeSum A) :
    GNSCodeUnitaryEquivalent (fockGNSCodeInduction ρ hρ π) (fockGNSCodeInduction ρ hρ σ) ↔
      GNSCodeUnitaryEquivalent π σ := by
  let E := fockGNSOutputEquiv π.1
  let F := fockGNSOutputEquiv σ.1
  let eπ := LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex π.1))
  let eσ := LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex σ.1))
  let P := wordToeplitzInduced ρ hρ eπ π.2.val
  let Q := wordToeplitzInduced ρ hρ eσ σ.2.val
  change (∃ U : L ≃ₗᵢ[ℂ] L, ∀ (a : D) (v : L), U (transportRepresentation E P a v) =
      transportRepresentation F Q a (U v)) ↔ _
  exact (transportRepresentation_unitaryEquiv_iff E F P Q).trans
    (wordToeplitzInduced_unitaryEquiv_iff ρ hρ eπ eσ π.2.val σ.2.val)

#print axioms fockGNSCodeInduction_unitaryEquivalent_iff

end Papers.DixmierSpectra260926319v2.Certificate

