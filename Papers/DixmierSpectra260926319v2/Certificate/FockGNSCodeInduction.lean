module

public import Papers.DixmierSpectra260926319v2.Certificate.FockGNSOutputCoordinates
public import Papers.DixmierSpectra260926319v2.Certificate.WordToeplitzIrreducibility
public import Papers.DixmierSpectra260926319v2.Certificate.WordToeplitzInductionSOT
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeEquivalence

/-!
# Borel assembly of Fock induction on representation codes

The output for every input stratum uses the fixed infinite-dimensional
Hilbert model. The fixed-stratum strong-operator continuity and the
measurable disjoint sum give the Borel map on irreducible codes.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open FockCoefficientSOT

theorem isIrreducibleRep_of_unitaryIntertwiner
    {D V W : Type*} [CStarAlgebra D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [Nontrivial W]
    (P : RepOn D V) (Q : RepOn D W) (U : V ≃ₗᵢ[ℂ] W)
    (hU : ∀ a v, U (P a v) = Q a (U v)) (hP : IsIrreducibleRep P) :
    IsIrreducibleRep Q := by
  intro K hK hstable
  let M := K.comap U.toLinearEquiv.toLinearMap
  have hMclosed : IsClosed (M : Set V) := hK.preimage U.continuous
  have hMstable (a : D) (v : V) (hv : v ∈ M) : P a v ∈ M := by
    change U v ∈ K at hv
    change U (P a v) ∈ K
    rw [hU]
    exact hstable a (U v) hv
  rcases hP M hMclosed hMstable with hbot | htop
  · left
    apply le_antisymm _ bot_le
    intro w hw
    obtain ⟨v, rfl⟩ := U.surjective w
    have hv : v ∈ M := hw
    rw [hbot, Submodule.mem_bot] at hv
    exact (Submodule.mem_bot ℂ).mpr (by rw [hv, map_zero])
  · right
    apply le_antisymm le_top
    intro w _
    obtain ⟨v, rfl⟩ := U.surjective w
    have hv : v ∈ M := by rw [htop]; trivial
    exact hv

theorem transportRepresentation_intertwines
    {D V W : Type*} [CStarAlgebra D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (U : V ≃ₗᵢ[ℂ] W) (P : RepOn D V) (a : D) (x : V) :
    U (P a x) = transportRepresentation U P a (U x) := by
  change U (P a x) = U.conjStarAlgEquiv (P a) (U x)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable (ρ : A →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)) (hρ : Function.Injective ρ)

section Induction

set_option maxHeartbeats 4000000

def fockGNSCodeAtDimension (d : Option ℕ) (π : GNSIrreducibleCode A d) :
    GNSIrreducibleCode
      (UniversalToeplitzAlgebra.{u, u, 0}
        (wordToeplitzCorrespondence (I := ℕ) (A := A) ρ hρ)) none := by
  let D := UniversalToeplitzAlgebra.{u, u, 0}
    (wordToeplitzCorrespondence (I := ℕ) (A := A) ρ hρ)
  let V := GNSModel (GNSPositiveDimensionIndex d)
  let W := WordHilbertSum ℕ V
  letI : Nontrivial V := gnsPositiveDimensionModel_nontrivial d
  letI : Nontrivial W := wordHilbertSum_nontrivial (I := ℕ) (H := V)
  letI : Nontrivial (GNSModel ℕ) := gnsPositiveDimensionModel_nontrivial none
  let e := LinearIsometryEquiv.refl ℂ V
  let P : RepOn D W := wordToeplitzInduced (I := ℕ) (A := A)
    (J := GNSPositiveDimensionIndex d) (H := V) ρ hρ e π.val
  let U : W ≃ₗᵢ[ℂ] GNSModel ℕ := fockGNSOutputEquiv d
  let Q : RepOn D (GNSModel ℕ) := transportRepresentation (D := D) U P
  have hP : IsIrreducibleRep (D := D) (H := W) P :=
    (isIrreducibleRep_wordToeplitzInduced_iff (I := ℕ) (A := A)
      (J := GNSPositiveDimensionIndex d) (H := V) ρ hρ e π.val).2 π.property
  exact ⟨Q, isIrreducibleRep_of_unitaryIntertwiner (D := D) P Q U
    (transportRepresentation_intertwines (D := D) U P) hP⟩

theorem measurable_fockGNSCodeAtDimension (d : Option ℕ) :
    Measurable (fockGNSCodeAtDimension (A := A) ρ hρ d) := by
  let D := UniversalToeplitzAlgebra.{u, u, 0}
    (wordToeplitzCorrespondence (I := ℕ) (A := A) ρ hρ)
  let V := GNSModel (GNSPositiveDimensionIndex d)
  let W := WordHilbertSum ℕ V
  letI : TopologicalSpace (RepOn A V) := pointwiseSOTTopology A V
  letI : TopologicalSpace (RepOn D (GNSModel ℕ)) := pointwiseSOTTopology D (GNSModel ℕ)
  letI : MeasurableSpace (RepOn A V) := @borel _ (pointwiseSOTTopology A V)
  letI : MeasurableSpace (RepOn D (GNSModel ℕ)) :=
    @borel _ (pointwiseSOTTopology D (GNSModel ℕ))
  letI : BorelSpace (RepOn A V) := ⟨rfl⟩
  letI : BorelSpace (RepOn D (GNSModel ℕ)) := ⟨rfl⟩
  let e := LinearIsometryEquiv.refl ℂ V
  let U : W ≃ₗᵢ[ℂ] GNSModel ℕ := fockGNSOutputEquiv d
  let F (π : RepOn A V) : RepOn D (GNSModel ℕ) :=
    transportRepresentation (D := D) (H := W) (K := GNSModel ℕ) U
      (wordToeplitzInduced (I := ℕ) (A := A) (J := GNSPositiveDimensionIndex d)
        (H := V) ρ hρ e π)
  have hF : Continuous F :=
    continuous_wordToeplitzInduced_transport (I := ℕ) (A := A) (J := GNSPositiveDimensionIndex d)
      (H := V) (K := GNSModel ℕ) e ρ hρ U
  have hcoe : Measurable (Subtype.val : GNSIrreducibleCode A d → RepOn A V) :=
    measurable_subtype_coe
  have hmeas : Measurable (fun π : GNSIrreducibleCode A d => F π.val) :=
    hF.measurable.comp hcoe
  exact hmeas.subtype_mk (h := fun π => (fockGNSCodeAtDimension (A := A) ρ hρ d π).property)

/-- Induce each input code and place it in the fixed infinite output summand. -/
def fockGNSCodeInduction (π : GNSIrreducibleCodeSum A) :
    GNSIrreducibleCodeSum
      (UniversalToeplitzAlgebra.{u, u, 0}
        (wordToeplitzCorrespondence (I := ℕ) (A := A) ρ hρ)) :=
  ⟨none, fockGNSCodeAtDimension (A := A) ρ hρ π.1 π.2⟩

theorem measurable_fockGNSCodeInduction :
    Measurable (fockGNSCodeInduction (A := A) ρ hρ) := by
  let D := UniversalToeplitzAlgebra.{u, u, 0}
    (wordToeplitzCorrespondence (I := ℕ) (A := A) ρ hρ)
  refine measurable_gnsIrreducibleCodeSum_of_fibers (A := A) (Y := GNSIrreducibleCodeSum D)
    (fockGNSCodeInduction (A := A) ρ hρ) ?_
  intro d
  exact (measurable_gnsIrreducibleCode_inclusion (A := D) none).comp
    (measurable_fockGNSCodeAtDimension (A := A) ρ hρ d)

end Induction

#print axioms measurable_fockGNSCodeInduction

end Papers.DixmierSpectra260926319v2.Certificate

