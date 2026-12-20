module

public import Papers.DixmierSpectra260926319v2.Certificate.IrreducibleCommutingIdempotents
public import Toolkit.Foundations.Operator.WordToeplitzInducedIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordPointwiseEquivalence

/-!
# Irreducibility under word Toeplitz induction

The induced commutant is the pointwise image of the coefficient
commutant. The pointwise map is an injective unital algebra map, so it
preserves and reflects the triviality of commuting idempotents.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta

private theorem isIrreducibleRep_iff_of_full_intertwiner
    {A D H K : Type*} [CStarAlgebra A] [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    (π : RepOn A H) (P : RepOn D K)
    (Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (hΦ : Function.Injective Φ)
    (hIntertwiner : ∀ T : K →L[ℂ] K,
      (∀ (a : D) (v : K), T (P a v) = P a (T v)) ↔
        ∃ R : H →L[ℂ] H, T = Φ R ∧ ∀ a v, R (π a v) = π a (R v)) :
    IsIrreducibleRep P ↔ IsIrreducibleRep π := by
  rw [isIrreducibleRep_iff_commuting_idempotents P, isIrreducibleRep_iff_commuting_idempotents π]
  constructor
  · intro hP R hR hcomm
    let T := Φ R
    have hTcomm : ∀ a v, T (P a v) = P a (T v) :=
      (hIntertwiner T).2 ⟨R, rfl, hcomm⟩
    have hRmul : R * R = R := ContinuousLinearMap.ext hR
    have hTmul : T * T = T := by
      change Φ R * Φ R = Φ R
      rw [← map_mul, hRmul]
    have hT (v : K) : T (T v) = T v := DFunLike.congr_fun hTmul v
    rcases hP T hT hTcomm with hzero | hone
    · left
      exact hΦ (hzero.trans (map_zero Φ).symm)
    · right
      exact hΦ (hone.trans (map_one Φ).symm)
  · intro hπ T hT hcomm
    obtain ⟨R, heq, hRcomm⟩ := (hIntertwiner T).1 hcomm
    have hTmul : T * T = T := ContinuousLinearMap.ext hT
    have hRmul : R * R = R := hΦ (by rw [map_mul, ← heq, hTmul])
    have hR (v : H) : R (R v) = R v := DFunLike.congr_fun hRmul v
    rcases hπ R hR hRcomm with hzero | hone
    · left
      rw [heq, hzero, map_zero]
    · right
      rw [heq, hone, map_one]

universe u i j h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type h} {J : Type j}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

local notation "W" => WordHilbertSum I H
local notation "L" => HilbertSumL2 I ℂ

instance wordHilbertSum_nontrivial : Nontrivial W := by
  have h : Function.LeftInverse (wordEmptyEmbedding (I := I) (H := H)).adjoint
      (wordEmptyEmbedding (I := I) (H := H)) :=
    wordEmptyEmbedding_adjoint_leftInverse (I := I) (H := H)
  exact h.injective.nontrivial

private theorem wordAmplify_injective :
    Function.Injective (l2AmplifyStarAlgHom (E := H) (List I)) := by
  intro R S h
  apply ContinuousLinearMap.ext
  intro v
  let ev : H →L[ℂ] W := wordEmptyEmbedding
  have hv := congrArg (fun T : W →L[ℂ] W => T (ev v) []) h
  change l2Amplify (List I) R (ev v) [] = l2Amplify (List I) S (ev v) [] at hv
  simpa only [l2Amplify_apply, ev, wordEmptyEmbedding, lp.singleContinuousLinearMap_apply,
    lp.single_apply_self] using hv

set_option maxHeartbeats 2000000 in
-- Only the instantiation of the abstract commutant comparison elaborates the universal carrier.
theorem isIrreducibleRep_wordToeplitzInduced_iff
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : RepOn A H) :
    let D := UniversalToeplitzAlgebra.{u, max u i, max i h}
      (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ)
    letI : Nontrivial W := wordHilbertSum_nontrivial (I := I) (H := H)
    let P : RepOn D W := wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
    IsIrreducibleRep P ↔ IsIrreducibleRep π := by
  let X : RightHilbertCorrespondence A (CStarStandardColumn I A) :=
    wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  letI : Nontrivial W := wordHilbertSum_nontrivial (I := I) (H := H)
  let P : RepOn D W := wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  let Φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (W →L[ℂ] W) := l2AmplifyStarAlgHom (E := H) (List I)
  change IsIrreducibleRep (D := D) (H := W) P ↔ IsIrreducibleRep π
  exact isIrreducibleRep_iff_of_full_intertwiner (D := D) (K := W) π P Φ
    (wordAmplify_injective (I := I) (H := H))
    (fun T => wordToeplitzInduced_intertwiner_iff
      (I := I) (A := A) (J₀ := J) (J₁ := J) (H := H) (K := H) ρ hρ e e π π T)

#print axioms isIrreducibleRep_wordToeplitzInduced_iff

end Papers.DixmierSpectra260926319v2.Certificate

