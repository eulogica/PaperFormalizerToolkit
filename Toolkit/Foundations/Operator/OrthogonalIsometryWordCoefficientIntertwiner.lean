module

public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficient
public import Toolkit.Foundations.Operator.WordVectorCreation

/-!
# The vacuum word isometry intertwines the coefficient action

On the empty word this is the restriction of the coefficient action
to the vacuum. On a nonempty word both sides are the sum prescribed by
the leading-letter covariance. The singleton coordinate maps determine
the resulting bounded operators on the full Hilbert sum.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J A H : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : I → H →L[ℂ] H) (B : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (hself : ∀ i, (S i).adjoint * S i = 1)
  (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)

local notation "V" => orthogonalIsometryVacuum S
local notation "W" => WordHilbertSum I V
local notation "L" => HilbertSumL2 I ℂ

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))
  (hCov : ∀ a i, HasSum
    (fun j => ρ a (lp.single (E := fun _ : I => ℂ) 2 i 1) j • S j) (B a * S i))
  (e : orthogonalIsometryVacuum S ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
  (π : A →⋆ₐ[ℂ] (orthogonalIsometryVacuum S →L[ℂ] orthogonalIsometryVacuum S))
  (hπ : ∀ (a : A) (x : orthogonalIsometryVacuum S), (π a x : H) = B a x)

include hCov hπ in
theorem orthogonalIsometryWordVacuumIsometry_intertwines_coefficient (a : A) (v : W) :
    orthogonalIsometryWordVacuumIsometry S hself horth (wordCoefficientRepresentation e π ρ a v) =
      B a (orthogonalIsometryWordVacuumIsometry S hself horth v) := by
  let U := orthogonalIsometryWordVacuumIsometry S hself horth
  let P := wordCoefficientRepresentation e π ρ
  have h : U.toContinuousLinearMap.comp (P a) = (B a).comp U.toContinuousLinearMap := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro w
    apply ContinuousLinearMap.ext
    intro x
    change U (P a (lp.single (E := fun _ : List I => V) 2 w x)) =
      B a (U (lp.single (E := fun _ : List I => V) 2 w x))
    cases w with
    | nil =>
        change U (P a (wordEmptyEmbedding x)) = B a (U (wordEmptyEmbedding x))
        rw [wordCoefficientRepresentation_vacuum]
        simp only [wordEmptyEmbedding, lp.singleContinuousLinearMap_apply, U,
          orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_nil_apply, hπ]
    | cons i w =>
        let z : W := lp.single (E := fun _ : List I => V) 2 w x
        let u : L := lp.single (E := fun _ : I => ℂ) 2 i 1
        have hword : P a (wordCreation i z) = wordVectorCreation e (ρ a u) z := by
          have heq := wordCoefficientRepresentation_mul_vectorCreation e π ρ a u
          have heval := DFunLike.congr_fun heq z
          simpa only [P, u, wordVectorCreation_single, mul_apply_eq_comp] using heval
        change U (P a (lp.single (E := fun _ : List I => V) 2 (i :: w) x)) =
          B a (U (lp.single (E := fun _ : List I => V) 2 (i :: w) x))
        have hsingle : wordCreation i z = lp.single (E := fun _ : List I => V) 2 (i :: w) x := 
          wordCreation_apply_single i w x
        rw [← hsingle]
        change U (P a (wordCreation i z)) = B a (U (wordCreation i z))
        rw [hword]
        have hU (j : I) : U (wordCreation j z) = S j (U z) :=
          orthogonalIsometryWordVacuumIsometry_intertwines_creation S hself horth j z
        rw [hU i]
        have hs := (U.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ W z)).hasSum
          (hasSum_wordVectorCreation e (ρ a u))
        change HasSum (fun j => U (((ρ a u) j • wordCreation (H := V) j) z))
          (U (wordVectorCreation e (ρ a u) z)) at hs
        have hsource : HasSum (fun j => (ρ a u) j • S j (U z))
            (U (wordVectorCreation e (ρ a u) z)) := by
          simpa only [smul_apply, LinearIsometry.map_smul, hU] using hs
        have ht := (ContinuousLinearMap.apply ℂ H (U z)).hasSum (hCov a i)
        change HasSum (fun j => (ρ a u) j • S j (U z)) (B a (S i (U z))) at ht
        exact hsource.unique ht
  exact DFunLike.congr_fun h v

#print axioms orthogonalIsometryWordVacuumIsometry_intertwines_coefficient

end Toolkit.Foundations.Operator

