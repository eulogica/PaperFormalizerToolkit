module

public import Toolkit.Foundations.Operator.WordToeplitzInducedIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordPointwiseEquivalence

/-!
# Unitary equivalence under word Toeplitz induction

The full intertwiner formula and the empty-word coordinate show that
word Toeplitz induction preserves and reflects unitary equivalence
across the different input Hilbert spaces.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

universe u i j k h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H K : Type h} {J₀ : Type j} {J₁ : Type k}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))
  (hρ : Function.Injective ρ)
  (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J₀ ℂ) (f : K ≃ₗᵢ[ℂ] HilbertSumL2 J₁ ℂ)
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))

set_option maxHeartbeats 4000000 in
theorem wordToeplitzInduced_unitaryEquiv_iff :
    (∃ U : WordHilbertSum I H ≃ₗᵢ[ℂ] WordHilbertSum I K,
      ∀ a : UniversalToeplitzAlgebra.{u, max u i, max i h}
          (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ),
        ∀ v : WordHilbertSum I H,
          U (wordToeplitzInduced (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π a v) =
            wordToeplitzInduced (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ a (U v)) ↔
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a v, V (π a v) = σ a (V v) := by
  let X : RightHilbertCorrespondence A (CStarStandardColumn I A) :=
    wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let P : D →⋆ₐ[ℂ] (WordHilbertSum I H →L[ℂ] WordHilbertSum I H) :=
    wordToeplitzInduced (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π
  let Q : D →⋆ₐ[ℂ] (WordHilbertSum I K →L[ℂ] WordHilbertSum I K) :=
    wordToeplitzInduced (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ
  change (∃ U : WordHilbertSum I H ≃ₗᵢ[ℂ] WordHilbertSum I K,
      ∀ (a : D) (v : WordHilbertSum I H), U (P a v) = Q a (U v)) ↔
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a v, V (π a v) = σ a (V v)
  constructor
  · rintro ⟨U, hU⟩
    let T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K :=
      U.toLinearIsometry.toContinuousLinearMap
    have hT (a : D) (v : WordHilbertSum I H) : T (P a v) = Q a (T v) := by
      change U (P a v) = Q a (U v)
      exact hU a v
    obtain ⟨R, hR, hinter⟩ :=
      (wordToeplitzInduced_intertwiner_iff (I := I) (A := A) (H := H) (K := K)
        ρ hρ e f π σ T).mp hT
    have hi : Isometry (wordPointwise (I := I) R) := by
      rw [← hR]
      exact U.isometry
    have hs : Function.Surjective (wordPointwise (I := I) R) := by
      rw [← hR]
      exact U.surjective
    let V : H ≃ₗᵢ[ℂ] K := wordPointwiseVacuumEquiv (I := I) R hi hs
    have hV (v : H) : V v = R v := wordPointwiseVacuumEquiv_apply (I := I) R hi hs v
    refine ⟨V, fun a v => ?_⟩
    exact (hV (π a v)).trans ((hinter a v).trans (congrArg (fun w : K => σ a w) (hV v).symm))
  · rintro ⟨V, hV⟩
    let R : H →L[ℂ] K := V.toLinearIsometry.toContinuousLinearMap
    let T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K := wordPointwise (I := I) R
    have hR (a : A) (v : H) : R (π a v) = σ a (R v) := by
      change V (π a v) = σ a (V v)
      exact hV a v
    have hinter (a : D) (v : WordHilbertSum I H) : T (P a v) = Q a (T v) :=
      (wordToeplitzInduced_intertwiner_iff (I := I) (A := A) (H := H) (K := K)
        ρ hρ e f π σ T).mpr ⟨R, rfl, hR⟩ a v
    let U : WordHilbertSum I H ≃ₗᵢ[ℂ] WordHilbertSum I K := wordPointwiseEquiv (I := I) V
    have hU (v : WordHilbertSum I H) : U v = T v := wordPointwiseEquiv_apply (I := I) V v
    refine ⟨U, fun a v => ?_⟩
    exact (hU (P a v)).trans
      ((hinter a v).trans (congrArg (fun w : WordHilbertSum I K => Q a w) (hU v).symm))

#print axioms wordToeplitzInduced_unitaryEquiv_iff

end Toolkit.Foundations.Operator

