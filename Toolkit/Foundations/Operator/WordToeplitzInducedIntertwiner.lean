module

public import Toolkit.Foundations.Operator.WordToeplitzInduction
public import Toolkit.Foundations.Operator.WordToeplitzRowIntertwiner
public import Toolkit.Foundations.Operator.ToeplitzDenseGenerators
public import Toolkit.Foundations.Operator.DenseStarGeneratorIntertwiner

/-!
# Intertwiners of word Toeplitz induction

The universal generators recover the concrete word operators. Finite-row
approximation and dense generation extend the corresponding intertwiner
equations to all elements of the universal algebra.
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
theorem wordToeplitzInduced_intertwiner_iff (T : WordHilbertSum I H →L[ℂ] WordHilbertSum I K) :
    (∀ a : UniversalToeplitzAlgebra.{u, max u i, max i h}
        (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ),
      ∀ v : WordHilbertSum I H,
        T (wordToeplitzInduced (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π a v) =
          wordToeplitzInduced (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ a (T v)) ↔
    ∃ R : H →L[ℂ] K, T = wordPointwise (I := I) R ∧ ∀ a v, R (π a v) = σ a (R v) := by
  let X : RightHilbertCorrespondence A (CStarStandardColumn I A) :=
    wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let P : D →⋆ₐ[ℂ] (WordHilbertSum I H →L[ℂ] WordHilbertSum I H) :=
    wordToeplitzInduced (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π
  let Q : D →⋆ₐ[ℂ] (WordHilbertSum I K →L[ℂ] WordHilbertSum I K) :=
    wordToeplitzInduced (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ
  let coefGen : A → D := toeplitzCoefficientGenerator.{u, max u i, max i h} X
  let creGen : CStarStandardColumn I A → D := toeplitzCreationGenerator.{u, max u i, max i h} X
  let singleGen : I → D := fun n => creGen (wordToeplitzColumn n (1 : A))
  let B : A →⋆ₐ[ℂ] (WordHilbertSum I H →L[ℂ] WordHilbertSum I H) :=
    wordCoefficientRepresentation (I := I) (A := A) (J := J₀) (H := H) e π ρ
  let C : A →⋆ₐ[ℂ] (WordHilbertSum I K →L[ℂ] WordHilbertSum I K) :=
    wordCoefficientRepresentation (I := I) (A := A) (J := J₁) (H := K) f σ ρ
  let M : CStarStandardColumn I A →L[ℂ] (WordHilbertSum I H →L[ℂ] WordHilbertSum I H) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) B
  let N : CStarStandardColumn I A →L[ℂ] (WordHilbertSum I K →L[ℂ] WordHilbertSum I K) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := K) C
  have hPcoef (a : A) : P (coefGen a) = B a :=
    wordToeplitzInduced_coefficient (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π a
  have hQcoef (a : A) : Q (coefGen a) = C a :=
    wordToeplitzInduced_coefficient (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ a
  have transport
      {P₁ P₂ : WordHilbertSum I H →L[ℂ] WordHilbertSum I H}
      {Q₁ Q₂ : WordHilbertSum I K →L[ℂ] WordHilbertSum I K}
      (hp : P₁ = P₂) (hq : Q₁ = Q₂)
      (U : WordHilbertSum I H →L[ℂ] WordHilbertSum I K) (v : WordHilbertSum I H)
      (hv : U (P₁ v) = Q₁ (U v)) : U (P₂ v) = Q₂ (U v) :=
    (congrArg (fun p : WordHilbertSum I H →L[ℂ] WordHilbertSum I H => U (p v)) hp).symm.trans
      (hv.trans (congrArg (fun q : WordHilbertSum I K →L[ℂ] WordHilbertSum I K => q (U v)) hq))
  change (∀ (a : D) (v : WordHilbertSum I H), T (P a v) = Q a (T v)) ↔
    ∃ R : H →L[ℂ] K, T = wordPointwise (I := I) R ∧ ∀ a v, R (π a v) = σ a (R v)
  constructor
  · intro hinter
    have hPsingle (n : I) : P (singleGen n) = wordCreation (I := I) (H := H) n :=
      wordToeplitzInduced_creation_single (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π n
    have hQsingle (n : I) : Q (singleGen n) = wordCreation (I := I) (H := K) n :=
      wordToeplitzInduced_creation_single (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ n
    apply (wordCoefficientIntertwiner_iff (I := I) (A := A) (H := H) (K := K) e f π σ ρ T).mp
    refine ⟨?_, ?_, ?_⟩
    · intro n v
      exact transport (hPsingle n) (hQsingle n) T v (hinter (singleGen n) v)
    · intro n v
      have hp : P (star (singleGen n)) = (wordCreation (I := I) (H := H) n).adjoint :=
        (map_star P (singleGen n)).trans
          ((congrArg star (hPsingle n)).trans (ContinuousLinearMap.star_eq_adjoint _))
      have hq : Q (star (singleGen n)) = (wordCreation (I := I) (H := K) n).adjoint :=
        (map_star Q (singleGen n)).trans
          ((congrArg star (hQsingle n)).trans (ContinuousLinearMap.star_eq_adjoint _))
      exact transport hp hq T v (hinter (star (singleGen n)) v)
    · intro a v
      exact transport (hPcoef a) (hQcoef a) T v (hinter (coefGen a) v)
  · rintro ⟨R, rfl, hR⟩
    let U : WordHilbertSum I H →L[ℂ] WordHilbertSum I K := wordPointwise (I := I) R
    have hPcre (x : CStarStandardColumn I A) : P (creGen x) = M x :=
      wordToeplitzInduced_creation (I := I) (A := A) (J := J₀) (H := H) ρ hρ e π x
    have hQcre (x : CStarStandardColumn I A) : Q (creGen x) = N x :=
      wordToeplitzInduced_creation (I := I) (A := A) (J := J₁) (H := K) ρ hρ f σ x
    let generators : Set D := Set.range coefGen ∪ Set.range creGen
    have hdense : Dense (StarAlgebra.adjoin ℂ generators : Set D) :=
      dense_adjoin_toeplitzGenerators.{u, max u i, max i h} X
    change ∀ (a : D) (v : WordHilbertSum I H), U (P a v) = Q a (U v)
    refine intertwines_of_dense_starGenerators (A := D)
      (H := WordHilbertSum I H) (K := WordHilbertSum I K) P Q U
      (S := generators) hdense ?_ ?_
    · intro g hg v
      change g ∈ Set.range coefGen ∪ Set.range creGen at hg
      rcases hg with ⟨a, rfl⟩ | ⟨x, rfl⟩
      · have hv : U (B a v) = C a (U v) :=
          wordPointwise_coefficient (I := I) (A := A) (H := H) (K := K) e f π σ ρ R hR a v
        exact transport (hPcoef a).symm (hQcoef a).symm U v hv
      · have hv : U (M x v) = N x (U v) :=
          wordPointwise_intertwines_completedRow (I := I) (A := A) (H := H) (K := K)
            e f π σ ρ R hR x v
        exact transport (hPcre x).symm (hQcre x).symm U v hv
    · intro g hg v
      change g ∈ Set.range coefGen ∪ Set.range creGen at hg
      rcases hg with ⟨a, rfl⟩ | ⟨x, rfl⟩
      · have hp : P (star (coefGen a)) = B (star a) :=
          (map_star P (coefGen a)).trans ((congrArg star (hPcoef a)).trans (map_star B a).symm)
        have hq : Q (star (coefGen a)) = C (star a) :=
          (map_star Q (coefGen a)).trans ((congrArg star (hQcoef a)).trans (map_star C a).symm)
        have hv : U (B (star a) v) = C (star a) (U v) :=
          wordPointwise_coefficient (I := I) (A := A) (H := H) (K := K)
            e f π σ ρ R hR (star a) v
        exact transport hp.symm hq.symm U v hv
      · have hp : P (star (creGen x)) = star (M x) :=
          (map_star P (creGen x)).trans (congrArg star (hPcre x))
        have hq : Q (star (creGen x)) = star (N x) :=
          (map_star Q (creGen x)).trans (congrArg star (hQcre x))
        have hv : U ((star (M x)) v) = (star (N x)) (U v) :=
          wordPointwise_intertwines_completedRow_star (I := I) (A := A) (H := H) (K := K)
            e f π σ ρ R hR x v
        exact transport hp.symm hq.symm U v hv

#print axioms wordToeplitzInduced_intertwiner_iff

end Toolkit.Foundations.Operator
