module

public import Toolkit.Foundations.Operator.WordToeplitzConcreteMap
public import Toolkit.Foundations.Operator.WordConcreteGaugeGenerators
public import Toolkit.Foundations.Operator.WordToeplitzVacuumSeparation

/-!
# Gauge-invariant uniqueness for the word Toeplitz model

Katsura, *On C*-algebras associated with C*-correspondences*, J. Funct.
Anal. 217 (2004), Theorem 6.2, gives injectivity of the canonical map if
the representation admits a gauge action and the coefficient preimage of
the represented module compacts is zero. In the source's Definitions
2.3 and 5.8 the represented compacts are the closed linear span of the
products of a creation operator by the adjoint of a creation operator.

The target here is the concrete norm-closed generated word algebra.
The mathematical universal algebra maps to the diagonal model over the
chosen Hilbert-space universe. The word representation is a coordinate
in that universe, so its faithful universal evaluation factors through
the diagonal model. Injectivity of the canonical map follows in that
model as well. The Lean application below verifies the two hypotheses
with the word gauge action and vacuum separation.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator

universe u i j h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {J : Type j} {H : Type h}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L" => HilbertSumL2 I ℂ
local notation "W" => WordHilbertSum I H
local notation "Operators" => W →L[ℂ] W
local notation "Column" => CStarStandardColumn I A

variable (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
  (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

set_option maxHeartbeats 2000000 in
axiom katsura2004_theorem_6_2_wordToeplitzComparison :
    let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
    let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
    let K := wordConcreteToeplitzModel e π ρ
    let F : D →⋆ₐ[ℂ] K := wordToeplitzToConcrete ρ hρ e π
    (∀ a : A, wordCoefficientRepresentation e π ρ a ∈
      closure (Submodule.span ℂ (Set.range (fun p : Column × Column =>
        wordToeplitzCreation e π ρ p.1 * star (wordToeplitzCreation e π ρ p.2))) :
        Set Operators) → a = 0) →
    ∀ β : Circle →* (K ≃⋆ₐ[ℂ] K),
      (∀ z a, β z (F (toeplitzCoefficientGenerator X a)) =
        F (toeplitzCoefficientGenerator X a)) →
      (∀ z x, β z (F (toeplitzCreationGenerator X x)) =
        (z : ℂ) • F (toeplitzCreationGenerator X x)) →
      Function.Injective F

set_option maxHeartbeats 2000000 in
theorem injective_wordToeplitzToConcrete_of_faithful_vacuum (hπ : Function.Injective π) :
    Function.Injective (wordToeplitzToConcrete ρ hρ e π) := by
  let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  let F : D →⋆ₐ[ℂ] wordConcreteToeplitzModel e π ρ := wordToeplitzToConcrete ρ hρ e π
  refine katsura2004_theorem_6_2_wordToeplitzComparison ρ hρ e π ?_
    (wordConcreteGaugeAction e π ρ) ?_ ?_
  · exact wordCoefficient_eq_zero_of_mem_closed_creationSpan e π hπ ρ
  · intro z a
    let b := F (toeplitzCoefficientGenerator X a)
    apply wordConcreteGaugeAction_fixes_coefficient e π ρ z a b
    change wordToeplitzInduced ρ hρ e π (toeplitzCoefficientGenerator X a) = _
    exact wordToeplitzInduced_coefficient ρ hρ e π a
  · intro z x
    let b := F (toeplitzCreationGenerator X x)
    apply wordConcreteGaugeAction_scales_creation e π ρ z x b
    change wordToeplitzInduced ρ hρ e π (toeplitzCreationGenerator X x) = _
    exact wordToeplitzInduced_creation ρ hρ e π x

set_option maxHeartbeats 2000000 in
def wordToeplitzConcreteEquiv (hπ : Function.Injective π) :
    UniversalToeplitzAlgebra.{u, max u i, max i h} (wordToeplitzCorrespondence ρ hρ)
      ≃⋆ₐ[ℂ] wordConcreteToeplitzModel e π ρ :=
  wordToeplitzConcreteEquivOfInjective ρ hρ e π
    (injective_wordToeplitzToConcrete_of_faithful_vacuum ρ hρ e π hπ)

#print axioms injective_wordToeplitzToConcrete_of_faithful_vacuum
#print axioms wordToeplitzConcreteEquiv

end Papers.DixmierSpectra260926319v2.Certificate
