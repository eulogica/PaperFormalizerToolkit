module

public import Toolkit.Foundations.Operator.WordConcreteGaugeGenerators
public import Toolkit.Foundations.Operator.WordToeplitzConcreteMap
public import Toolkit.Foundations.Operator.WordToeplitzUniqueness
public import Toolkit.Foundations.Operator.WordToeplitzVacuumSeparation

/-!
# Gauge-invariant uniqueness for the word Toeplitz model

Katsura, *On C*-algebras associated with C*-correspondences*, J. Funct.
Anal. 217 (2004), Theorem 6.2, gives injectivity of the canonical map if
the representation admits a gauge action and the coefficient preimage of
the represented module compacts is zero.

The paper uses this theorem for the word representation with a faithful
vacuum representation. This case is proved in
`Toolkit.Foundations.Operator.WordToeplitzUniqueness`, so no published
result is assumed here. The target is the concrete norm-closed generated
word algebra.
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

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)
  (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

set_option maxHeartbeats 2000000 in
/-- [The canonical map onto the concrete word algebra is injective](goal) when [the vacuum
representation is faithful](hyp:hπ). -/
theorem injective_wordToeplitzToConcrete_of_faithful_vacuum (hπ : Function.Injective π) :
    Function.Injective (wordToeplitzToConcrete ρ hρ e π) := fun x y hxy ↦
  injective_wordToeplitzInduced ρ hρ e π hπ (congrArg Subtype.val hxy)

set_option maxHeartbeats 2000000 in
def wordToeplitzConcreteEquiv (hπ : Function.Injective π) :
    UniversalToeplitzAlgebra.{u, max u i, max i h} (wordToeplitzCorrespondence ρ hρ)
      ≃⋆ₐ[ℂ] wordConcreteToeplitzModel e π ρ :=
  wordToeplitzConcreteEquivOfInjective ρ hρ e π
    (injective_wordToeplitzToConcrete_of_faithful_vacuum ρ hρ e π hπ)

#print axioms injective_wordToeplitzToConcrete_of_faithful_vacuum
#print axioms wordToeplitzConcreteEquiv

end Papers.DixmierSpectra260926319v2.Certificate
