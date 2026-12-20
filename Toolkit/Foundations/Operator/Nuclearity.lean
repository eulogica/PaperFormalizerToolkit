module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Nuclearity for unital C*-algebras

The paper's nuclearity hypothesis is represented by the completely positive approximation
property: point-norm approximation of the identity on finite subsets through matrix algebras
by contractive completely positive maps. This is a definition, not a literature-result axiom.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

/-- The completely positive approximation property for a unital C*-algebra. -/
def NuclearCStarAlgebra (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ)
      (φ : CompletelyPositiveMap A (Matrix (Fin n) (Fin n) ℂ))
      (ψ : CompletelyPositiveMap (Matrix (Fin n) (Fin n) ℂ) A),
      (∀ a, ‖φ a‖ ≤ ‖a‖) ∧
      (∀ b, ‖ψ b‖ ≤ ‖b‖) ∧
      ∀ a, a ∈ F → ‖ψ (φ a) - a‖ < ε

end Toolkit.Foundations.Operator.Nuclearity

end
