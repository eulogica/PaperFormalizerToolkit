module

public import Toolkit.Foundations.Operator.UniversalToeplitzAlgebra

/-!
# Dense generators of the universal Toeplitz algebra

The coefficient and creation generators are dense under star-algebra
generation in the closed subalgebra, with its subspace topology.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

universe u v w

variable {A : Type u} {E : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E]

variable (X : RightHilbertCorrespondence A E)

def toeplitzGenerators : Set (UniversalToeplitzAlgebra.{u, v, w} X) :=
  Set.range (toeplitzCoefficientGenerator X) ∪ Set.range (toeplitzCreationGenerator X)

theorem dense_adjoin_toeplitzGenerators :
    Dense (StarAlgebra.adjoin ℂ (toeplitzGenerators.{u, v, w} X) :
      Set (UniversalToeplitzAlgebra.{u, v, w} X)) := by
  intro q
  let U := toeplitzSubalgebra.{u, v, w} X
  let S := toeplitzGenerators.{u, v, w} X
  let ambientGenerators : Set (ToeplitzAmbient.{u, v, w} X) :=
    Set.range (toeplitzCoefficientDiagonal X) ∪ Set.range (toeplitzCreationDiagonal X)
  have hS : U.subtype '' S = ambientGenerators := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht with ⟨a, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨toeplitzCoefficientGenerator X a, Or.inl ⟨a, rfl⟩, rfl⟩
      · exact ⟨toeplitzCreationGenerator X x, Or.inr ⟨x, rfl⟩, rfl⟩
  apply closure_subtype.2
  change q.1 ∈ closure ((StarAlgebra.adjoin ℂ S).map U.subtype :
    Set (ToeplitzAmbient.{u, v, w} X))
  rw [StarAlgHom.map_adjoin, hS]
  exact q.property

#print axioms dense_adjoin_toeplitzGenerators

end Toolkit.Foundations.Operator

