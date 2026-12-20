module

public import Toolkit.Foundations.Operator.RightHilbertModuleRankOne
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Closed spans of Hilbert-module rank-one operators

The compact operators are modeled as a norm-closed complex subspace of
bounded linear maps. For a Toeplitz representation, the corresponding
represented compact image is the closed span of its creation products.
For an injective left action, the usual covariance equation can be tested
by membership in this represented span. If the preimage of module
compacts is zero, every Toeplitz representation satisfies the test.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Module Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E]

/-- The norm closure of finite-rank Hilbert-module operators. -/
def rightHilbertModuleCompactSpan : Submodule ℂ (E →L[ℂ] E) :=
  (Submodule.span ℂ (Set.range (fun p : E × E =>
    rightHilbertModuleRankOne (A := A) p.1 p.2))).topologicalClosure

theorem rightHilbertModuleRankOne_mem_compactSpan (x y : E) :
    rightHilbertModuleRankOne (A := A) x y ∈ rightHilbertModuleCompactSpan (A := A) :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨(x, y), rfl⟩)

variable [CompleteSpace E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  {X : RightHilbertCorrespondence A E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The norm-closed span of the represented rank-one creation products. -/
def ToeplitzRepresentation.representedCompactSpan (T : ToeplitzRepresentation X H) :
    Submodule ℂ (H →L[ℂ] H) :=
  (Submodule.span ℂ (Set.range (fun p : E × E =>
    T.creation p.1 * star (T.creation p.2)))).topologicalClosure

/-- The represented compact-image test for covariance with an injective left action. -/
def ToeplitzRepresentation.IsPimsnerCovariant (T : ToeplitzRepresentation X H) : Prop :=
  ∀ a, X.leftAction a ∈ rightHilbertModuleCompactSpan (A := A) → 
    T.coefficient a ∈ T.representedCompactSpan

theorem ToeplitzRepresentation.isPimsnerCovariant_of_trivial_compact_preimage
    (T : ToeplitzRepresentation X H)
    (hX : ∀ a, X.leftAction a ∈ rightHilbertModuleCompactSpan (A := A) → a = 0) :
    T.IsPimsnerCovariant := by
  intro a ha
  rw [hX a ha, map_zero]
  exact T.representedCompactSpan.zero_mem

#print axioms rightHilbertModuleCompactSpan
#print axioms ToeplitzRepresentation.isPimsnerCovariant_of_trivial_compact_preimage

end Toolkit.Foundations.Operator
