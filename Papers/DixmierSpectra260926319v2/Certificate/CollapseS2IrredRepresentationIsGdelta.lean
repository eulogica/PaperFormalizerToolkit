module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCriterionBridge
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

/-!
PF-047 corollary for §2.2 of arXiv:2609.26319v2.

This module identifies the fixed-carrier irreducible representation set with the countable
finite-vector approximation set using the separately formalized criterion bridge, then transfers
its Gδ property. The representation families and their countability are explicit hypotheses/data.
No Murphy result is restated as a new axiom here; the criterion theorem retains its separately
named source-gate dependencies.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredRepresentationIsGdelta

open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCriterionBridge

universe u v

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Under the fixed-carrier countable test-family hypotheses, the irreducible representations
are exactly those satisfying the countable finite-vector approximation condition. -/
theorem irreducibleSet_eq_countableApproximationSet
    [Nontrivial H]
    {A O V : Type*} [Countable A] [Countable O] [Countable V]
    (tests : CountableIrredTestFamilies D H A O V) :
    {π : RepOn D H | IsIrreducibleRep π} = countableApproximationSet tests := by
  ext π
  exact irreducible_iff_countableApproximationCondition tests π

/-- The fixed-carrier irreducible representation set is Gδ in the pointwise-SOT topology, under
the explicit countable test-family hypotheses. -/
theorem irreducibleSet_isGδ
    [Nontrivial H]
    {A O V : Type*} [Countable A] [Countable O] [Countable V]
    (tests : CountableIrredTestFamilies D H A O V) :
    @IsGδ (RepOn D H) (pointwiseSOTTopology D H)
      {π : RepOn D H | IsIrreducibleRep π} := by
  rw [irreducibleSet_eq_countableApproximationSet tests]
  exact countableApproximationSet_isGδ tests

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredRepresentationIsGdelta

end