module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureDirectCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationReduction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PermutationOrbitCollapse

/-!
# Published theorems on countable structures

The paper derives the relative clause of Theorem 7.7 from three published theorems: Friedman's
boundedness theorem (`FriedmanBoundednessStatement`), the Becker–Kechris theorem on Borel actions
(`Literature.Gao446Statement`) and the collapse of Hjorth, Kechris and Louveau
(`Literature.Gao1257SigmaCollapseStatement`). That derivation is
`CosetComplexity.isSigma_two_of_isSigma_three_of_countableStructuresClassifiability`, with the three
statements as hypotheses. The formalisation of Theorem 7.7 does not use it: the direct proof in
`CosetComplexity.relativeCountableStructureCollapse` needs none of the three theorems.

The third theorem is proved in `Literature.gaoPermOrbitSigmaCollapse`. The first two are stated and
not proved. They are not assumed as axioms, and no result depends on them except the theorems that
have them as hypotheses.
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.Literature

open CountableStructures

universe u

/-- The manuscript's bounded-code reduction, derived from Friedman's boundedness theorem
(*Borel and Baire reducibility*, Theorem 1.5, pp. 64–65), which is a hypothesis here, and the
checked translations into binary relations and out of the Friedman hierarchy. -/
-- @node: lem:friedman-bounded-rank-coding
theorem friedmanBoundedRankCoding (friedman : FriedmanBoundednessStatement.{u})
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2}) (hClass : CountableStructuresClassifiability E) :
    ∃ a : CountableOrdinal,
      BorelReducible E (fun c d : MembershipCode.BoundedCode (MembershipCode.friedmanRank a) ↦
        ∃ σ : Equiv.Perm ℕ, σ • c = d) :=
  FriedmanBinaryRelation.borelReducible_boundedOrbit_of_classifiability
    friedman E hEquiv hBorel hClass

end Papers.ComplexityPolishSubgroups20261115.Literature
