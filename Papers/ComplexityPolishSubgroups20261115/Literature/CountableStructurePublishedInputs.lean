module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureDirectCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationReduction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBoundednessProof
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchOrbitCollapse

/-!
# Published theorems on countable structures

The paper derives the relative clause of Theorem 7.7 from three published theorems: Friedman's
boundedness theorem (`FriedmanBoundednessStatement`), the Becker–Kechris theorem on Borel actions
(`Literature.Gao446Statement`) and the collapse of Hjorth, Kechris and Louveau
(`Literature.Gao1257SigmaCollapseStatement`). That derivation is
`CosetComplexity.isSigma_two_of_isSigma_three_of_countableStructuresClassifiability`, with the three
statements as hypotheses. The formalisation of Theorem 7.7 does not use it: the direct proof in
`CosetComplexity.relativeCountableStructureCollapse` needs none of the three theorems.

The first and the third theorem are proved, in `CountableStructures.friedmanBoundedness` and
`Literature.gaoPermOrbitSigmaCollapse`. The Becker–Kechris theorem is stated and not proved. It is
not assumed as an axiom, and it is used only as a hypothesis of the derivation above.
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.Literature

open Set CountableStructures

universe u

/-- **Friedman's boundedness theorem** for the structures of any countable language: a Borel
equivalence relation on a Polish space that is classifiable by countable structures is Borel
reducible to a relation of Friedman's hierarchy of countable level. -/
theorem friedmanBoundedness_of_classifiability {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2})
    (hClass : CountableStructuresClassifiability E) :
    ∃ a : CountableOrdinal, @BorelReducible X (friedmanLevel a.val).Carrier inferInstance
      (friedmanLevel a.val).measurableSpace E (friedmanLevel a.val).Rel :=
  friedmanBoundedness X E hEquiv hBorel
    (FriedmanBinaryRelation.borelReducible_binaryRelationIsomorphic_of_classifiability hClass)

/-- The manuscript's bounded-code reduction, derived from Friedman's boundedness theorem
(*Borel and Baire reducibility*, Theorem 1.5, pp. 64–65) and the checked translations into binary
relations and out of the Friedman hierarchy. -/
-- @node: lem:friedman-bounded-rank-coding
theorem friedmanBoundedRankCoding
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2})
    (hClass : CountableStructuresClassifiability E) :
    ∃ a : CountableOrdinal,
      BorelReducible E (fun c d : MembershipCode.BoundedCode (MembershipCode.friedmanRank a) ↦
        ∃ σ : Equiv.Perm ℕ, σ • c = d) :=
  FriedmanBinaryRelation.borelReducible_boundedOrbit_of_classifiability
    friedmanBoundedness E hEquiv hBorel hClass

/-- A Borel equivalence relation on a standard Borel space that is classifiable by countable
structures is Borel reducible to the orbit relation of a Borel action, on a standard Borel space, of
the group of all permutations of the natural numbers, and that orbit relation is Borel. -/
theorem exists_borel_permutation_orbit_target {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2})
    (hClass : CountableStructuresClassifiability E) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : MulAction (Equiv.Perm ℕ) Y),
      StandardBorelSpace Y ∧
      @Measurable _ _ (@Prod.instMeasurableSpace _ _ (borel (Equiv.Perm ℕ)) _) _
        (fun p : Equiv.Perm ℕ × Y ↦ p.1 • p.2) ∧
      MeasurableSet {p : Y × Y | ∃ σ : Equiv.Perm ℕ, σ • p.1 = p.2} ∧
      BorelReducible E fun c d : Y ↦ ∃ σ : Equiv.Perm ℕ, σ • c = d := by
  let _ := upgradeStandardBorel X
  obtain ⟨a, h⟩ := friedmanBoundedRankCoding E hEquiv hBorel hClass
  let b := MembershipCode.friedmanRank a
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel _
  have : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
  have hY : StandardBorelSpace (MembershipCode.BoundedCode b) :=
    (MembershipCode.measurableSet_valid b).standardBorel
  exact ⟨MembershipCode.BoundedCode b, inferInstance, inferInstance, hY,
    (MembershipCode.continuous_bounded_relabel b).measurable,
    MembershipCode.measurableSet_boundedOrbit b, h⟩

end Papers.ComplexityPolishSubgroups20261115.Literature

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms Literature.exists_borel_permutation_orbit_target
