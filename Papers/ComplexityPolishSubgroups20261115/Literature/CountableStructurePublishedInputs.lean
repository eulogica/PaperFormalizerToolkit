module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationReduction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GaoPolishActionTopologyStatement
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureSigmaCollapse
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRelativeCollapse

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.Literature

open CountableStructures PotentialOrbitComplexity

universe u v

/-- Friedman, *Borel and Baire reducibility*, Theorem 1.5, pp. 64–65.
The target is the published recursive hierarchy `T(α)`. -/
axiom friedmanBoundedness : FriedmanBoundednessStatement.{u}

/-- Becker–Kechris, as stated in Gao, *Invariant Descriptive Set Theory*,
Theorem 4.4.6, p. 113. -/
axiom gaoPolishBorelAction : Gao446Statement.{u, v}

/-- Hjorth–Kechris–Louveau, as stated in Gao, *Invariant Descriptive Set Theory*,
Theorem 12.5.7 (i)–(ii), pp. 296–297. -/
axiom gaoPermOrbitSigmaCollapse : Gao1257SigmaCollapseStatement.{v}

/-- The manuscript's bounded-code reduction, proved from the exact source statement and the
checked translations into binary relations and out of the Friedman hierarchy. -/
-- @node: lem:friedman-bounded-rank-coding
theorem friedmanBoundedRankCoding
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2}) (hClass : CountableStructuresClassifiability E) :
    ∃ a : CountableOrdinal,
      BorelReducible E (fun c d : MembershipCode.BoundedCode (MembershipCode.friedmanRank a) ↦
        ∃ σ : Equiv.Perm ℕ, σ • c = d) :=
  FriedmanBinaryRelation.borelReducible_boundedOrbit_of_classifiability
    friedmanBoundedness E hEquiv hBorel hClass

-- @node: lem:polish-topology-for-borel-action
theorem beckerKechrisTopology : Gao446Statement.{u, v} := gaoPolishBorelAction

-- @node: lem:countable-structures-additive-collapse
theorem hklCountableAdditiveCollapse
    (X : Type v) [TopologicalSpace X] [PolishSpace X] [MulAction (Equiv.Perm ℕ) X]
    [ContinuousSMul (Equiv.Perm ℕ) X] :
    PotentialComplexity.Sigma 3 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) →
      PotentialComplexity.Sigma 2 (orbitRelation (G := Equiv.Perm ℕ) (X := X)) :=
  (gaoPermOrbitSigmaCollapse X).mpr

end Papers.ComplexityPolishSubgroups20261115.Literature

namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open BorelHierarchy CountableStructures Literature

/-- The two equivalent conclusions of the relative clause of Theorem 7.7, using the
precisely identified published source inputs. -/
theorem relativeCountableStructureCollapse
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup))
    (hN : @IsSigma K.subgroup K.topology 3 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)) :
    @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) ∧
      intrinsicCosetBorelIndex hNK ≤ FractionalOrdinal.half CountableOrdinal.zero := by
  have h := isSigma_two_of_isSigma_three_of_countableStructuresClassifiability
    friedmanBoundedness gaoPolishBorelAction gaoPermOrbitSigmaCollapse hNK hAmbient hN
  exact ⟨h, (intrinsicCosetBorelIndex_le_half_iff hNK).mpr h⟩

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
