module
public import Mathlib.Topology.GDelta.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

/-!
PF-047 candidate: the countable finite-vector Gδ test for irreducibility in §2.2 of
arXiv:2609.26319v2.

The three test families are explicit data: a countable norm-dense family in the algebra unit ball,
a countable family strongly dense in the operator unit ball (finite-vector formulation), and a
countable dense family of Hilbert-space vectors. This avoids inferring unit-ball density from a
dense subset of the whole algebra. The module proves that the set satisfying the paper's
countable finite-vector approximation test is Gδ in the pointwise-SOT representation space.

The equivalence of this test with irreducibility is not yet proved here. The wrapper theorem below
states that remaining bridge as an explicit hypothesis, so it must not be read as a proof that
irreducible representations are Gδ. The intended local bridge uses Murphy §4.1 Theorem 4.1.12
(irreducibility iff strong density) and §4.3 Theorem 4.3.3(3) (Kaplansky unit-ball density),
with §3.1 Theorem 3.1.6 only if the checked quotient/range lifting argument needs it. None of
these source gates is declared or consumed in this candidate. No proof of a published theorem is
reproduced here.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v w x y

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed unit ball of the represented C*-algebra, used as an explicit test family. -/
abbrev AlgebraUnitBall (D : Type u) [NormedAddCommGroup D] :=
  {a : D // ‖a‖ ≤ 1}

/-- The closed unit ball of the bounded operators on the fixed Hilbert carrier. -/
abbrev OperatorUnitBall (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :=
  {T : H →L[ℂ] H // ‖T‖ ≤ 1}

/-- Explicit countable families of contractions and vectors for the §2.2 test.

`algebraBall_dense` is density in the algebra's unit ball, `operatorBall_strongDense` is density
in the operator unit ball for the strong topology, and `vector_dense` is density in `H`. These
are separate obligations; no density in a larger ambient space is used to infer any of them. -/
structure CountableIrredTestFamilies
    (D H A O V : Type*)
    [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  algebra : A → AlgebraUnitBall D
  operator : O → OperatorUnitBall H
  vector : V → H
  algebraBall_dense : ∀ b : AlgebraUnitBall D, ∀ ε : ℝ, 0 < ε →
    ∃ a : A, ‖(algebra a).1 - b.1‖ < ε
  operatorBall_strongDense : ∀ T : OperatorUnitBall H, ∀ F : Finset H,
      ∀ ε : ℝ, 0 < ε →
      ∃ o : O, ∀ ξ ∈ F, dist ((operator o).1 ξ) (T.1 ξ) < ε
  vector_dense : DenseRange vector

variable {A O V : Type*}
  [Countable A] [Countable O] [Countable V]
  (tests : CountableIrredTestFamilies D H A O V)

/-- The open condition witnessed by one algebra contraction for one operator test, finite
vector-coordinate set, and rational-scale tolerance. -/
def finiteVectorWitnessSet (o : O) (F : Finset V) (n : ℕ) (a : A) :
    Set (RepOn D H) :=
  ⋂ ξ : {v : V // v ∈ (F : Set V)},
    {π | dist ((π (tests.algebra a).1) (tests.vector ξ.1))
        ((tests.operator o).1 (tests.vector ξ.1)) < ((n : ℝ) + 1)⁻¹}

private theorem finiteVectorWitnessSet_isOpen (o : O) (F : Finset V) (n : ℕ) (a : A) :
    @IsOpen (RepOn D H) (pointwiseSOTTopology D H)
      (finiteVectorWitnessSet tests o F n a) := by
  classical
  letI : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  unfold finiteVectorWitnessSet
  apply isOpen_iInter_of_finite
  intro ξ
  have hEval : Continuous (fun π : RepOn D H =>
      (π (tests.algebra a).1) (tests.vector ξ.1)) :=
    continuous_pointwiseSOTEval D H (tests.algebra a).1 (tests.vector ξ.1)
  have hDist : Continuous (fun π : RepOn D H =>
      dist ((π (tests.algebra a).1) (tests.vector ξ.1))
        ((tests.operator o).1 (tests.vector ξ.1))) :=
    hEval.dist continuous_const
  exact isOpen_lt hDist continuous_const

/-- Union over all algebra-unit-ball tests for a fixed operator, finite set of dense vectors,
and tolerance. -/
def finiteVectorApproxSet (o : O) (F : Finset V) (n : ℕ) : Set (RepOn D H) :=
  ⋃ a : A, finiteVectorWitnessSet tests o F n a

private theorem finiteVectorApproxSet_isOpen (o : O) (F : Finset V) (n : ℕ) :
    @IsOpen (RepOn D H) (pointwiseSOTTopology D H)
      (finiteVectorApproxSet tests o F n) := by
  letI : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  unfold finiteVectorApproxSet
  exact isOpen_iUnion fun a => finiteVectorWitnessSet_isOpen tests o F n a

/-- The countable test from §2.2: every member of a strongly dense operator-unit-ball family is
approximated on each finite subset of dense vectors, at every positive rational-scale tolerance,
by the image of a member of the algebra-unit-ball family. -/
def countableApproximationCondition (π : RepOn D H) : Prop :=
  ∀ o : O, ∀ F : Finset V, ∀ n : ℕ,
    ∃ a : A, ∀ ξ : {v : V // v ∈ (F : Set V)},
      dist ((π (tests.algebra a).1) (tests.vector ξ.1))
        ((tests.operator o).1 (tests.vector ξ.1)) < ((n : ℝ) + 1)⁻¹

/-- The subset of fixed-carrier representations satisfying the countable finite-vector test. -/
def countableApproximationSet : Set (RepOn D H) :=
  {π | countableApproximationCondition tests π}

private theorem countableApproximationSet_eq_iInter :
    countableApproximationSet tests =
      ⋂ i : O × Finset V × ℕ,
        finiteVectorApproxSet tests i.1 i.2.1 i.2.2 := by
  ext π
  simp [countableApproximationSet, countableApproximationCondition,
    finiteVectorApproxSet, finiteVectorWitnessSet]

/-- The countable finite-vector test defines a Gδ subset of the pointwise-SOT representation
space. This theorem is unconditional from the stated test data; it does not yet identify this set
with irreducible representations. -/
theorem countableApproximationSet_isGδ :
    @IsGδ (RepOn D H) (pointwiseSOTTopology D H) (countableApproximationSet tests) := by
  classical
  letI : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
  letI : Countable (Finset V) := inferInstance
  letI : Countable (O × Finset V × ℕ) := inferInstance
  rw [countableApproximationSet_eq_iInter]
  apply IsGδ.iInter_of_isOpen
  intro i
  exact finiteVectorApproxSet_isOpen tests i.1 i.2.1 i.2.2

/-- Fixed-carrier irreducibility: the only closed complex subspaces invariant under every
operator in the represented C*-algebra are `⊥` and `⊤`. The nontrivial-carrier hypothesis
matches the paper's carriers `ℂ^d` for `d ≥ 1` and `ℓ²(ℕ)`, and makes unitality imply that the
representation is nonzero. -/
def IsIrreducibleRep [Nontrivial H] (π : RepOn D H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ (a : D) (ξ : H), ξ ∈ K → π a ξ ∈ K) → K = ⊥ ∨ K = ⊤

/-- Explicitly conditional wrapper for the unfinished paper-specific bridge. The premise is the
countable-test characterization to be proved locally from the general Murphy source gates; it is
not a source axiom and this theorem does not discharge it. -/
theorem irreducibleSet_isGδ_of_countableCriterion
    [Nontrivial H]
    (hCriterion : ∀ π : RepOn D H,
      IsIrreducibleRep π ↔ countableApproximationCondition tests π) :
    @IsGδ (RepOn D H) (pointwiseSOTTopology D H) {π | IsIrreducibleRep π} := by
  have hEq : {π : RepOn D H | IsIrreducibleRep π} = countableApproximationSet tests := by
    ext π
    exact hCriterion π
  rw [hEq]
  exact countableApproximationSet_isGδ tests

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta

end
