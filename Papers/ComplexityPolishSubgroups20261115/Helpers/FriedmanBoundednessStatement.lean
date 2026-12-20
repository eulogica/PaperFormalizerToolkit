module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanHierarchy
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BoundedMembershipReduction

/-!
# Friedman's boundedness theorem and the membership-code reduction

Friedman, *Borel and Baire reducibility*, Fundamenta Mathematicae 164 (2000),
61–69, Theorem 1.5 (pp. 64–65), takes a Borel equivalence relation on a
Polish space and a Borel reduction to BR. It supplies a Borel reduction to
`T(α)` for some countable ordinal `α`.

On p. 62, BR is isomorphism of binary relations on ℕ, coded as subsets of
ℕ × ℕ. Here the codes are their Boolean characteristic functions with the
discrete-coordinate product topology and its Borel structure. At zero,
successor and limit stages, `friedmanLevel` gives equality on ℕ, mutual
coverage on sequences, and the tagged disjoint union, respectively.

The source theorem is an explicit proposition input to the bridge below.
The bridge composes its conclusion with the checked Friedman codes and
normalization. A reduction from structures in an arbitrary language to BR
is a separate step.
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open MembershipCode Set Topology

universe u

/-- Boolean characteristic functions of binary relations on ℕ. -/
abbrev BinaryRelationCode := ℕ × ℕ → Bool

theorem binaryRelationCode_polish : PolishSpace BinaryRelationCode := by constructor

theorem binaryRelationCode_borelSpace : BorelSpace BinaryRelationCode := inferInstance

/-- A permutation is an isomorphism when it preserves every Boolean coordinate. -/
def BinaryRelationIsomorphic (R S : BinaryRelationCode) : Prop :=
  ∃ e : Equiv.Perm ℕ, ∀ i j : ℕ, R (i, j) = S (e i, e j)

theorem binaryRelationIsomorphic_equivalence : Equivalence BinaryRelationIsomorphic where
  refl R := ⟨Equiv.refl ℕ, fun _ _ ↦ rfl⟩
  symm := by
    rintro R S ⟨e, he⟩
    refine ⟨e.symm, fun i j ↦ ?_⟩
    simpa only [Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).symm
  trans := by
    rintro R S T ⟨e, he⟩ ⟨f, hf⟩
    exact ⟨e.trans f, fun i j ↦ (he i j).trans (hf (e i) (e j))⟩

/-- The code relation is isomorphism of the subsets represented by the codes. -/
theorem binaryRelationIsomorphic_iff_preserves_relation (R S : BinaryRelationCode) :
    BinaryRelationIsomorphic R S ↔
      ∃ e : Equiv.Perm ℕ, ∀ i j : ℕ, R (i, j) = true ↔ S (e i, e j) = true := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun i j ↦ by rw [he i j]⟩
  · rintro ⟨e, he⟩
    refine ⟨e, fun i j ↦ ?_⟩
    have h := he i j
    cases hR : R (i, j) <;> cases hS : S (e i, e j) <;> simp_all

/-- The source-facing proposition for Friedman's Theorem 1.5. -/
def FriedmanBoundednessStatement : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop), Equivalence E →
    MeasurableSet {p : X × X | E p.1 p.2} →
    BorelReducible E BinaryRelationIsomorphic →
    ∃ a : CountableOrdinal,
      @BorelReducible X (friedmanLevel a.val).Carrier inferInstance
        (friedmanLevel a.val).measurableSpace E (friedmanLevel a.val).Rel

/-- Each Friedman stage reduces to the orbit relation of the permutation action
on the corresponding bounded membership-code space. -/
theorem borelReducible_friedmanLevel_boundedOrbit (a : CountableOrdinal) :
    @BorelReducible (friedmanLevel a.val).Carrier (BoundedCode (friedmanRank a))
      (friedmanLevel a.val).measurableSpace inferInstance
      (friedmanLevel a.val).Rel (fun c d ↦ ∃ σ : Equiv.Perm ℕ, σ • c = d) := by
  let : MeasurableSpace (friedmanLevel a.val).Carrier := (friedmanLevel a.val).measurableSpace
  exact borelReducible_boundedOrbit_of_rawCodes (friedmanLevel a.val).Rel (friedmanRank a)
    (friedmanRawCode a) (measurable_friedmanRawCode a) (rawValid_friedmanRawCode a)
    (friedmanLevel_rel_iff_collapse_eq a)

/-- Under Friedman's boundedness proposition, any Borel equivalence relation
with a Borel reduction to binary-relation isomorphism reduces to a bounded orbit. -/
theorem borelReducible_boundedOrbit_of_friedmanBoundedness
    (friedman : FriedmanBoundednessStatement.{u})
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : X → X → Prop) (hEquiv : Equivalence E)
    (hBorel : MeasurableSet {p : X × X | E p.1 p.2})
    (hBR : BorelReducible E BinaryRelationIsomorphic) :
    ∃ a : CountableOrdinal,
      BorelReducible E (fun c d : BoundedCode (friedmanRank a) ↦ ∃ σ : Equiv.Perm ℕ, σ • c = d) := by
  obtain ⟨a, f, hf, hReduce⟩ := friedman X E hEquiv hBorel hBR
  obtain ⟨g, hg, hNormalize⟩ := borelReducible_friedmanLevel_boundedOrbit a
  exact ⟨a, g ∘ f, hg.comp hf, fun x y ↦ (hReduce x y).trans (hNormalize (f x) (f y))⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
