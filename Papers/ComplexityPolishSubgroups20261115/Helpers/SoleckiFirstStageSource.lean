module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

/-!
# The exact published first-stage assertion

This is the published Lemma 2.3 projected from the already checked witness. Its
transitive mathematical input is the precisely registered Solecki source statement;
the proposition definition alone is never used as a proof.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

-- @env: S1
variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

/-- Sławomir Solecki (1999), *Polish group topologies*, Lemma 2.3, pp. 351–353,
in *Sets and proofs*, LMS Lecture Note Series 258, Cambridge University Press,
DOI 10.1017/CBO9781107325944.014; citation handle `cite:solecki-1999-lem-2-3`.
All clauses concern the same compatible Polish subgroup and its actual inclusion. -/
-- @node: lem:solecki-first-stage-source
lemma solecki_first_stage_source (H : PolishSubgroup G) : -- @realizes H(source Polish subgroup)
    ∃ K : PolishSubgroup G, -- @realizes K(compatible intrinsic Polish subgroup of G)
      (K.subgroup : Set G) = Solecki.firstCarrier H ∧
      BorelHierarchy.IsPi G 3 (K.subgroup : Set G) ∧
      ∃ h : H.subgroup ≤ K.subgroup,
        @Dense K.subgroup K.topology (Set.range (PolishSubgroup.inclusion h)) ∧
        ∀ A : Set G, BorelHierarchy.IsPi G 3 A → (H.subgroup : Set G) ⊆ A →
          -- @realizes A(arbitrary ambient Pi03 superset of the source subgroup)
          @IsMeagre K.subgroup K.topology {x : K.subgroup | (x : G) ∉ A} :=
  ⟨soleckiFirstPolishSubgroup H, (soleckiFirstPolishSubgroup_spec H).1,
    (soleckiFirstPolishSubgroup_spec H).2.1,
    (soleckiFirstPolishSubgroup_spec H).2.2.choose,
    (soleckiFirstPolishSubgroup_spec H).2.2.choose_spec.1,
    (soleckiFirstPolishSubgroup_spec H).2.2.choose_spec.2.1⟩

end Papers.ComplexityPolishSubgroups20261115
