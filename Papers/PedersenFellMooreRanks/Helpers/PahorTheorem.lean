module

public import Papers.PedersenFellMooreRanks.Helpers.CompactRestrictionDimension
public import Papers.PedersenFellMooreRanks.Helpers.LocallyConstantDimension
public import Papers.PedersenFellMooreRanks.Helpers.PahorHomogeneousDimensionReading

/-!
# Pahor's theorem

Let H be a second countable locally compact group of type I with a compact normal subgroup K such
that H/K is abelian. Then the dimension is a locally constant function on the unitary dual of H,
and the group C*-algebra of H is a c₀ direct sum of homogeneous C*-algebras (Pahor, The structure
of certain group C*-algebras, 1993, Lemma 1, Theorem 2 and Corollary 4).

The first part holds without the hypotheses that H is second countable and of type I, and is proved
in `CompactRestrictionDimension`. The second part follows from it in `LocallyConstantDimension`.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set

/-- Pahor (1993), The structure of certain group C*-algebras, Lemma 1, Theorem 2 and Corollary 4,
DOI 10.1017/S0004972700012375. [The full Pahor assertion holds](goal): the unitary dual has a
partition into open sets of constant dimension, and the group C*-algebra has a homogeneous
c₀ decomposition. -/
-- @quoted-node: thm:pahor
theorem pahor_full_c0_source : pahorFullC0Statement.{u} := by
  have hopen (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] (K : Subgroup H) [K.Normal]
      (h : Assumptions.pahor_group H K) (d : ℕ∞) :
      IsOpen {t : UnitaryDual H | groupDimension H t = d} :=
    isOpen_groupDimension_fiber h.2.2.1 h.2.2.2 d
  refine ⟨fun H _ _ _ _ _ K _ h ↦ ⟨ULift.{u + 1} ℕ∞, fun i ↦ {t | groupDimension H t = i.down},
    fun i ↦ hopen H K h i.down, fun i j hij ↦ ?_, ?_, fun i ↦ ⟨i.down, fun t ht ↦ ht⟩⟩,
    fun H _ _ _ _ _ K _ h ↦ nonempty_homogeneousC0Decomposition h.2.1 fun d ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun t ht ht' ↦ hij (ULift.ext _ _ (ht.symm.trans ht'))
  · exact Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ⟨⟨groupDimension H t⟩, rfl⟩
  · obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists H
    rw [← e.isOpen_preimage]
    convert hopen H K h d using 1
    ext t
    exact Eq.congr_left (pahorIntegratedDual_dimension H e he t).symm

/-- [Every second-countable Type I locally compact Hausdorff group with a compact
normal subgroup and abelian quotient has a unitary dual partitioned into disjoint
open sets of constant representation dimension, possibly infinite](goal). -/
theorem pahor_open_partition_projection : CitedClaims.pahorStatement.{u} :=
  pahor_full_c0_source.1

/-- [The full Pahor assertion holds: every second-countable Type I locally compact
Hausdorff group with a compact normal subgroup and abelian quotient has both an open
constant-dimension partition of its unitary dual and a homogeneous c₀ decomposition
of its full group C*-algebra](goal). -/
-- @node: helper:cited-pahor-full-proof
-- @quoted-node: thm:pahor
theorem pahorFullC0Statement_holds : pahorFullC0Statement.{u} := pahor_full_c0_source

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [the full group C*-algebra of H admits a homogeneous
c₀ decomposition](goal). -/
theorem pahor_homogeneous_c0 (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal] (h : Assumptions.pahor_group H K) :
    Nonempty (HomogeneousC0Decomposition (GroupAlgebra H)) :=
  pahor_full_c0_source.2 H K h

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [existence of a homogeneous c₀ decomposition of its full
group C*-algebra is equivalent to existence of a disjoint open partition of its
unitary dual into sets of constant representation dimension](goal).

Both sides hold under these hypotheses. For the general statement, that a C*-algebra of type I has
a homogeneous c₀ decomposition when its dimension is locally constant, see
`nonempty_homogeneousC0Decomposition`. -/
-- @node: helper:pahor-algebraic-spectral-equivalence
theorem pahor_c0_iff_open_partition (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal] (h : Assumptions.pahor_group H K) :
    Nonempty (HomogeneousC0Decomposition (GroupAlgebra H)) ↔ PahorOpenDimensionPartition H :=
  ⟨fun _ ↦ pahor_open_partition_projection H K h, fun _ ↦ pahor_homogeneous_c0 H K h⟩

/-- If [H is second countable and Type I, K is compact, and H modulo K is
abelian](hyp:h), then [its full group C*-algebra has a homogeneous c₀ decomposition
with an integrated-form dual identification preserving dimensions and matching each
summand's representation dimensions with the corresponding group dimensions](goal). -/
-- @node: helper:pahor-realized-decomposition-from-source
lemma pahorHomogeneousDimensionRealization_of_pahor (H : Type u) [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : Subgroup H) [K.Normal]
    (h : Assumptions.pahor_group H K) :
    ∃ D : HomogeneousC0Decomposition (GroupAlgebra H),
      Nonempty (PahorHomogeneousDimensionRealization H D) := by
  obtain ⟨D⟩ := pahor_homogeneous_c0 H K h
  exact ⟨D, pahorHomogeneousDimensionRealization_exists H D⟩

end Papers.PedersenFellMooreRanks
