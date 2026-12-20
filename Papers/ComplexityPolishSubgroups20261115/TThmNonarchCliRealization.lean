module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.PowerBaseRealization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ClosedEmbeddingPolishSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountablePowerClosedEmbedding
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchPositiveFractionalExamples
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology SequenceGroups FractionalOrdinal CosetComplexity

local instance discretePolishSpace {G : Type*} [Group G] [t : TopologicalSpace G]
    [DiscreteTopology G] [Countable G] : PolishSpace G where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
  toIsCompletelyMetrizableSpace :=
    ⟨⟨nonarchDiscreteGroupMetric, nonarchDiscreteGroupMetric_topology t,
      nonarchDiscreteGroupMetric_complete⟩⟩

/-- Every whole or half index is realized by a nonopen, non-Archimedean
CLI Polish subgroup of the natural-number power of a nontrivial countable
discrete group. The group itself may be noncommutative. -/
-- @node: thm:thm-nonarch-cli-realization
theorem thm_nonarch_cli_realization {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] [Nontrivial G] (ξ : FractionalOrdinal)
    (hξ : ∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) :
    ∃ N : PolishSubgroup (ℕ → G), ¬ IsOpen (N.subgroup : Set (ℕ → G)) ∧
      @NonarchimedeanGroup N.subgroup _ N.topology ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
      cosetBorelIndex N = ξ := by
  by_cases hBase : ξ = whole CountableOrdinal.zero ∨ ξ = half CountableOrdinal.zero
  · exact PowerRealization.exists_natPower_baseExample ξ hBase
  have hPositive : (∃ a : CountableOrdinal, a.val ≠ 0 ∧ ξ = whole a) ∨
      ∃ a : CountableOrdinal, ξ = half a := by
    obtain ⟨a, ha | ha⟩ := hξ
    · refine Or.inl ⟨a, ?_, ha⟩
      intro hzero
      exact hBase (Or.inl (ha.trans (congrArg whole (Subtype.ext hzero))))
    · exact Or.inr ⟨a, ha⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let C := Subgroup.zpowers g
  let _ : CommGroup C := IsCyclic.commGroup
  let _ : Nontrivial C := ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, 1, fun h ↦ hg (congrArg Subtype.val h)⟩⟩
  let s := chosenCofinalSystem
  obtain ⟨α, N, hOpen, hNA, hCLI, hIndex⟩ :=
    s.exists_nonarchLeafExample_on_manuscriptPower (G := C) ξ hPositive
  let J := s.Leaf α × PNat
  let _ : Encodable J := Encodable.ofCountable J
  let e : J ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let flat := (flattenPower (I := s.Leaf α) (J := PNat) (G := C)).toMonoidHom
  let cast : (ℕ → C) →* (ℕ → G) := MonoidHom.piMap fun _ ↦ C.subtype
  let f := cast.comp ((padPower (G := C) e).comp flat)
  have hCast : IsClosedEmbedding cast :=
    isClosedEmbedding_piMap (K := ℕ) (IsClosedEmbedding.subtypeVal (isClosed_discrete _))
  have hf : IsClosedEmbedding f := hCast.comp
    ((isClosedEmbedding_padPower e).comp isClosedEmbedding_flattenPower)
  exact ⟨N.closedEmbeddingImage f hf, N.closedEmbeddingImage_not_open f hf hOpen,
    N.closedEmbeddingImage_nonarch f hf hNA, N.closedEmbeddingImage_cli f hf hCLI,
    (N.closedEmbeddingImage_cosetBorelIndex f hf).trans hIndex⟩

end Papers.ComplexityPolishSubgroups20261115
