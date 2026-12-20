module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFiniteTruncationDensity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthStagePolish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set SequenceGroups

/-- For the complete normed-group presentation of the fixed length, the leaf
truncation has the prescribed value at every node, belongs to the actual
summable-root subgroup, and supplies density in the intrinsic stage. -/
-- @node: lem:lemma-construct-element
lemma construct_element (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
    [CompleteSpace G] [SecondCountableTopology G] {α : CountableOrdinal}
    {σ : Ordinal.{0}} (hσα : σ < α.val) :
    let hα : α.val ≠ 0 := ne_of_gt (zero_le.trans_lt hσα)
    let S := s.summableRootPolishSubgroup (G := G) hα
    let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := σ)
    (∀ x ∈ s.stageCarrier (G := G) (α := α) σ,
      ∀ F : Set (s.Node α), F.Finite → (∀ v ∈ F, (s.level v).val ≤ σ) →
        s.finiteTruncation F x ∈ S.subgroup ∧
          ∀ u : s.Node α,
            (s.selectedDescendant F u →
              s.nodeValue (s.finiteTruncation F x) u = s.nodeValue x u) ∧
            (¬ s.selectedDescendant F u → s.nodeValue (s.finiteTruncation F x) u = 1)) ∧
      @Dense P.subgroup P.topology {x | x.val ∈ S.subgroup} := by
  dsimp only
  let hα : α.val ≠ 0 := ne_of_gt (zero_le.trans_lt hσα)
  have hS := s.summableRootPolishSubgroup_carrier (G := G) hα
  constructor
  · intro x hx F hF hLevels
    constructor
    · change s.finiteTruncation F x ∈
        ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G))
      rw [hS]
      exact s.finiteTruncation_mem_summableCarrier hσα hα x hx F hF hLevels _
        (CofinalSystem.extendedLength_one (normGroupNorm G)) fun _ ↦ ENNReal.ofReal_lt_top
    · intro u
      have hValues := s.finiteTruncation_nodeValues x hx F hF hLevels u
      exact ⟨hValues.1, hValues.2.1⟩
  · change @Dense (s.stageSubgroup (G := G) (α := α) σ) (s.stageTopology σ)
      {x | x.val ∈
        ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G))}
    rw [hS]
    exact s.dense_summableStageCarrier_in_stage hσα hα (normGroupNorm G)

end Papers.ComplexityPolishSubgroups20261115
