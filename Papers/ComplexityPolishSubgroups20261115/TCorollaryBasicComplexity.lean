module

public import Papers.ComplexityPolishSubgroups20261115.TLemmaComplexitySequences
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionRootReductions
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthStagePolish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology SequenceGroups BorelHierarchy
open SequenceGroups.CofinalSystem

/-- Every positive stage is proper in its strictly preceding stage.
The three terminal subgroups have their exact original sequence classes
in the intrinsic strict-before topology at the root. -/
-- @node: thm:corollary-basic-complexity
theorem basic_complexity (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
    [CompleteSpace G] [SecondCountableTopology G] (hND : ¬ DiscreteTopology G)
    {α : CountableOrdinal} (hα : α.val ≠ 0) :
    (∀ γ : CountableOrdinal, 0 < γ.val → γ.val ≤ α.val →
      s.stageCarrier (G := G) (α := α) γ.val ⊂ s.beforeCarrier γ.val) ∧
    let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)
    let S : Set B.subgroup := {x | x.val ∈ s.summableCarrier (extendedLength (normGroupNorm G)) hα}
    let D : Set B.subgroup := {x | x.val ∈ s.variationCarrier (extendedLength (normGroupNorm G)) hα}
    let P : Set B.subgroup := {x | x.val ∈ s.stageCarrier α.val}
    (@IsSigma _ B.topology 2 S ∧ ¬ @IsPi _ B.topology 2 S) ∧
    (@IsDifferencePi _ B.topology 2 D ∧ ¬ @IsSigma _ B.topology 2 D ∧
      ¬ @IsPi _ B.topology 2 D ∧ ¬ @IsDifferencePi _ B.topology 2 Dᶜ) ∧
    @IsPi _ B.topology 3 P ∧ ¬ @IsSigma _ B.topology 3 P := by
  obtain ⟨g, hg, _⟩ := exists_nonidentity_sequence_tendsto_one_of_nondiscrete hND
  have : Nontrivial G := ⟨⟨g 0, 1, hg 0⟩⟩
  refine ⟨fun γ hγ hγα ↦ s.stageCarrier_ssubset_beforeCarrier hγ hγα, ?_⟩
  dsimp only
  let X := s.beforeSubgroup (G := G) (α := α) α.val
  let : TopologicalSpace X := s.beforeProjectiveTopology
  let S : Set X := {x | x.val ∈ s.summableCarrier (extendedLength (normGroupNorm G)) hα}
  let D : Set X := {x | x.val ∈ s.variationCarrier (extendedLength (normGroupNorm G)) hα}
  let P : Set X := {x | x.val ∈ s.stageCarrier α.val}
  let Srow := (finiteLengthRows (normGroupNorm G) : Set (ℕ → G))
  let Drow := (finiteVariationRows (normGroupNorm G) : Set (ℕ → G))
  let Prow : Set (ℕ → G) := {r | ∃ a, Tendsto r atTop (𝓝 a)}
  let readRow : X → (ℕ → G) := s.beforeRootRowHom hα
  let putRow : (ℕ → G) → X := s.rootRowInsertion hα
  have hRead : Continuous readRow := s.continuous_rootRow_before hα
  have hPut : Continuous putRow := s.continuous_rootRowInsertion hα
  have hReadS : readRow ⁻¹' Srow = S := by
    ext x
    exact (s.mem_summableCarrier_iff_rootRow_finiteLength hα x).symm
  have hReadD : readRow ⁻¹' Drow = D := by
    ext x
    exact (s.mem_variationCarrier_iff_rootRow_finiteVariation hα x).symm
  have hReadP : readRow ⁻¹' Prow = P := by
    ext x
    exact (s.mem_stageCarrier_iff_rootRow_converges hα x).symm
  have h := s.rootRowInsertion_preimages (H := G) hα
  have hPutS : putRow ⁻¹' S = Srow := h.2.1
  have hPutD : putRow ⁻¹' D = Drow := h.2.2
  have hPutP : putRow ⁻¹' P = Prow := h.1
  have hPutDCompl : putRow ⁻¹' Dᶜ = Drowᶜ := by rw [preimage_compl, hPutD]
  obtain ⟨⟨hS, hnS⟩, ⟨hD, hnD, hnDP, hnDualD⟩, hP, hnP⟩ := complexity_sequences G hND
  change (IsSigma X 2 S ∧ ¬ IsPi X 2 S) ∧
    (IsDifferencePi X 2 D ∧ ¬ IsSigma X 2 D ∧ ¬ IsPi X 2 D ∧ ¬ IsDifferencePi X 2 Dᶜ) ∧
    IsPi X 3 P ∧ ¬ IsSigma X 3 P
  refine ⟨⟨hReadS ▸ hS.preimage hRead, ?_⟩,
    ⟨hReadD ▸ hD.preimage hRead, ?_, ?_, ?_⟩, hReadP ▸ hP.preimage hRead, ?_⟩
  · intro hn
    apply hnS
    change IsPi (ℕ → G) 2 Srow
    rw [← hPutS]
    exact hn.preimage hPut
  · intro hn
    apply hnD
    change IsSigma (ℕ → G) 2 Drow
    rw [← hPutD]
    exact hn.preimage hPut
  · intro hn
    apply hnDP
    change IsPi (ℕ → G) 2 Drow
    rw [← hPutD]
    exact hn.preimage hPut
  · intro hn
    apply hnDualD
    change IsDifferencePi (ℕ → G) 2 Drowᶜ
    rw [← hPutDCompl]
    exact hn.preimage hPut
  · intro hn
    apply hnP
    change IsSigma (ℕ → G) 3 Prow
    rw [← hPutP]
    exact hn.preimage hPut

end Papers.ComplexityPolishSubgroups20261115
