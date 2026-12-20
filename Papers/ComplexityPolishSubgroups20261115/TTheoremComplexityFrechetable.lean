module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetLeafExamples
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetClosedLine
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetModelBorelCompatibility
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention
public import Mathlib.Data.PNat.Equiv

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace SequenceGroups FractionalOrdinal
open scoped Uniformity

/-- Every index in the manuscript's realization list is attained by a proper
Fréchet subspace of the original product of a nonzero separable Fréchet space. -/
-- @node: thm:theorem-complexity-frechetable
theorem theorem_complexity_frechetable (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [BanachTree.FrechetSpace X] [SeparableSpace X] [Nontrivial X]
    (ξ : FractionalOrdinal) (hξ : ξ ∈ realizationIndexZ) :
    let : MeasurableSpace (PNat → X) := borel (PNat → X)
    let : BorelSpace (PNat → X) := ⟨rfl⟩
    ∃ Y : Submodule ℝ (PNat → X), Y ≠ ⊤ ∧ HasBorelCompatibleFrechetModel Y ∧
      ∃ hB : MeasurableSet (Y : Set (PNat → X)), borelIndex (PNat → X) _ hB = ξ := by
  let : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetrizableSpace (PNat → X) := inferInstance
  apply FrechetIndexRealization.exists_proper_borelCompatible_submodule
  by_cases hZero : ξ = whole CountableOrdinal.zero
  · subst ξ
    exact frechetIndexRealization_zero
  · let s := chosenCofinalSystem
    obtain ⟨α, hModel⟩ := s.exists_frechetLeafRealization ξ hξ hZero
    obtain ⟨e, he⟩ := exists_injective_nat (s.Leaf α)
    let i : s.Leaf α ↪ PNat :=
      Function.Embedding.trans ⟨e, he⟩ Equiv.pnatEquivNat.symm.toEmbedding
    have hReal : FrechetIndexRealization (PNat → ℝ) ξ :=
      hModel.image (linearPadPower i) (isClosedEmbedding_linearPadPower i)
    obtain ⟨z, hz⟩ := exists_ne (0 : X)
    exact hReal.image (linePowerLinear z) (isClosedEmbedding_linePowerLinear hz)

end Papers.ComplexityPolishSubgroups20261115
