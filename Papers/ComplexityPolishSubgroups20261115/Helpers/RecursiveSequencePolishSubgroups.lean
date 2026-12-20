module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthRootSourceTopology

/-!
# The four actual recursive Polish subgroups under a concrete cofinal convention

These constructors use the simultaneously chosen predecessor/cofinal sequences
whose existence is proved in SequenceCofinalConvention. They specialize the actual
fixed-length stage, intersection and S/D graph/range constructions. Every metric
witness is the proved complete invariant metric on that exact intrinsic topology;
no arbitrary subgroup, desired topology property or cofinal-system existence is
assumed. Source topology transports remain explicit in the imported bridge API.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)
  {α : CountableOrdinal}

noncomputable def recursiveSequenceP (γ : Ordinal) :
    PolishSubgroup (chosenCofinalSystem.Ambient α G) :=
  chosenCofinalSystem.lengthStagePolishSubgroup L h (α := α) (γ := γ)

noncomputable def recursiveSequencePBefore (γ : CountableOrdinal) :
    PolishSubgroup (chosenCofinalSystem.Ambient α G) :=
  chosenCofinalSystem.lengthBeforePolishSubgroup L h (α := α) (δ := γ)

noncomputable def recursiveSequenceS (hα : α.val ≠ 0) :
    PolishSubgroup (chosenCofinalSystem.Ambient α G) :=
  chosenCofinalSystem.lengthSummableRootPolishSubgroup L h hα

noncomputable def recursiveSequenceD (hα : α.val ≠ 0) :
    PolishSubgroup (chosenCofinalSystem.Ambient α G) :=
  chosenCofinalSystem.lengthVariationRootPolishSubgroup L h hα

theorem recursiveSequenceP_carrier (γ : Ordinal) :
    ((recursiveSequenceP G L h (α := α) γ).subgroup :
      Set (chosenCofinalSystem.Ambient α G)) = chosenCofinalSystem.stageCarrier γ :=
  chosenCofinalSystem.lengthStagePolishSubgroup_carrier L h

theorem recursiveSequencePBefore_carrier (γ : CountableOrdinal) :
    ((recursiveSequencePBefore G L h (α := α) γ).subgroup :
      Set (chosenCofinalSystem.Ambient α G)) = chosenCofinalSystem.beforeCarrier γ.val :=
  chosenCofinalSystem.lengthBeforePolishSubgroup_carrier L h

theorem recursiveSequenceS_carrier (hα : α.val ≠ 0) :
    ((recursiveSequenceS G L h hα).subgroup : Set (chosenCofinalSystem.Ambient α G)) =
      chosenCofinalSystem.summableCarrier (CofinalSystem.extendedLength L) hα :=
  chosenCofinalSystem.lengthSummableRootPolishSubgroup_carrier L h hα

theorem recursiveSequenceD_carrier (hα : α.val ≠ 0) :
    ((recursiveSequenceD G L h hα).subgroup : Set (chosenCofinalSystem.Ambient α G)) =
      chosenCofinalSystem.variationCarrier (CofinalSystem.extendedLength L) hα :=
  chosenCofinalSystem.lengthVariationRootPolishSubgroup_carrier L h hα

theorem recursiveSequenceP_hasCompatibleCompleteLeftInvariantMetric (γ : Ordinal) :
    @HasCompatibleCompleteLeftInvariantMetric (recursiveSequenceP G L h (α := α) γ).subgroup
      inferInstance (recursiveSequenceP G L h (α := α) γ).topology :=
  chosenCofinalSystem.lengthStagePolishSubgroup_hasCompatibleCompleteLeftInvariantMetric L h

theorem recursiveSequencePBefore_hasCompatibleCompleteLeftInvariantMetric
    (γ : CountableOrdinal) :
    @HasCompatibleCompleteLeftInvariantMetric
      (recursiveSequencePBefore G L h (α := α) γ).subgroup inferInstance
      (recursiveSequencePBefore G L h (α := α) γ).topology :=
  chosenCofinalSystem.lengthBeforePolishSubgroup_hasCompatibleCompleteLeftInvariantMetric L h

theorem recursiveSequenceS_hasCompatibleCompleteLeftInvariantMetric (hα : α.val ≠ 0) :
    @HasCompatibleCompleteLeftInvariantMetric (recursiveSequenceS G L h hα).subgroup
      inferInstance (recursiveSequenceS G L h hα).topology :=
  chosenCofinalSystem.lengthSummableRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    G L h hα

theorem recursiveSequenceD_hasCompatibleCompleteLeftInvariantMetric (hα : α.val ≠ 0) :
    @HasCompatibleCompleteLeftInvariantMetric (recursiveSequenceD G L h hα).subgroup
      inferInstance (recursiveSequenceD G L h hα).topology :=
  chosenCofinalSystem.lengthVariationRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    G L h hα

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
