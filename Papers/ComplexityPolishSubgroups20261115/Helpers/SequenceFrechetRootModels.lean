module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetStageModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetTerminalRows

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace CanonicalModels
open scoped OnePoint

universe u

variable (s : CofinalSystem) {Z E : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {α : CountableOrdinal}
  (hα : α.val ≠ 0) (f : E →L[ℝ] (ℕ → Z))

abbrev LinearRootCoordinates := s.linearStageModel (Z := Z) (α := α) (γ := α.val) × E

private def rootRowAsMonoidHom : Multiplicative E →* (ℕ → Multiplicative Z) where
  toFun := f
  map_one' := f.map_zero
  map_mul' := f.map_add

/-- The exact equation of the root row defines a closed linear graph over the
recursive model, with the stronger intrinsic topology of `E` on that row. -/
noncomputable def linearRootModel : Submodule ℝ (s.LinearRootCoordinates (Z := Z) (E := E) (α := α)) where
  carrier := {z | ∀ n : ℕ, z.1.val.2 (s.rootActiveNode hα) n = f z.2 n}
  zero_mem' := by
    intro n
    change (0 : Z) = f 0 n
    rw [map_zero]
    rfl
  add_mem' := by
    intro z w hz hw n
    change z.1.val.2 (s.rootActiveNode hα) n + w.1.val.2 (s.rootActiveNode hα) n = f (z.2 + w.2) n
    rw [hz n, hw n, map_add]
    rfl
  smul_mem' := by
    intro t z hz n
    change t • z.1.val.2 (s.rootActiveNode hα) n = f (t • z.2) n
    rw [hz n, map_smul]
    rfl

theorem isClosed_linearRootModel :
    IsClosed (s.linearRootModel hα f : Set (s.LinearRootCoordinates (Z := Z) (E := E) (α := α))) :=
  s.isClosed_rootGraphCompatible hα (rootRowAsMonoidHom f)
    (fun n ↦ (continuous_apply n).comp f.continuous)

def linearRootLeaf : s.linearRootModel hα f →L[ℝ] s.Ambient α Z where
  toFun z := z.val.1.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem linearRootLeaf_injective (hf : Function.Injective f) :
    Function.Injective (s.linearRootLeaf hα f) :=
  s.rootGraphProjection_injective hα (rootRowAsMonoidHom f) hf

theorem range_linearRootLeaf :
    Set.range (s.linearRootLeaf hα f) =
      {x : s.Ambient α Z | x ∈ s.stageCarrier (G := Multiplicative Z) α.val ∧
        s.rootRow (G := Multiplicative Z) x hα ∈ Set.range f} :=
  s.range_rootGraphProjection hα (rootRowAsMonoidHom f)

/-- This model inherits completeness and local convexity from the actual
compatible-stage product and the chosen Banach row space. -/
noncomputable def separableFrechetRootModel [CompleteSpace Z] [SecondCountableTopology Z]
    [CompleteSpace E] [SecondCountableTopology E] : SeparableFrechetSpace.{u} := by
  let L := s.linearStageModel (Z := Z) (α := α) (γ := α.val)
  letI : IsUniformAddGroup L := IsUniformInducing.isUniformAddGroup L.subtype.toAddMonoidHom ⟨rfl⟩
  letI : CompleteSpace L := (s.isClosed_linearStageModel (Z := Z) (α := α) (γ := α.val)).completeSpace_coe
  letI : PolishSpace L := (s.isClosed_linearStageModel (Z := Z) (α := α) (γ := α.val)).polishSpace
  exact closedSubmoduleFrechetModel (s.linearRootModel hα f) (s.isClosed_linearRootModel hα f)

section ActualRanges

variable [CompleteSpace Z] [SecondCountableTopology Z]
include hα

local instance multiplicativeCompleteSpace : CompleteSpace (Multiplicative Z) :=
  inferInstanceAs (CompleteSpace Z)

local instance multiplicativeSeparableSpace : SeparableSpace (Multiplicative Z) :=
  inferInstanceAs (SeparableSpace Z)

theorem range_linearSummableRootLeaf :
    Set.range (s.linearRootLeaf hα (summableRowLinear Z)) =
      ((s.summableRootPolishSubgroup (G := Multiplicative Z) hα).subgroup :
        Set (s.Ambient α (Multiplicative Z))) := by
  rw [s.range_linearRootLeaf, range_summableRowLinear, s.summableRootPolishSubgroup_carrier]
  rfl

theorem range_linearVariationRootLeaf :
    Set.range (s.linearRootLeaf hα (variationRowLinear Z)) =
      ((s.variationRootPolishSubgroup (G := Multiplicative Z) hα).subgroup :
        Set (s.Ambient α (Multiplicative Z))) := by
  rw [s.range_linearRootLeaf, range_variationRowLinear, s.variationRootPolishSubgroup_carrier]
  rfl

local instance linearL1RowsComplete : CompleteSpace (LinearL1Rows Z) :=
  inferInstanceAs (CompleteSpace (L1Rows (Multiplicative Z)))

local instance linearL1RowsSecondCountable : SecondCountableTopology (LinearL1Rows Z) :=
  inferInstanceAs (SecondCountableTopology (L1Rows (Multiplicative Z)))

/-- The concrete Fréchet space whose injective leaf map has image `S_α`. -/
noncomputable def separableFrechetSummableModel : SeparableFrechetSpace.{u} :=
  s.separableFrechetRootModel hα (summableRowLinear Z)

/-- The concrete Fréchet space whose injective leaf map has image `D_α`. -/
noncomputable def separableFrechetVariationModel : SeparableFrechetSpace.{u} :=
  s.separableFrechetRootModel hα (variationRowLinear Z)

end ActualRanges

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
