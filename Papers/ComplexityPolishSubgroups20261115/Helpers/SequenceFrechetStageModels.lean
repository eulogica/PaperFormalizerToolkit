module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeModel
public import Mathlib.Topology.ContinuousMap.LocallyConvex

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace CanonicalModels
open scoped OnePoint

universe u

/-- A closed real submodule of a complete metrizable locally convex Polish vector
space, bundled with its inherited uniformity and topology. -/
def closedSubmoduleFrechetModel {E : Type u} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [CompleteSpace E]
    [MetrizableSpace E] [LocallyConvexSpace ℝ E] [PolishSpace E]
    (L : Submodule ℝ E) (hL : IsClosed (L : Set E)) : SeparableFrechetSpace.{u} := by
  letI : PolishSpace L := hL.polishSpace
  letI : BanachTree.FrechetSpace L :=
    { toIsUniformAddGroup := IsUniformInducing.isUniformAddGroup L.subtype.toAddMonoidHom ⟨rfl⟩
      toContinuousSMul := inferInstance
      toCompleteSpace := hL.completeSpace_coe
      toMetrizableSpace := inferInstance
      toLocallyConvexSpace := inferInstance }
  exact { Carrier := L, topology_eq_uniform := rfl }

section Stage

variable (s : CofinalSystem) {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal} {γ : Ordinal}

/-- The compatible stage-row model is a real submodule of the original leaf/row
product. Its defining equations are the equations of the group construction. -/
noncomputable def linearStageModel : Submodule ℝ (s.RowModel α γ Z) where
  carrier := {z | s.Compatible z}
  zero_mem' := by
    intro v n
    unfold modelValue
    split_ifs <;> rfl
  add_mem' := by
    intro x y hx hy v n
    have e := congrArg₂ (· + ·) (hx v n) (hy v n)
    unfold modelValue at e ⊢
    split_ifs at e ⊢ <;> exact e
  smul_mem' := by
    intro t x hx v n
    have e := congrArg (t • ·) (hx v n)
    unfold modelValue at e ⊢
    split_ifs at e ⊢ <;> exact e

theorem isClosed_linearStageModel :
    IsClosed (s.linearStageModel (Z := Z) (α := α) (γ := γ) : Set (s.RowModel α γ Z)) :=
  s.isClosed_compatible

/-- The linear continuous map uses the leaf coordinate, with the original
ambient product topology. -/
def linearStageLeaf : s.linearStageModel (Z := Z) (α := α) (γ := γ) →L[ℝ] s.Ambient α Z where
  toFun z := z.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

theorem linearStageLeaf_injective :
    Function.Injective (s.linearStageLeaf (Z := Z) (α := α) (γ := γ)) :=
  s.leafProjection_injective (G := Multiplicative Z)

/-- The additive presentation maps onto the literal recursive group stage. -/
theorem range_linearStageLeaf :
    Set.range (s.linearStageLeaf (Z := Z) (α := α) (γ := γ)) =
      s.stageCarrier (G := Multiplicative Z) γ :=
  s.range_leafProjection (G := Multiplicative Z)

/-- The stage model is Fréchet for the actual supremum topologies on the rows. -/
noncomputable def separableFrechetStageModel [CompleteSpace Z] [SecondCountableTopology Z] :
    SeparableFrechetSpace.{u} :=
  closedSubmoduleFrechetModel (s.linearStageModel (Z := Z) (α := α) (γ := γ))
    s.isClosed_linearStageModel

end Stage

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
