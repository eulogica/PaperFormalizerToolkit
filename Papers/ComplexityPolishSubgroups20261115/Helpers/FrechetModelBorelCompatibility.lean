module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetExactIndexModels
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Topology TopologicalSpace CanonicalModels FractionalOrdinal
open scoped Uniformity

private theorem frechetModel_polish (E : SeparableFrechetSpace.{0}) :
    @PolishSpace E.Carrier E.instTopologicalSpace := by
  rw [E.topology_eq_uniform]
  let : UniformSpace E.Carrier := E.instUniformSpace
  let : AddCommGroup E.Carrier := E.instAddCommGroup
  let : IsUniformAddGroup E.Carrier := E.instFrechetSpace.toIsUniformAddGroup
  let : CompleteSpace E.Carrier := E.instFrechetSpace.toCompleteSpace
  let : MetrizableSpace E.Carrier := E.instFrechetSpace.toMetrizableSpace
  let : SeparableSpace E.Carrier := E.topology_eq_uniform ▸ E.instSeparableSpace
  let : (𝓤 E.Carrier).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact inferInstance

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [T2Space A]

/-- The intrinsic Fréchet topology is transported along `f` to its actual
submodule range. The last field states that its open sets are Borel in the
original ambient space, as in the manuscript's definition. -/
def HasBorelCompatibleFrechetModel (Y : Submodule ℝ A) : Prop :=
  let : MeasurableSpace A := borel A
  ∃ (E : SeparableFrechetSpace.{0}) (f : FrechetModelInto E A),
    Function.Injective f ∧ Set.range f = (Y : Set A) ∧
      ∀ U : Set E.Carrier, @IsOpen E.Carrier E.instTopologicalSpace U → MeasurableSet (f '' U)

private theorem measurableSet_frechetModel_image_of_isOpen (E : SeparableFrechetSpace.{0})
    (f : FrechetModelInto E A) (hf : Function.Injective f) (U : Set E.Carrier)
    (hU : @IsOpen E.Carrier E.instTopologicalSpace U) :
    @MeasurableSet A (borel A) (f '' U) := by
  let : AddCommGroup E.Carrier := E.instAddCommGroup
  let : Module ℝ E.Carrier := E.instModule
  let : TopologicalSpace E.Carrier := E.instTopologicalSpace
  let : PolishSpace E.Carrier := frechetModel_polish E
  let : MeasurableSpace E.Carrier := borel E.Carrier
  let : BorelSpace E.Carrier := ⟨rfl⟩
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  exact (f.continuous.measurableEmbedding hf).measurableSet_image.mpr hU.measurableSet

/-- Recover the literal proper Fréchet submodule and its relative Borel
topology from an injective exact-index presentation. -/
theorem FrechetIndexRealization.exists_proper_borelCompatible_submodule {ξ : FractionalOrdinal}
    (h : FrechetIndexRealization A ξ) :
    let : MeasurableSpace A := borel A
    let : BorelSpace A := ⟨rfl⟩
    ∃ Y : Submodule ℝ A, Y ≠ ⊤ ∧ HasBorelCompatibleFrechetModel Y ∧
      ∃ hB : MeasurableSet (Y : Set A), borelIndex A _ hB = ξ := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  obtain ⟨E, f, hf, hProper, hB, hIndex⟩ := h
  let : AddCommGroup E.Carrier := E.instAddCommGroup
  let : Module ℝ E.Carrier := E.instModule
  let : TopologicalSpace E.Carrier := E.instTopologicalSpace
  let Y := f.toLinearMap.range
  have hRange : (Y : Set A) = Set.range f := rfl
  refine ⟨Y, ?_, ⟨E, f, hf, hRange.symm, measurableSet_frechetModel_image_of_isOpen E f hf⟩, ?_⟩
  · intro hY
    apply hProper
    rw [← hRange, hY, Submodule.top_coe]
  · rw [hRange]
    exact ⟨hB, hIndex⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
