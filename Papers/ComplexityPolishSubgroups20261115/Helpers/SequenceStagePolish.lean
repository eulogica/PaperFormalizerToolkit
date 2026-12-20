module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequencePseudolengthTopology

/-!
# Polish-subgroup data with the exact prescribed stage topology

This constructs Borel-compatible Polish-subgroup data directly on stageSubgroup,
using its proved stageTopology. It does not merely choose an unspecified topology
on the same carrier. Borel compatibility follows from the actual continuous
injective inclusion by Mathlib's Lusin-Souslin theorem.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set MeasureTheory

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompleteSpace G] [SecondCountableTopology G]
  {α : CountableOrdinal} {γ : Ordinal}

/-- The original stage subgroup, with its literal q_u-compatible initial topology. -/
noncomputable def exactStagePolishSubgroup : PolishSubgroup (s.Ambient α G) := by
  let S := s.stageSubgroup (G := G) (α := α) γ
  let T : TopologicalSpace S := s.stageTopology γ
  have hp : @PolishSpace S T := s.stageTopology_polish
  have ht : @IsTopologicalGroup S T S.toGroup := s.stageTopology_topologicalGroup
  let : TopologicalSpace S := T
  let : PolishSpace S := hp
  let : IsTopologicalGroup S := ht
  let : MeasurableSpace (s.Ambient α G) := borel (s.Ambient α G)
  let : BorelSpace (s.Ambient α G) := ⟨rfl⟩
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have hc : Continuous (fun x : S ↦ (x : s.Ambient α G)) :=
    continuous_pi fun z ↦ s.continuous_stageLeaf z
  have hm := hc.measurableEmbedding Subtype.val_injective
  refine
    { subgroup := S
      topology := T
      polish := hp
      topologicalGroup := ht
      borel_carrier := ?_
      borel_eq := hm.comap_eq.symm }
  have hr : Set.range (fun x : S ↦ (x : s.Ambient α G)) = (S : Set (s.Ambient α G)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hr]
  exact hm.measurableSet_range

@[simp] theorem exactStagePolishSubgroup_subgroup :
    (s.exactStagePolishSubgroup (G := G) (α := α) (γ := γ)).subgroup =
      s.stageSubgroup γ := rfl

/-- Equality is literal on the same carrier, not merely up to an unspecified isomorphism. -/
theorem exactStagePolishSubgroup_topology :
    (s.exactStagePolishSubgroup (G := G) (α := α) (γ := γ)).topology =
      s.stageTopology γ := rfl

/-- The intrinsic topology is the independently generated translated real q_u topology. -/
theorem exactStagePolishSubgroup_pseudolengthTopology
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    (s.exactStagePolishSubgroup (G := G) (α := α) (γ := γ)).topology =
      s.pseudolengthTopology L :=
  (s.pseudolengthTopology_eq_stageTopology L hL).symm

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
