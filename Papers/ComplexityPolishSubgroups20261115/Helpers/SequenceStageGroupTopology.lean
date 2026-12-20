module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageTopology

/-!
# The actual initial stage topology is a group topology

The closed compatibility subgroup carries its ordinary inherited topological-group
structure. The genuine group homomorphism from the stage is a homeomorphism onto
that subgroup; this transports multiplication and inversion to stageTopology.
This supplies the translation step needed to turn identity q_u neighborhoods into
neighborhoods at every point, without assuming a desired topology as an input.
-/

@[expose] public section


namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} {γ : Ordinal}

/-- The closed-row reconstruction preserves the actual stage group operation. -/
noncomputable def stageToCompatibleHom :
    s.stageSubgroup (G := G) (α := α) γ →*
      s.compatibleSubgroup (G := G) (α := α) (γ := γ) where
  toFun := s.stageToCompatible
  map_one' := s.leafProjection_injective (by rfl)
  map_mul' x y := s.leafProjection_injective (by rfl)

/-- The prescribed initial uniform-row topology has continuous group operations. -/
theorem stageTopology_topologicalGroup :
    @IsTopologicalGroup (s.stageSubgroup (G := G) (α := α) γ) (s.stageTopology γ)
      inferInstance := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  exact Topology.IsInducing.topologicalGroup s.stageToCompatibleHom
    s.stageRowHomeomorph.isInducing

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
