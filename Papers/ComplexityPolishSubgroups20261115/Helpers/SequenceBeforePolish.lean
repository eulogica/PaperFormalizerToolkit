module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology

/-!
# Borel-compatible Polish data on the literal projective-before carrier

The topology is exactly the previously proved projective/strict-q topology on the
actual intersection subgroup. Borel compatibility is derived from its continuous
injective inclusion into the ambient countable product. CLI remains separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set MeasureTheory

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] [CompleteSpace G] [SecondCountableTopology G]
  {α γ : CountableOrdinal}

noncomputable def exactBeforePolishSubgroup : PolishSubgroup (s.Ambient α G) := by
  let S := s.beforeSubgroup (G := G) (α := α) γ.val
  let T : TopologicalSpace S := s.beforeProjectiveTopology (γ := γ)
  have hp : @PolishSpace S T := s.beforeProjectiveTopology_polish
  have ht : @IsTopologicalGroup S T S.toGroup := s.beforeProjectiveTopology_topologicalGroup
  let : TopologicalSpace S := T
  let : PolishSpace S := hp
  let : IsTopologicalGroup S := ht
  let : MeasurableSpace (s.Ambient α G) := borel (s.Ambient α G)
  let : BorelSpace (s.Ambient α G) := ⟨rfl⟩
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have hc : Continuous (fun x : S ↦ (x : s.Ambient α G)) := s.continuous_beforeAmbient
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

@[simp] theorem exactBeforePolishSubgroup_subgroup :
    (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).subgroup =
      s.beforeSubgroup γ.val := rfl

theorem exactBeforePolishSubgroup_topology :
    (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).topology =
      s.beforeProjectiveTopology := rfl

theorem exactBeforePolishSubgroup_pseudolengthTopology
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := γ)).topology =
      s.beforePseudolengthTopology L :=
  (s.beforePseudolengthTopology_eq_projective L hL).symm

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
