module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootGraph

/-!
# Concrete l1 and BV0 root graph Polish subgroups

The graph helper is instantiated with the proved actual row maps. The ranges are
exactly the source S/D carriers for the norm GroupNorm; the fixed-L adapters use
the lengthNormedGroup realization. Full comparison with the lower q_u plus root
length topology and invariant complete metrics remain separate obligations.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Topology TopologicalSpace
open scoped OnePoint ENNReal

variable (G : Type*) [NormedCommGroup G]

def bvRowHom : BVRows G →* (ℕ → G) where
  toFun := bvRowVal G
  map_one' := rfl
  map_mul' _ _ := rfl

theorem bvRowHom_injective : Function.Injective (bvRowHom G) := bvRowVal_injective G

theorem bvRowHom_range :
    Set.range (bvRowHom G) =
      (CofinalSystem.finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) := by
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact v.2
  · intro hr
    exact ⟨⟨r, hr⟩, rfl⟩

variable [CompleteSpace G]

theorem bvToConvergentRow_nat (r : BVRows G) (n : ℕ) :
    bvToConvergentRow G r (n : OnePoint ℕ) = bvRowVal G r n := by
  change l1Tail G ((l1BVEquiv G).symm r) n = bvRowVal G r n
  have h := congrArg (bvRowVal G) ((l1BVEquiv G).apply_symm_apply r)
  rw [l1BVEquiv_row] at h
  exact congrFun h n

theorem continuous_bvRowHom_coordinate (n : ℕ) :
    Continuous (fun r : BVRows G ↦ bvRowHom G r n) := by
  have hc := (continuous_eval_const (n : OnePoint ℕ)).comp
    (bvToConvergentRow_lipschitz G).continuous
  convert hc using 1
  funext r
  exact (bvToConvergentRow_nat G r n).symm

namespace CofinalSystem

variable (s : CofinalSystem) {G} {α : CountableOrdinal} (hα : α.val ≠ 0)
  [SeparableSpace G]

noncomputable def summableRootPolishSubgroup : PolishSubgroup (s.Ambient α G) :=
  s.rootGraphPolishSubgroup hα (l1RowHom G)
    (fun n ↦ (l1Row_lipschitz_eval G n).continuous) (l1RowHom_injective G)

theorem summableRootPolishSubgroup_carrier :
    ((s.summableRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) =
      s.summableCarrier (extendedLength (normGroupNorm G)) hα := by
  change Set.range (s.rootGraphProjection hα (l1RowHom G)) = _
  rw [s.range_rootGraphProjection]
  ext x
  change (x ∈ s.stageCarrier α.val ∧ s.rootRow x hα ∈ Set.range (l1RowHom G)) ↔ _
  rw [l1RowHom_range]
  rfl

noncomputable def variationRootPolishSubgroup : PolishSubgroup (s.Ambient α G) :=
  s.rootGraphPolishSubgroup hα (bvRowHom G)
    (continuous_bvRowHom_coordinate G) (bvRowHom_injective G)

theorem variationRootPolishSubgroup_carrier :
    ((s.variationRootPolishSubgroup (G := G) hα).subgroup : Set (s.Ambient α G)) =
      s.variationCarrier (extendedLength (normGroupNorm G)) hα := by
  change Set.range (s.rootGraphProjection hα (bvRowHom G)) = _
  rw [s.range_rootGraphProjection, bvRowHom_range]
  rfl

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
