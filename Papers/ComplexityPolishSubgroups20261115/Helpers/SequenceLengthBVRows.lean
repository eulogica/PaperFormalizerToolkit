module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBVNorm
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthL1Rows

/-!
# Exact fixed-source-length BV0 rows

The normed realization is the one chosen from CompatibleCompleteGroupNorm L,
whose metric and original topology were already identified. Its norm GroupNorm
is proved equal to L. In particular the literal carrier below uses the original
source topology, not an unrelated pre-existing norm or metric on G.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology TopologicalSpace
open scoped ENNReal

variable (G : Type*) [CommGroup G] [t : TopologicalSpace G]
  (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)

theorem lengthNormedGroup_groupNorm :
    @normGroupNorm G (lengthNormedGroup G L h).toNormedGroup = L := by
  ext x
  exact lengthNormedGroup_norm G L h x

include L h in
/-- The fixed length premise itself supplies the original topology's group continuity. -/
theorem lengthBV_base_topologicalGroup : IsTopologicalGroup G := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  change @IsTopologicalGroup G
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace _ at hg
  rw [lengthNormedGroup_topology G L h] at hg
  exact hg

abbrev LengthBVRows := @BVRows G (lengthNormedGroup G L h)

noncomputable def lengthBVRowVal (r : LengthBVRows G L h) : ℕ → G :=
  @bvRowVal G (lengthNormedGroup G L h) r

/-- The stronger variation norm on the exact fixed-L carrier. -/
@[instance_reducible]
noncomputable def lengthBVNormedGroup : NormedCommGroup (LengthBVRows G L h) :=
  @bvRowsNormedCommGroup G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h)

theorem lengthBVRowVal_injective : Function.Injective (lengthBVRowVal G L h) :=
  @bvRowVal_injective G (lengthNormedGroup G L h)

theorem lengthBVRowVal_range :
    Set.range (lengthBVRowVal G L h) =
      (@CofinalSystem.finiteVariationRows G _ t (lengthBV_base_topologicalGroup G L h) L :
        Set (ℕ → G)) := by
  have := lengthBV_base_topologicalGroup G L h
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    have hv := v.2
    change Tendsto (lengthBVRowVal G L h v) atTop (𝓝 1) ∧
      (∑' n : ℕ, ENNReal.ofReal
        (L (CofinalSystem.incrementHom (lengthBVRowVal G L h v) n))) < ⊤
    constructor
    · have hv0 := hv.1
      change Tendsto (lengthBVRowVal G L h v) atTop
        (@nhds G (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace 1)
        at hv0
      rw [lengthNormedGroup_topology G L h] at hv0
      exact hv0
    · have hv1 := hv.2
      change (∑' n : ℕ, ENNReal.ofReal
        (@norm G (lengthNormedGroup G L h).toNorm
          (CofinalSystem.incrementHom (lengthBVRowVal G L h v) n))) < ⊤ at hv1
      simpa only [lengthNormedGroup_norm] using hv1
  · intro hr
    refine ⟨⟨r, ?_⟩, rfl⟩
    constructor
    · change Tendsto r atTop
        (@nhds G (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace 1)
      rw [lengthNormedGroup_topology]
      exact hr.1
    · change (∑' n : ℕ, ENNReal.ofReal
        (@norm G (lengthNormedGroup G L h).toNorm (CofinalSystem.incrementHom r n))) < ⊤
      have hr1 := hr.2
      change (∑' n : ℕ, ENNReal.ofReal (L (CofinalSystem.incrementHom r n))) < ⊤ at hr1
      simpa only [lengthNormedGroup_norm] using hr1

theorem lengthBV_norm (r : LengthBVRows G L h) :
    @norm (LengthBVRows G L h) (lengthBVNormedGroup G L h).toNorm r =
      ∑' n : ℕ, L (CofinalSystem.incrementHom (lengthBVRowVal G L h r) n) := by
  calc
    _ = ∑' n : ℕ, @norm G (lengthNormedGroup G L h).toNorm
        (CofinalSystem.incrementHom (lengthBVRowVal G L h r) n) :=
      @bv_norm_eq_variation G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h) r
    _ = _ := tsum_congr fun n ↦ lengthNormedGroup_norm G L h _

theorem lengthBVComplete :
    @CompleteSpace (LengthBVRows G L h)
      (lengthBVNormedGroup G L h).toMetricSpace.toUniformSpace :=
  @bvRowsComplete G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h)

theorem lengthBVPolish [PolishSpace G] :
    @PolishSpace (LengthBVRows G L h)
      (lengthBVNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace := by
  have hp := lengthNormedGroup_polish G L h
  have hs : @SeparableSpace G
      (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace :=
    @SecondCountableTopology.to_separableSpace G
      (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace
      hp.toSecondCountableTopology
  exact @bvRowsPolish G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h) hs

theorem lengthBV_leftIsometric :
    @IsIsometricSMul (LengthBVRows G L h) (LengthBVRows G L h)
      (lengthBVNormedGroup G L h).toMetricSpace.toEMetricSpace.toPseudoEMetricSpace
      inferInstance :=
  @bvRows_leftIsometric G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
