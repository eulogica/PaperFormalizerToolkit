module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceL1Separability
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthBase

/-!
# The fixed source length and its actual l1 rows

The witness metric is chosen from the manuscript's compatible complete GroupNorm
premise. Installing norm=L retains that exact metric, hence the original topology.
All l1 row facts below use this same realization; no bounded length or scalar
structure is added.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set TopologicalSpace
open scoped ENNReal

variable (G : Type*) [CommGroup G] [t : TopologicalSpace G]
  (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)

/-- The source length realized as a norm using its own compatible complete metric. -/
@[instance_reducible]
noncomputable def lengthNormedGroup : NormedCommGroup G :=
  @normedCommGroupOfLength G _ h.choose L h.choose_spec.2.1

theorem lengthNormedGroup_metric :
    (lengthNormedGroup G L h).toMetricSpace = h.choose := rfl

theorem lengthNormedGroup_topology :
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace = t :=
  h.choose_spec.1

theorem lengthNormedGroup_norm (x : G) :
    @norm G (lengthNormedGroup G L h).toNorm x = L x := rfl

theorem lengthNormedGroup_complete :
    @CompleteSpace G (lengthNormedGroup G L h).toMetricSpace.toUniformSpace :=
  h.choose_spec.2.2

theorem lengthNormedGroup_polish [PolishSpace G] :
    @PolishSpace G (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace := by
  rw [lengthNormedGroup_topology]
  infer_instance

/-- Genuine l1 rows for the fixed source length, with the exact lp norm metric. -/
abbrev LengthL1Rows := @L1Rows G (lengthNormedGroup G L h)

noncomputable def lengthL1RowHom : LengthL1Rows G L h →* (ℕ → G) :=
  @l1RowHom G (lengthNormedGroup G L h)

theorem lengthL1RowHom_injective : Function.Injective (lengthL1RowHom G L h) :=
  @l1RowHom_injective G (lengthNormedGroup G L h)

theorem lengthL1RowHom_range :
    Set.range (lengthL1RowHom G L h) = (CofinalSystem.finiteLengthRows L : Set (ℕ → G)) :=
  @l1RowHom_range_fixedLength G (lengthNormedGroup G L h) L
    (lengthNormedGroup_norm G L h)

instance lengthL1Complete : CompleteSpace (LengthL1Rows G L h) :=
  @l1RowsComplete G (lengthNormedGroup G L h) (lengthNormedGroup_complete G L h)

instance lengthL1Polish [PolishSpace G] : PolishSpace (LengthL1Rows G L h) := by
  have hp := lengthNormedGroup_polish G L h
  let n := lengthNormedGroup G L h
  have hs : @SeparableSpace G n.toMetricSpace.toUniformSpace.toTopologicalSpace :=
    @SecondCountableTopology.to_separableSpace G
      n.toMetricSpace.toUniformSpace.toTopologicalSpace hp.toSecondCountableTopology
  exact @l1RowsPolish G n hs (lengthNormedGroup_complete G L h)

theorem lengthL1_norm (f : LengthL1Rows G L h) :
    ‖f‖ = ∑' n : ℕ, L (lengthL1RowHom G L h f n) := by
  calc
    ‖f‖ = ∑' k : ℕ,
        @norm G (lengthNormedGroup G L h).toNorm
          (@l1RowHom G (lengthNormedGroup G L h) f k) :=
      @l1_norm_eq_tsum G (lengthNormedGroup G L h) f
    _ = ∑' k : ℕ, L (lengthL1RowHom G L h f k) :=
      tsum_congr fun k ↦ lengthNormedGroup_norm G L h _

theorem lengthL1_leftIsometric : IsIsometricSMul (LengthL1Rows G L h) (LengthL1Rows G L h) :=
  @l1Rows_leftIsometric G (lengthNormedGroup G L h)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
