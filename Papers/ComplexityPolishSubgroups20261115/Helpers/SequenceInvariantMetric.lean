module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthRootPolish
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Actual invariant row and countable-product metrics

The convergent-row metric is the actual uniform metric on C(OnePoint Nat,G).
The countable product metric is Mathlib's weighted truncated tsum metric, whose
uniformity is the existing Pi uniformity. These are pieces of the CLI witness;
no CLI claim about a recursive subgroup is assumed or asserted here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Topology
open scoped OnePoint

variable {G : Type*} [NormedCommGroup G]

theorem convergentRow_mul_left_isometry (c : C(OnePoint ℕ, G)) :
    Isometry (fun f : C(OnePoint ℕ, G) ↦ c * f) := by
  apply isometry_iff_dist_eq.2
  intro f g
  rw [ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup]
  apply iSup_congr
  intro n
  exact dist_mul_left (c n) (f n) (g n)

theorem convergentRow_complete [CompleteSpace G] : CompleteSpace C(OnePoint ℕ, G) :=
  inferInstance

section CountableProduct

variable {ι : Type*} [Encodable ι] (F : ι → Type*) [∀ i, MetricSpace (F i)]

@[instance_reducible]
noncomputable def invariantPiMetric : MetricSpace (∀ i, F i) := PiCountable.metricSpace

theorem invariantPiMetric_uniformity :
    (invariantPiMetric F).toUniformSpace = Pi.uniformSpace F := rfl

theorem invariantPiMetric_complete [∀ i, CompleteSpace (F i)] :
    @CompleteSpace (∀ i, F i) (invariantPiMetric F).toUniformSpace := by
  rw [invariantPiMetric_uniformity]
  infer_instance

theorem invariantPiMetric_mul_left_isometry [∀ i, Group (F i)]
    [∀ i, IsIsometricSMul (F i) (F i)] (c : ∀ i, F i) :
    letI : MetricSpace (∀ i, F i) := invariantPiMetric F
    Isometry (fun f : ∀ i, F i ↦ c * f) := by
  let : MetricSpace (∀ i, F i) := invariantPiMetric F
  apply isometry_iff_dist_eq.2
  intro f g
  rw [PiCountable.dist_eq_tsum, PiCountable.dist_eq_tsum]
  apply tsum_congr
  intro i
  rw [Pi.mul_apply, Pi.mul_apply, dist_mul_left]

end CountableProduct
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
