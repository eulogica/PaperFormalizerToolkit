module

public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The fixed invariant length in the sequence-construction premise

The source's length is actual GroupNorm data. Compatibility/completeness refer to
the metric given by that same length, with the original topology unchanged. These
are the paper's stated base-group assumptions, not assertions about any stage.
The adapter below preserves an already realized metric and installs norm = L_G;
it cannot identify an arbitrary metric with the fixed invariant length.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace

namespace SequenceGroups

variable {G : Type*} [CommGroup G]

/-- The exact compatible complete invariant-length premise on the original base group. -/
def CompatibleCompleteGroupNorm [t : TopologicalSpace G] (L : GroupNorm G) : Prop :=
  ∃ m : MetricSpace G,
    m.toUniformSpace.toTopologicalSpace = t ∧
    (∀ x y : G, @dist G m.toDist x y = L (x⁻¹ * y)) ∧
    @CompleteSpace G m.toUniformSpace

section MetricRealization

variable [MetricSpace G] (L : GroupNorm G)
  (hL : ∀ x y : G, dist x y = L (x⁻¹ * y))

/-- Install the fixed length as the norm, retaining the exact given length metric. -/
@[instance_reducible]
noncomputable def normedCommGroupOfLength : NormedCommGroup G := by
  let : Norm G := ⟨L⟩
  refine NormedCommGroup.ofMulDist ?_ ?_
  · intro x
    change L x = dist 1 x
    simpa only [inv_one, one_mul] using (hL 1 x).symm
  · intro x y z
    rw [hL, hL]
    simp [mul_inv_rev, mul_assoc]

@[simp] theorem normedCommGroupOfLength_norm (x : G) :
    @norm G (normedCommGroupOfLength L hL).toNorm x = L x := rfl

theorem normedCommGroupOfLength_metric :
    (normedCommGroupOfLength L hL).toMetricSpace = (inferInstance : MetricSpace G) := rfl

end MetricRealization
end SequenceGroups

/-- The manuscript's nondiscrete abelian Polish base with its fixed complete length.
The algebraic/Polish structures are explicit parameters; the length premise is literal. -/
def SequenceConstructionBase (G : Type*) [CommGroup G] [TopologicalSpace G] [PolishSpace G]
    (L : GroupNorm G) : Prop :=
  ¬ DiscreteTopology G ∧ SequenceGroups.CompatibleCompleteGroupNorm L

end Papers.ComplexityPolishSubgroups20261115
