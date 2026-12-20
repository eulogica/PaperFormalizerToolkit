module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Dynamics
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Concentration

/-! The declared Levy, whirly and extreme amenability implications. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: ass:levy-whirly-extreme-amenability-implications
/-- The [Levy, whirly, and extreme amenability implications](goal) assert that
[every metric additive Levy group is whirly amenable](step:1) and that
[every whirly amenable topological additive group is extremely amenable](step:2). -/
def LevyWhirlyExtremeImplications : Prop :=
  (∀ (G : Type u) [AddGroup G] [MetricSpace G],
    LevyGroup G → WhirlyAmenable.{u, v} G) ∧
  (∀ (G : Type u) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G],
    WhirlyAmenable.{u, v} G → ExtremelyAmenable.{u, v} G)

end Papers.NiemiecUniversalGroups260925151v1
