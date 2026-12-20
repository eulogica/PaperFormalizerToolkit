module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ValueSpaces
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Dynamics

/-! The actual extreme-amenability locus in the pointwise value spaces. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

/-- For [an additive commutative group G](hyp:G) and [a diameter parameter r](hyp:r),
[the set of values with extremely amenable completions](goal) consists of the invariant
group norms, bounded by one when r is one, whose metric completions have a fixed point
in every continuous action on a nonempty compact Hausdorff space. -/
def ExtremelyAmenableCompletionValues (G : Type u) [AddCommGroup G] (r : ℝ≥0∞) :
    Set (invariantValues G r) :=
  {lam | ExtremelyAmenable.{u, v} (valuedCompletion G lam.val)}
    -- @realizes \mathfrak{E}(bounded values with genuinely extremely amenable completions when r=1)

end Papers.NiemiecUniversalGroups260925151v1
