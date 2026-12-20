module

public import Papers.NiemiecUniversalGroups260925151v1.T8
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Implications

/-! Whirly and extreme amenability from Levy concentration. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: thm:extreme-amenable-through-levy
/-- For a family of abelian groups with group norms, assume
[Niemiec's existence and uniqueness characterization](hyp:niemiecCharacterization_of_gate),
[his extension property for homomorphisms](hyp:niemiecExtensionProperty_of_gate),
[the implications from Levy concentration to whirly amenability and from whirly amenability
to extreme amenability](hyp:himplications), and
[the discrete product concentration bounds](hyp:hconcentration). For
[a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent parameter](hyp:N) [equal to zero or at least two](hyp:hN),
[the corresponding normed group is both whirly amenable and extremely amenable: it is
amenable, every regular invariant Borel probability measure for a continuous compact
Hausdorff action gives full measure to the fixed points, and every continuous action on a
nonempty compact Hausdorff space has a fixed point](goal). -/
theorem niemiecWhirlyAndExtremelyAmenable
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (himplications : LevyWhirlyExtremeImplications.{u, v})
    (hconcentration : DiscreteProductConcentration.{u})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    WhirlyAmenable.{u, v} (WithValue (U r N) (v r N)) ∧
      ExtremelyAmenable.{u, v} (WithValue (U r N) (v r N)) := by
  have hlevy := niemiecLevy U v niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate hconcentration r hr N hN
  have : IsTopologicalAddGroup (WithValue (U r N) (v r N)) := hlevy.topological_group
  have hwhirly := himplications.1 (WithValue (U r N) (v r N)) hlevy
  exact ⟨hwhirly, himplications.2 (WithValue (U r N) (v r N)) hwhirly⟩

end Papers.NiemiecUniversalGroups260925151v1
