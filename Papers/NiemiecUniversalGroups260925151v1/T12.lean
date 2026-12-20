module

public import Papers.NiemiecUniversalGroups260925151v1.T11
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Implications
public import Papers.NiemiecUniversalGroups260925151v1.Helpers.TorsionAmenability

/-! Exotic, whirly amenable and extremely amenable consequences of strong exoticness. -/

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

-- @node: thm:extremely-amenable-through-strongly-exotic
/-- Assume [the Niemiec characterization](hyp:niemiecCharacterization_of_gate),
[the Niemiec extension property](hyp:niemiecExtensionProperty_of_gate),
[the implications from Lévy to whirly amenability and from whirly to extreme
amenability](hyp:hlevyImplications),
[the implications from strong exoticness to exoticness and from amenable exoticness to whirly
amenability](hyp:hexoticImplications),
[existence of a nonzero pathological submeasure](hyp:pathologicalSubmeasureExists_of_gate), and
[strong exoticness of submeasure groups](hyp:submeasureGroupStrongExoticity_of_gate).
For [a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[an exponent equal to zero or at least two](hyp:hN), [the corresponding valued family member
is exotic, whirly amenable, and extremely amenable](goal). -/
theorem niemiecExoticWhirlyAndExtremelyAmenable
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (hlevyImplications : LevyWhirlyExtremeImplications.{u, v})
    (hexoticImplications : ExoticWhirlyImplications.{u, v})
    (pathologicalSubmeasureExists_of_gate : pathologicalSubmeasureExists.{u})
    (submeasureGroupStrongExoticity_of_gate : submeasureGroupStrongExoticity.{u, v})
    (r : ℝ≥0∞) (hr : ValidDiameterParameter r) (N : ℕ) (hN : ValidExponentParameter N) :
    Exotic.{u, v} (WithValue (U r N) (v r N)) ∧
      WhirlyAmenable.{u, v} (WithValue (U r N) (v r N)) ∧
        ExtremelyAmenable.{u, v} (WithValue (U r N) (v r N)) := by
  let G := WithValue (U r N) (v r N)
  have : IsTopologicalAddGroup G := SeminormedAddCommGroup.toIsTopologicalAddGroup
  have hs := niemiecStronglyExotic U v niemiecCharacterization_of_gate
    niemiecExtensionProperty_of_gate pathologicalSubmeasureExists_of_gate
    submeasureGroupStrongExoticity_of_gate r hr N hN
  have he : Exotic.{u, v} G := hexoticImplications.1 G hs
  have ha : Amenable.{u, v} G := amenable_of_denseFiniteOrder G
    (universalFamily_denseFiniteOrder U v niemiecCharacterization_of_gate r hr N hN)
  have hw : WhirlyAmenable.{u, v} G := hexoticImplications.2 G ha he
  exact ⟨he, hw, hlevyImplications.2 G hw⟩

end Papers.NiemiecUniversalGroups260925151v1
