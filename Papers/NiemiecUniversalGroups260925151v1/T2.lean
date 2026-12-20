module

public import Papers.NiemiecUniversalGroups260925151v1.T1

/-! The cited extension property, as a proposition assumed by its consumers. -/

@[expose] public section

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

-- @node: thm:extension-property-for-g-r-n
/-- For [a family of abelian groups U](hyp:U) with [values v](hyp:v) and
[Niemiec's characterization of the family](hyp:hChar), the [extension property](goal)
asserts that, at every allowed diameter and exponent,
a continuous additive map from a closed subgroup of a group in the corresponding valued class,
with compact closure of its range in the family member, extends continuously to the whole group
with the same kernel; topological embeddings and isometries also admit extensions of the same kind.

Piotr Niemiec (2013), Universal valued Abelian groups, Theorem 1.2(a).
Handle: cite:niemiec-theorem-1-2a; https://arxiv.org/abs/1103.1623. -/
def niemiecExtensionProperty (hChar : niemiecCharacterization U v) : Sort 0 :=
  ∀ r : ℝ≥0∞, ValidDiameterParameter r → ∀ N : ℕ, ValidExponentParameter N →
    ∀ (H : Type u) [AddCommGroup H] (q : AddGroupNorm H),
      InValuedClass H q r N → ∀ (K : AddSubgroup (WithValue H q))
        (φ : K →+ WithValue (U r N) (v r N)),
        ExtensionClosedSubgroup q K → ExtensionCompactRangeHom q (v r N) K φ →
          ExtensionConclusion q (v r N) K φ

end Papers.NiemiecUniversalGroups260925151v1
