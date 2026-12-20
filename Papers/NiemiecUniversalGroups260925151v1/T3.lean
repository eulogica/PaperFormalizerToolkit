module

public import Papers.NiemiecUniversalGroups260925151v1.T1

/-! The cited characterization by finite approximate extension and dense torsion. -/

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

-- @node: prop:characterizing-niemiec-groups-in-terms-of-approximate-extension-property
/-- For [a family of abelian groups U](hyp:U) with [values v](hyp:v) and
[Niemiec's characterization of the family](hyp:hChar), the
[approximate characterization](goal) asserts that, at every allowed diameter and exponent,
the completion of any countable group in the corresponding valued class is isometrically
additively equivalent to the family member, provided its values lie in an admissible set,
it has the corresponding approximate extension property, and its finite-order elements are dense.

Piotr Niemiec (2013), Universal valued Abelian groups, Proposition 3.10(C).
Handle: cite:niemiec-proposition-3-10c; https://arxiv.org/abs/1103.1623. -/
def niemiecApproximateCharacterization (hChar : niemiecCharacterization U v) : Sort 0 :=
  ∀ r : ℝ≥0∞, ValidDiameterParameter r → ∀ N : ℕ, ValidExponentParameter N →
    ∀ Q : Set ℝ≥0, AdmissibleValues Q →
    ∀ (G : Type u) [AddCommGroup G] (p : AddGroupNorm G), Countable G →
      InValuedClass G p r N → QValued G p Q →
      ApproximateExtensionProperty p r N Q → DenseFiniteOrderElements G p →
        Nonempty (IsometricAddEquiv (valuedCompletion G p) (WithValue (U r N) (v r N)))

end Papers.NiemiecUniversalGroups260925151v1
