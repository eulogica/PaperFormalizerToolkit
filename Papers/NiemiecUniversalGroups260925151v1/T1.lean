module

public import Papers.NiemiecUniversalGroups260925151v1.Basic

/-! The cited existence, uniqueness and characterization of the designated universal family. -/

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

-- @node: thm:niemiec-characterization
/-- For [a family of abelian groups indexed by diameter and exponent](hyp:U) with
[values on its members](hyp:v), the [Niemiec characterization](goal) asserts that for every
diameter equal to one or infinity and exponent equal to zero or at least two there is a group
[satisfying the universal group specification](step:1),
[isometrically additively equivalent to the designated family member](step:2), and
[isometrically additively equivalent to every group satisfying the same specification](step:3).

Piotr Niemiec (2013), Universal valued Abelian groups, Theorem 1.1.
Handle: cite:niemiec-theorem-1-1; https://arxiv.org/abs/1103.1623.
The existential witness is identified isometrically with the designated carrier and value.
No properties are built into the family data. -/
def niemiecCharacterization : Sort 0 :=
  ∀ r : ℝ≥0∞, ValidDiameterParameter r → ∀ N : ℕ, ValidExponentParameter N →
    ∃ (G : Type u) (_ : AddCommGroup G) (p : AddGroupNorm G),
      UniversalGroupSpecification G p r N ∧
      Nonempty (IsometricAddEquiv (WithValue G p) (WithValue (U r N) (v r N))) ∧
      ∀ (H : Type u) [AddCommGroup H] (q : AddGroupNorm H),
        UniversalGroupSpecification H q r N →
          Nonempty (IsometricAddEquiv (WithValue H q) (WithValue G p))
          -- @realizes \mathbb{G}_r(N)(designated isometry class of the unique witness)

-- @node: def:exact-halves-in-g-r-0-local-group
/-- For [a family U of abelian groups](hyp:U) with [values v](hyp:v), given
[its Niemiec characterization](hyp:_characterization) and [a diameter parameter r](hyp:r),
the [root group](goal) is the valued member of this family at diameter r and exponent zero.

@realizes \G_r(N)(the characterized universal family at exponent zero, with its value) -/
@[reducible] def rootGroup (_characterization : niemiecCharacterization U v) (r : ℝ≥0∞) :=
  WithValue (U r 0) (v r 0) -- @realizes p(the supplied value on the characterized group)

end Papers.NiemiecUniversalGroups260925151v1
