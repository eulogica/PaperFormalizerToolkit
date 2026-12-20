module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Urysohn
public import Papers.NiemiecUniversalGroups260925151v1.T1

/-! The cited metric isometry, without transported group or dynamical conclusions. -/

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
variable (Ur : ℝ≥0∞ → Type u) [∀ r, MetricSpace (Ur r)]

-- @node: lem:urysohn-isometry-niemiec-theorem-5-1
/-- For [a family of additive groups indexed by diameter and exponent](hyp:U),
[their group norms](hyp:v), and [a family of metric spaces indexed by diameter](hyp:Ur),
assuming [the valued groups satisfy Niemiec's characterization](hyp:_characterization),
[the metric isometry assertion](goal) says that, at every valid diameter parameter where
the metric space satisfies the Urysohn specification, it is isometric to the corresponding
exponent-zero valued group.

Piotr Niemiec (2013), Universal valued Abelian groups, Theorem 5.1.
Handle: cite:niemiec-theorem-5-1; https://arxiv.org/abs/1103.1623.
Only its exponent-zero metric isometry consequence is borrowed here. -/
def niemiecUrysohnIsometry (_characterization : niemiecCharacterization U v) : Sort 0 :=
  ∀ r : ℝ≥0∞, ValidDiameterParameter r → UrysohnSpecification Ur r →
    Nonempty (WithValue (U r 0) (v r 0) ≃ᵢ Ur r)

end Papers.NiemiecUniversalGroups260925151v1
