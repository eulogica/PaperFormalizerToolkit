module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Valued
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.TransferInstance
public import Mathlib.Algebra.Group.TransferInstance

/-! The genuine universal ultrahomogeneous metric-space specification for Urysohn spaces. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u
open TopologicalSpace
open scoped ENNReal

-- @env: S6
variable (U : ℝ≥0∞ → Type u) [∀ r, MetricSpace (U r)]

/-- For [a family of metric spaces indexed by diameter parameters](hyp:U) and
[a diameter parameter r](hyp:r), [the Urysohn specification](goal) requires the space at r
to be [nonempty](step:1), [complete](step:2), and [separable](step:3), to
[have diameter exactly one when r is one](step:4), to
[contain an isometric copy of every separable metric space in the same universe, with
distances bounded by one when r is one](step:5), and to
[extend every isometry between finite subsets to an isometry of the entire space onto itself](step:6). -/
def UrysohnSpecification (r : ℝ≥0∞) : Prop :=
  Nonempty (U r) ∧ -- @realizes \mathbb U_r(nonempty)
  CompleteSpace (U r) ∧ -- @realizes \mathbb U_r(complete metric)
  SeparableSpace (U r) ∧ -- @realizes \mathbb U_r(separable)
  (r = 1 → (∀ x y : U r, dist x y ≤ 1) ∧
    ∃ x y : U r, dist x y = 1) ∧ -- @realizes \mathbb U_r(sphere diameter exactly one)
  (∀ (X : Type u) [MetricSpace X] [SeparableSpace X],
    (r = 1 → ∀ x y : X, dist x y ≤ 1) →
      ∃ f : X → U r, Isometry f) ∧ -- @realizes \mathbb U_r(metric universality)
  (∀ (A B : Finset (U r)) (e : A ≃ᵢ B),
    ∃ E : U r ≃ᵢ U r, ∀ a : A, E a = e a) -- @realizes \mathbb U_r(ultrahomogeneous)

-- @node: def:group-structure-on-urysohn-sphere-spaces
/-- Given [a family of metric spaces indexed by diameter parameters](hyp:U),
[a guarantee that each valid parameter gives a space satisfying the Urysohn specification](hyp:hU),
and [a diameter parameter r](hyp:r), [the selected Urysohn space](goal) is the member
of the family at r.

@realizes \mathbb U_r(the specified complete separable universal ultrahomogeneous family)
@realizes \mathbb U(the family at infinity) -/
def urysohnSpaces (hU : ∀ r, ValidDiameterParameter r → UrysohnSpecification U r)
    (r : ℝ≥0∞) := U r

end Papers.NiemiecUniversalGroups260925151v1
