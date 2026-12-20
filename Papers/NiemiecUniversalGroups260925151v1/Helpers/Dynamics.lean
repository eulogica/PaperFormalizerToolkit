module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Representations
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Topology.Baire.Lemmas

/-! Compact actions, amenability, and dense cyclic subgroups. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open MeasureTheory

variable (G : Type u) [AddGroup G] [TopologicalSpace G]

/-- For [a group equipped with a topology and acting on a measurable topological space](hyp:G) and
[a measure on that space](hyp:μ), [invariance of the measure](goal) means that translating
by any group element leaves the measure unchanged. -/
def InvariantActionMeasure {X : Type v} [TopologicalSpace X] [MeasurableSpace X]
    [AddAction G X] (μ : Measure X) : Prop :=
  ∀ g : G, Measure.map (fun x : X ↦ g +ᵥ x) μ = μ

/-- [A group equipped with a topology](hyp:G) is [amenable](goal) if every continuous
action on a nonempty compact Hausdorff space admits a Borel measure that
[has total mass one](step:1), [is regular](step:2), and
[is unchanged by every group element's action](step:3). -/
def Amenable : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X],
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ InvariantActionMeasure G μ

/-- [A group equipped with a topology](hyp:G) is [extremely amenable](goal) if every continuous action
on a nonempty compact Hausdorff space has a point fixed by every group element. -/
def ExtremelyAmenable : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [AddAction G X] [ContinuousVAdd G X], ∃ x : X, ∀ g : G, g +ᵥ x = x

-- @node: def:whirly-amenable-group
/-- [A group equipped with a topology](hyp:G) is [whirly amenable](goal) when
[it is amenable](step:1) and [every regular invariant Borel probability measure for any
continuous action on a compact Hausdorff space assigns probability one to the set of
points fixed by all group elements](step:2).
@realizes \Gen(G)(elements whose cyclic subgroups are topologically dense) -/
structure WhirlyAmenable : Prop where
  amenable : Amenable.{u, v} G
  fixed_support : ∀ (X : Type v) -- @realizes X(compact-action carrier)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] -- @realizes X(compact Hausdorff)
    [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X]
    (μ : Measure X) -- @realizes \mu(Borel measure for this action)
    [IsProbabilityMeasure μ] [μ.Regular], -- @realizes \mu(regular probability measure)
      InvariantActionMeasure G μ → -- @realizes \mu(invariant for this action)
        μ {x : X | ∀ g : G, g +ᵥ x = x} = 1 -- @realizes \mu(supported on fixed points)

-- @node: def:monothetic-group
/-- [A group equipped with a topology](hyp:G) is [monothetic](goal) if
[some element generates a cyclic subgroup that is dense in the group](step:1). -/
structure Monothetic : Prop where
  dense_cyclic : ∃ x : G, Dense (AddSubgroup.zmultiples x : Set G)

-- @node: def:topological-generators
/-- For [a group equipped with a topology](hyp:G), its [set of topological generators](goal) consists
of the elements whose cyclic subgroups are dense in the group.
@realizes \Gen(G)(elements whose cyclic subgroups are topologically dense)
-/
def topologicalGenerators : Set G := {x | Dense (AddSubgroup.zmultiples x : Set G)}

-- @node: ass:exotic-whirly-amenability-implications
/-- The [exoticness and whirly amenability implication property](goal) asserts that, for
every topological group, [strong exoticness implies exoticness](step:1), and
[amenability together with exoticness implies whirly amenability](step:2). -/
def ExoticWhirlyImplications : Prop :=
  (∀ (A : Type u) [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A],
    StronglyExotic.{u, v} A → Exotic.{u, v} A) ∧
  (∀ (A : Type u) [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A],
    Amenable.{u, v} A → Exotic.{u, v} A → WhirlyAmenable.{u, v} A)

end Papers.NiemiecUniversalGroups260925151v1
