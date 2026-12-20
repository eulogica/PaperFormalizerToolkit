module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Quasi-states and pure states of a complex C*-algebra

The quasi-state space is the positive part of the closed dual unit ball, with its weak-star
topology. Positivity is expressed on squares, so no order instance is required on the algebra.
Pure states are its nonzero extreme points, as in Section 2.1 of arXiv:2509.20980v1.
Neither representation existence nor norm attainment is built into these definitions.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For a [complex C*-algebra](hyp:A,hA), the [quasi-state space](goal) consists of
continuous complex linear functionals that [take nonnegative real values on every
adjoint square](step:1) and [have operator norm at most one](step:2). -/
def quasiStateSpace (A : Type u) [hA : NonUnitalCStarAlgebra A] : Set (WeakDual ℂ A) :=
  {f | (∀ a : A, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0) ∧
    ‖f.toStrongDual‖ ≤ 1}

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- A [continuous complex linear functional on a complex C*-algebra](hyp:A,hA,f)
[is a pure state](goal) when [it is nonzero](step:1) and [is an extreme point of the
quasi-state space with respect to real convex combinations](step:2). -/
def IsPureState (f : WeakDual ℂ A) : Prop :=
  f ≠ 0 ∧ f ∈ (quasiStateSpace A).extremePoints ℝ

/-- For [a two-sided ideal of a complex C*-algebra](hyp:A,hA,I) and [an algebra
element](hyp:a), the [norm-attaining annihilator set](goal) consists of functionals that
[are quasi-states](step:1), [vanish on the ideal](step:2), and [evaluate the element's
adjoint square at the square of its distance from the ideal](step:3). -/
def idealNormAttainingQuasiStates (I : TwoSidedIdeal A) (a : A) : Set (WeakDual ℂ A) :=
  {f | f ∈ quasiStateSpace A ∧ (∀ x ∈ I, f x = 0) ∧
    f (star a * a) = (Metric.infDist a (I : Set A) ^ 2 : ℂ)}

end Toolkit.Tricks.Analysis.Normed
