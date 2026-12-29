module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Interfaces of the Hilbert–Schmidt and trace-class ideals

The structures `HilbertSchmidtIdeal` and `TraceClassIdeal` list the properties of the two ideals
that are used elsewhere. The modules `HilbertSchmidt` and `TraceClass` construct them. -/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

open scoped BigOperators

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Bounded operators on a complex Hilbert space. -/
abbrev BoundedOperator (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

/-- The basis-sum characterization of a Hilbert--Schmidt operator. -/
def IsHilbertSchmidt (T : BoundedOperator H) : Prop :=
  ∃ (ι : Type u) (b : HilbertBasis ι ℂ H),
    Summable (fun i ↦ ‖T (b i)‖ ^ 2)

/-- Finite-rank bounded operators. -/
def IsFiniteRank (T : BoundedOperator H) : Prop :=
  Module.Finite ℂ (LinearMap.range T.toLinearMap)

/-- The Hilbert--Schmidt operators, with their Hilbert-space structure and ideal operations
(T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*, vol. II, Theorem 9.1.32). -/
structure HilbertSchmidtIdeal (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] where
  Space : Type u
  [normedAddGroup : NormedAddCommGroup Space]
  [innerProduct : InnerProductSpace ℂ Space]
  [complete : CompleteSpace Space]
  toOperator : Space →L[ℂ] BoundedOperator H
  injective : Function.Injective toOperator
  member : BoundedOperator H → Prop
  member_iff : ∀ T, member T ↔ IsHilbertSchmidt T
  range_iff : ∀ T, member T ↔ ∃ x, toOperator x = T
  norm_sq_eq_tsum : ∀ (ι : Type u) (b : HilbertBasis ι ℂ H) (x : Space),
    ‖x‖ ^ 2 = ∑' i, ‖toOperator x (b i)‖ ^ 2
  adjoint : Space → Space
  adjoint_operator : ∀ x, toOperator (adjoint x) = star (toOperator x)
  leftMultiply : BoundedOperator H → Space → Space
  leftMultiply_operator : ∀ A x, toOperator (leftMultiply A x) = A.comp (toOperator x)
  leftMultiply_bound : ∀ A x, ‖leftMultiply A x‖ ≤ ‖A‖ * ‖x‖
  rightMultiply : Space → BoundedOperator H → Space
  rightMultiply_operator : ∀ x A, toOperator (rightMultiply x A) = (toOperator x).comp A
  rightMultiply_bound : ∀ x A, ‖rightMultiply x A‖ ≤ ‖x‖ * ‖A‖
  finiteRank_dense : Dense {x : Space | IsFiniteRank (toOperator x)}

attribute [instance] HilbertSchmidtIdeal.normedAddGroup
attribute [instance] HilbertSchmidtIdeal.innerProduct
attribute [instance] HilbertSchmidtIdeal.complete

/-- Trace-class operators are the linear span of products of two Hilbert--Schmidt operators.
This is Palmer's Definition 9.1.34, expressed using the chosen Hilbert--Schmidt ideal. -/
def IsTraceClass (hs : HilbertSchmidtIdeal H) (T : BoundedOperator H) : Prop :=
  ∃ (n : ℕ) (f : Fin n → hs.Space × hs.Space),
    T = ∑ i, (hs.toOperator (f i).1).comp (hs.toOperator (f i).2)

/-- The trace-class Banach *-ideal, with trace and bounded-operator actions.
See Palmer, Theorem 9.1.35, for its Banach ideal, trace, cyclicity, and density facts. -/
structure TraceClassIdeal (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) where
  Space : Type u
  [normedAddGroup : NormedAddCommGroup Space]
  [normedSpace : NormedSpace ℂ Space]
  [complete : CompleteSpace Space]
  toOperator : Space →L[ℂ] BoundedOperator H
  injective : Function.Injective toOperator
  member : BoundedOperator H → Prop
  member_iff : ∀ T, member T ↔ IsTraceClass hs T
  range_iff : ∀ T, member T ↔ ∃ x, toOperator x = T
  trace : Space →L[ℂ] ℂ
  adjoint : Space → Space
  adjoint_operator : ∀ x, toOperator (adjoint x) = star (toOperator x)
  leftMultiply : BoundedOperator H → Space → Space
  leftMultiply_operator : ∀ A x, toOperator (leftMultiply A x) = A.comp (toOperator x)
  leftMultiply_bound : ∀ A x, ‖leftMultiply A x‖ ≤ ‖A‖ * ‖x‖
  rightMultiply : Space → BoundedOperator H → Space
  rightMultiply_operator : ∀ x A, toOperator (rightMultiply x A) = (toOperator x).comp A
  rightMultiply_bound : ∀ x A, ‖rightMultiply x A‖ ≤ ‖x‖ * ‖A‖
  product : hs.Space → hs.Space → Space
  product_operator : ∀ x y,
    toOperator (product x y) = (hs.toOperator x).comp (hs.toOperator y)
  /-- Palmer's Hilbert--Schmidt pairing identity, with Mathlib's second-variable-linear
  convention: the inner product of x and y is Tr(x† y). -/
  hilbertSchmidt_inner_trace : ∀ x y : hs.Space,
    inner ℂ x y = trace (product (hs.adjoint x) y)
  trace_product_cyclic : ∀ x y, trace (product x y) = trace (product y x)
  trace_bounded_cyclic : ∀ A x,
    trace (leftMultiply A x) = trace (rightMultiply x A)
  trace_norm_bound : ∀ x, ‖trace x‖ ≤ ‖x‖
  /-- The absolute value operator, represented as the CFC square root of T† T. -/
  absoluteValue : Space → Space
  absoluteValue_operator : ∀ x,
    toOperator (absoluteValue x) =
      CFC.sqrt (star (toOperator x) * toOperator x)
  /-- Palmer's trace norm Tr(|T|); the S1 norm on Space is exactly this value. -/
  trace_norm_eq_trace_absoluteValue : ∀ x,
    ‖x‖ = Complex.re (trace (absoluteValue x))
  /-- The canonical positive square root of a positive trace-class operator is Hilbert--Schmidt. -/
  positiveSqrt : ∀ (x : Space), 0 ≤ toOperator x → hs.Space
  positiveSqrt_operator : ∀ (x : Space) (hx : 0 ≤ toOperator x),
    hs.toOperator (positiveSqrt x hx) = CFC.sqrt (toOperator x)
  finiteRank_dense : Dense {x : Space | IsFiniteRank (toOperator x)}

attribute [instance] TraceClassIdeal.normedAddGroup
attribute [instance] TraceClassIdeal.normedSpace
attribute [instance] TraceClassIdeal.complete

end Toolkit.Foundations.Operator.Schatten

end
