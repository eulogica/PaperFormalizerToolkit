module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
Source-backed trace-ideal interface for the Dixmier-spectra formalization.
Each literature axiom is separately named and source-registered.
-/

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

/-- The Hilbert--Schmidt operators, with their Hilbert-space structure and ideal operations.
The source-backed existence statement is Palmer, Theorem 9.1.32. -/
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

/-- Palmer's Hilbert--Schmidt ideal theorem, in a bundled Lean interface.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.32, pp. 826--829 (Cambridge University Press, 2001). -/
axiom palmer_theorem_9_1_32 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    HilbertSchmidtIdeal H

/-- Trace-class operators are the linear span of products of two Hilbert--Schmidt operators.
This is Palmer's Definition 9.1.34, expressed using the chosen Hilbert--Schmidt ideal. -/
def IsTraceClass (hs : HilbertSchmidtIdeal H) (T : BoundedOperator H) : Prop :=
  ∃ (n : ℕ) (f : Fin n → hs.Space × hs.Space),
    T = ∑ i, (hs.toOperator (f i).1).comp (hs.toOperator (f i).2)

/-- The trace-class Banach *-ideal, with trace and bounded-operator actions.
Its Banach ideal, trace, cyclicity, and density facts come from Palmer, Theorem 9.1.35. -/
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

/-- Palmer's trace-class ideal theorem, following Definition 9.1.34. The interface includes
Equation (42) on p. 835, identifying the Hilbert--Schmidt inner product with the trace pairing.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.35, pp. 832--835 (Cambridge University Press, 2001). -/
axiom palmer_theorem_9_1_35 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) : TraceClassIdeal H hs

/-- The canonical source-selected Hilbert--Schmidt ideal on `H`. -/
noncomputable def hsData (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :=
  palmer_theorem_9_1_32 H

/-- Schatten 2: the Hilbert--Schmidt operators on `H`. -/
abbrev Schatten2 (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SecondCountableTopology H] := (hsData H).Space

instance instSchatten2NormedAddGroup (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    NormedAddCommGroup (Schatten2 H) := (hsData H).normedAddGroup

instance instSchatten2NormedSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    NormedSpace ℂ (Schatten2 H) := (hsData H).innerProduct.toNormedSpace

instance instSchatten2InnerProduct (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    InnerProductSpace ℂ (Schatten2 H) := (hsData H).innerProduct

instance instSchatten2Complete (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    CompleteSpace (Schatten2 H) := (hsData H).complete

/-- The canonical source-selected trace-class ideal on `H`. -/
noncomputable def traceData (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :=
  palmer_theorem_9_1_35 H (hsData H)

/-- Schatten 1: the trace-class operators on `H`. -/
abbrev Schatten1 (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SecondCountableTopology H] := (traceData H).Space

instance instSchatten1NormedAddGroup (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    NormedAddCommGroup (Schatten1 H) := (traceData H).normedAddGroup

instance instSchatten1NormedSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    NormedSpace ℂ (Schatten1 H) := (traceData H).normedSpace

instance instSchatten1Complete (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    CompleteSpace (Schatten1 H) := (traceData H).complete

/-- The published trace-duality theorem: the dual of the trace class is the bounded operators.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.39, pp. 838--839 (Cambridge University Press, 2001). -/
structure TraceDuality (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] where
  pairing : BoundedOperator H →ₗᵢ[ℂ] (Schatten1 H →L[ℂ] ℂ)
  pairing_eq : ∀ A x, pairing A x = (traceData H).trace ((traceData H).rightMultiply x A)
  /-- Every continuous linear functional on the trace class is given by this pairing. -/
  pairing_surjective : Function.Surjective pairing

/-- Palmer's trace-duality theorem, in its Banach-dual formulation. -/
axiom palmer_theorem_9_1_39 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] : TraceDuality H

/-- The positive trace-class specialization of the Powers--Størmer inequality. The witnesses
`rS` and `rT` are positive square roots realized in the Hilbert--Schmidt ideal.

Source: R. T. Powers and E. Størmer, “Free states of the canonical anticommutation relations,”
*Communications in Mathematical Physics* 16 (1970), Lemma 4.1, pp. 21--22,
DOI 10.1007/BF01645492. This named axiom replaces the draft's local reproduction of that proof. -/
axiom powers_stormer_lemma_4_1 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) (tc : TraceClassIdeal H hs)
    (s t : tc.Space)
    (hs_nonneg : 0 ≤ tc.toOperator s)
    (ht_nonneg : 0 ≤ tc.toOperator t)
    (rS rT : hs.Space)
    (hrS_nonneg : 0 ≤ hs.toOperator rS)
    (hrT_nonneg : 0 ≤ hs.toOperator rT)
    (hrS_sq : (hs.toOperator rS).comp (hs.toOperator rS) = tc.toOperator s)
    (hrT_sq : (hs.toOperator rT).comp (hs.toOperator rT) = tc.toOperator t) :
    ‖rS - rT‖ ^ 2 ≤ ‖s - t‖

/-- The positive trace-class Powers--Størmer estimate, with both roots chosen canonically by
Palmer's trace-class interface. The S1 norm on the right is Tr(|S - T|); the S2 norms on the
left are the Hilbert-basis-sum norms. -/
theorem powers_stormer_positive_trace_class
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (hs : HilbertSchmidtIdeal H)
    (tc : TraceClassIdeal H hs) (s t : tc.Space)
    (hs_nonneg : 0 ≤ tc.toOperator s)
    (ht_nonneg : 0 ≤ tc.toOperator t) :
    ‖tc.positiveSqrt s hs_nonneg - tc.positiveSqrt t ht_nonneg‖ ^ 2 ≤ ‖s - t‖ := by
  let rS := tc.positiveSqrt s hs_nonneg
  let rT := tc.positiveSqrt t ht_nonneg
  have hrS_op : hs.toOperator rS = CFC.sqrt (tc.toOperator s) :=
    tc.positiveSqrt_operator s hs_nonneg
  have hrT_op : hs.toOperator rT = CFC.sqrt (tc.toOperator t) :=
    tc.positiveSqrt_operator t ht_nonneg
  have hrS_nonneg : 0 ≤ hs.toOperator rS := by
    rw [hrS_op]
    exact CFC.sqrt_nonneg _
  have hrT_nonneg : 0 ≤ hs.toOperator rT := by
    rw [hrT_op]
    exact CFC.sqrt_nonneg _
  have hrS_sq : (hs.toOperator rS).comp (hs.toOperator rS) = tc.toOperator s := by
    rw [hrS_op]
    change CFC.sqrt (tc.toOperator s) * CFC.sqrt (tc.toOperator s) = tc.toOperator s
    exact CFC.sqrt_mul_sqrt_self _ hs_nonneg
  have hrT_sq : (hs.toOperator rT).comp (hs.toOperator rT) = tc.toOperator t := by
    rw [hrT_op]
    change CFC.sqrt (tc.toOperator t) * CFC.sqrt (tc.toOperator t) = tc.toOperator t
    exact CFC.sqrt_mul_sqrt_self _ ht_nonneg
  exact powers_stormer_lemma_4_1 H hs tc s t hs_nonneg ht_nonneg rS rT
    hrS_nonneg hrT_nonneg hrS_sq hrT_sq

/-- The Powers--Størmer estimate for the source-selected Schatten 1 and Schatten 2 spaces.
After unfolding the chosen source data, its only nonstandard proof inputs are Palmer 9.1.32,
Palmer 9.1.35, and the single Powers--Størmer Lemma 4.1 gate. -/
theorem powers_stormer_schatten1_of_order
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (s t : Schatten1 H)
    (hs_nonneg : 0 ≤ (traceData H).toOperator s)
    (ht_nonneg : 0 ≤ (traceData H).toOperator t) :
    ‖(traceData H).positiveSqrt s hs_nonneg -
      (traceData H).positiveSqrt t ht_nonneg‖ ^ 2 ≤ ‖s - t‖ :=
  powers_stormer_positive_trace_class H (hsData H) (traceData H) s t hs_nonneg ht_nonneg

/-- The paper-facing Powers--Størmer estimate for positive trace-class operators.
The positivity hypotheses use Mathlib's Hilbert-operator predicate, converted to the pinned
CStar order by ContinuousLinearMap.nonneg_iff_isPositive. -/
theorem powers_stormer_schatten1
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] (s t : Schatten1 H)
    (hs_nonneg : ContinuousLinearMap.IsPositive ((traceData H).toOperator s))
    (ht_nonneg : ContinuousLinearMap.IsPositive ((traceData H).toOperator t)) :
    ‖(traceData H).positiveSqrt s
        ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hs_nonneg) -
      (traceData H).positiveSqrt t
        ((ContinuousLinearMap.nonneg_iff_isPositive _).2 ht_nonneg)‖ ^ 2 ≤ ‖s - t‖ := by
  exact powers_stormer_schatten1_of_order H s t
    ((ContinuousLinearMap.nonneg_iff_isPositive _).2 hs_nonneg)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).2 ht_nonneg)

/-- The positive cone in the source-selected trace-class space S1. -/
abbrev PositiveSchatten1
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] :=
  {s : Schatten1 H // 0 ≤ (traceData H).toOperator s}

/-- The canonical positive square-root map from the positive cone of S1 to S2. -/
noncomputable def positiveSchatten1Sqrt
    (s : PositiveSchatten1 H) : Schatten2 H :=
  (traceData H).positiveSqrt s.1 s.2

/-- Powers--Størmer gives a 1/2-Hölder modulus for the positive square-root map. -/
theorem positiveSchatten1Sqrt_hölder
    (s t : PositiveSchatten1 H) :
    ‖positiveSchatten1Sqrt s - positiveSchatten1Sqrt t‖ ^ 2 ≤
      ‖(s : Schatten1 H) - (t : Schatten1 H)‖ := by
  exact powers_stormer_schatten1_of_order H s.1 t.1 s.2 t.2

/-- The positive square-root map S1⁺ → S2 is continuous; the preceding estimate gives its
1/2-Hölder modulus. -/
theorem continuous_positiveSchatten1Sqrt :
    Continuous (positiveSchatten1Sqrt (H := H)) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ 2, by positivity, ?_⟩
  intro t ht
  have hsource : ‖(t : Schatten1 H) - (s : Schatten1 H)‖ < ε ^ 2 := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using ht
  have hholder := positiveSchatten1Sqrt_hölder t s
  have htarget : dist (positiveSchatten1Sqrt t) (positiveSchatten1Sqrt s) < ε := by
    rw [dist_eq_norm]
    have hnonneg : 0 ≤ ‖positiveSchatten1Sqrt t - positiveSchatten1Sqrt s‖ :=
      norm_nonneg _
    nlinarith
  exact htarget

end Toolkit.Foundations.Operator.Schatten

end
