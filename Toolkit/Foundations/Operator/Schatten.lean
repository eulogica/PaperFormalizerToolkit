module

public import Toolkit.Foundations.Operator.PowersStormer
public import Toolkit.Foundations.Operator.TraceDuality
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The Schatten classes of order one and two

This module fixes one Hilbert–Schmidt ideal and one trace-class ideal on every separable complex
Hilbert space, and states the results about them that the papers use: the ideal properties, the
duality of the trace class with the bounded operators, and the Powers–Størmer inequality. They are
constructed and proved in the modules `HilbertSchmidt`, `TraceClass`, `TraceDuality` and
`PowersStormer`.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The Hilbert--Schmidt ideal with its properties.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.32, pp. 826--829 (Cambridge University Press, 2001). -/
@[irreducible] def palmer_theorem_9_1_32 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] :
    HilbertSchmidtIdeal H := hilbertSchmidtIdeal H

/-- The trace-class ideal with its properties, following Definition 9.1.34 of the source. The
interface includes Equation (42) on p. 835, which identifies the Hilbert--Schmidt inner product with
the trace pairing.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.35, pp. 832--835 (Cambridge University Press, 2001). -/
@[irreducible] def palmer_theorem_9_1_35 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) : TraceClassIdeal H hs := traceClassIdeal hs

/-- The chosen Hilbert--Schmidt ideal on `H`. -/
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

/-- The chosen trace-class ideal on `H`. -/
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

/-- The trace-duality theorem: the dual of the trace class is the bounded operators.

Source: T. W. Palmer, *Banach Algebras and the General Theory of *-Algebras*,
vol. II, Theorem 9.1.39, pp. 838--839 (Cambridge University Press, 2001). -/
structure TraceDuality (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] where
  pairing : BoundedOperator H →ₗᵢ[ℂ] (Schatten1 H →L[ℂ] ℂ)
  pairing_eq : ∀ A x, pairing A x = (traceData H).trace ((traceData H).rightMultiply x A)
  /-- Every continuous linear functional on the trace class is given by this pairing. -/
  pairing_surjective : Function.Surjective pairing

/-- The dual of the trace class (Palmer, Theorem 9.1.39). -/
def palmer_theorem_9_1_39 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H] : TraceDuality H where
  pairing :=
    { toFun := fun A ↦ (traceDualIsometry (hsData H) A).comp
        (traceData H).equivTraceSpace.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun A B ↦ by rw [map_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c A ↦ by rw [map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply]
      norm_map' := fun A ↦ by
        rw [← (traceDualIsometry (hsData H)).norm_map A]
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _ }
  pairing_eq A x := by
    rw [(traceData H).trace_eq_diagSum (refBasis H), (traceData H).rightMultiply_operator]
    rfl
  pairing_surjective φ := by
    obtain ⟨A, hA⟩ := exists_tracePairing_eq (hsData H)
      (φ.comp (traceData H).equivTraceSpace.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨A, ContinuousLinearMap.ext fun x ↦ ?_⟩
    change tracePairing (hsData H) A ((traceData H).equivTraceSpace x) = φ x
    rw [hA]
    exact congrArg φ ((traceData H).equivTraceSpace.symm_apply_apply x)

/-- The positive trace-class specialization of the Powers--Størmer inequality. The witnesses
`rS` and `rT` are positive square roots realized in the Hilbert--Schmidt ideal.

Source: R. T. Powers and E. Størmer, “Free states of the canonical anticommutation relations,”
*Communications in Mathematical Physics* 16 (1970), Lemma 4.1, pp. 21--22,
DOI 10.1007/BF01645492. -/
theorem powers_stormer_lemma_4_1 (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
    (hs : HilbertSchmidtIdeal H) (tc : TraceClassIdeal H hs)
    (s t : tc.Space)
    (_hs_nonneg : 0 ≤ tc.toOperator s)
    (_ht_nonneg : 0 ≤ tc.toOperator t)
    (rS rT : hs.Space)
    (hrS_nonneg : 0 ≤ hs.toOperator rS)
    (hrT_nonneg : 0 ≤ hs.toOperator rT)
    (hrS_sq : (hs.toOperator rS).comp (hs.toOperator rS) = tc.toOperator s)
    (hrT_sq : (hs.toOperator rT).comp (hs.toOperator rT) = tc.toOperator t) :
    ‖rS - rT‖ ^ 2 ≤ ‖s - t‖ :=
  powersStormer tc s t rS rT hrS_nonneg hrT_nonneg hrS_sq hrT_sq

/-- The positive trace-class Powers--Størmer estimate, with both roots chosen canonically by
the trace-class interface. The S1 norm on the right is Tr(|S - T|); the S2 norms on the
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

/-- The Powers--Størmer estimate for the chosen Schatten 1 and Schatten 2 spaces. -/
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

/-- The positive cone in the chosen trace-class space S1. -/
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
