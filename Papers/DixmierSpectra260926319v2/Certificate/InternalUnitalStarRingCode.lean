module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCartesianProduct
public import Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTermEquationOn
public import Papers.DixmierSpectra260926319v2.Certificate.InternalGraphTermDecoding
public import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.FinCases

/-!
# Represented unital star-ring equations

The underlying carrier and operation graphs are explicit parameters.
All algebraic identities are compiled by the graph-term construction.
The norm, complex scalar action, positivity, and completeness are
additional data for the C*-algebra interpretation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

inductive InternalStarRingConstant where
  | zero
  | one

inductive InternalStarRingUnary where
  | neg
  | star

inductive InternalStarRingBinary where
  | add
  | mul

private abbrev StarRingTerm :=
  InternalGraphTerm (Fin 3) InternalStarRingConstant InternalStarRingUnary InternalStarRingBinary

private def starRingLawTerms : Fin 14 → StarRingTerm × StarRingTerm :=
  let x : StarRingTerm := .var 0
  let y : StarRingTerm := .var 1
  let z : StarRingTerm := .var 2
  let zero : StarRingTerm := .const .zero
  let one : StarRingTerm := .const .one
  let neg (t : StarRingTerm) : StarRingTerm := .unary .neg t
  let star (t : StarRingTerm) : StarRingTerm := .unary .star t
  let add (s t : StarRingTerm) : StarRingTerm := .binary .add s t
  let mul (s t : StarRingTerm) : StarRingTerm := .binary .mul s t
  ![(add (add x y) z, add x (add y z)),
    (add x y, add y x),
    (add zero x, x),
    (add (neg x) x, zero),
    (mul (mul x y) z, mul x (mul y z)),
    (mul one x, x),
    (mul x one, x),
    (mul x (add y z), add (mul x y) (mul x z)),
    (mul (add x y) z, add (mul x z) (mul y z)),
    (star (star x), x),
    (star (add x y), add (star x) (star y)),
    (star (mul x y), mul (star y) (star x)),
    (star one, one),
    (star zero, zero)]

private def starRingConstantMap {α : Type*} (zero one : α) : InternalStarRingConstant → α
  | .zero => zero
  | .one => one

private def starRingUnaryMap {α : Type*} (neg star : α) : InternalStarRingUnary → α
  | .neg => neg
  | .star => star

private def starRingBinaryMap {α : Type*} (add mul : α) : InternalStarRingBinary → α
  | .add => add
  | .mul => mul

/-- The carrier, constants and exact operation graphs satisfy the stated unital star-ring laws. -/
@[no_expose] def IsInternalUnitalStarRingCode (M : MembershipModel)
    (carrier square zero one add neg mul star : M.Carrier) : Prop :=
  IsInternalCartesianProduct M carrier carrier square ∧
    M.mem zero carrier ∧ M.mem one carrier ∧
    IsInternalFunctionGraphInto M square carrier add ∧
    IsInternalFunctionGraphInto M carrier carrier neg ∧
    IsInternalFunctionGraphInto M square carrier mul ∧
    IsInternalFunctionGraphInto M carrier carrier star ∧
    ∀ law : Fin 14, ∀ values : Fin 3 → M.Carrier, (∀ i, M.mem (values i) carrier) →
      InternalGraphTerm.SameValue M values
        (starRingConstantMap zero one) (starRingUnaryMap neg star) (starRingBinaryMap add mul)
        (starRingLawTerms law).1 (starRingLawTerms law).2

/-- A membership-language presentation of the unital star-ring part of the algebra. -/
@[no_expose] noncomputable def internalUnitalStarRingCodeFormula {α : Type*}
    (carrier square zero one add neg mul star : α) : MembershipLanguage.Formula α :=
  internalCartesianProductFormula carrier carrier square ⊓
    (memAt zero carrier ⊓ (memAt one carrier ⊓
      (internalFunctionGraphIntoFormula square carrier add ⊓
        (internalFunctionGraphIntoFormula carrier carrier neg ⊓
          (internalFunctionGraphIntoFormula square carrier mul ⊓
            (internalFunctionGraphIntoFormula carrier carrier star ⊓
              Formula.iInf fun law : Fin 14 =>
                InternalGraphTerm.equationOnFormula (starRingLawTerms law).1 (starRingLawTerms law).2
                  (fun _ => carrier) (starRingConstantMap zero one) (starRingUnaryMap neg star)
                  (starRingBinaryMap add mul)))))))

theorem internalUnitalStarRingCodeFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (carrier square zero one add neg mul star : α) :
    (internalUnitalStarRingCodeFormula carrier square zero one add neg mul star).Realize v ↔
      IsInternalUnitalStarRingCode M (v carrier) (v square) (v zero) (v one)
        (v add) (v neg) (v mul) (v star) := by
  have hConstant : v ∘ starRingConstantMap zero one = starRingConstantMap (v zero) (v one) := by
    funext i
    cases i <;> rfl
  have hUnary : v ∘ starRingUnaryMap neg star = starRingUnaryMap (v neg) (v star) := by
    funext i
    cases i <;> rfl
  have hBinary : v ∘ starRingBinaryMap add mul = starRingBinaryMap (v add) (v mul) := by
    funext i
    cases i <;> rfl
  simp only [internalUnitalStarRingCodeFormula, IsInternalUnitalStarRingCode, Formula.realize_inf,
    internalCartesianProductFormula_realizes M, realize_memAt M, internalFunctionGraphIntoFormula_realizes M,
    Formula.realize_iInf, InternalGraphTerm.equationOnFormula_realizes M, hConstant, hUnary, hBinary]

/-- Under faithful decoding of the graph operations, the ambient unital star-ring identities
realize the represented identities. -/
theorem isInternalUnitalStarRingCode_of_decoding (M : MembershipModel)
    {carrier square zero one add neg mul starGraph : M.Carrier}
    {A : Type*} [Ring A] [StarRing A]
    (decode : {x : M.Carrier // M.mem x carrier} ≃ A)
    (hProduct : IsInternalCartesianProduct M carrier carrier square)
    (hZero : M.mem zero carrier) (hOne : M.mem one carrier)
    (hAdd : IsInternalFunctionGraphInto M square carrier add)
    (hNeg : IsInternalFunctionGraphInto M carrier carrier neg)
    (hMul : IsInternalFunctionGraphInto M square carrier mul)
    (hStar : IsInternalFunctionGraphInto M carrier carrier starGraph)
    (hZeroCode : decode ⟨zero, hZero⟩ = 0) (hOneCode : decode ⟨one, hOne⟩ = 1)
    (hNegValue : ∀ (a : {x : M.Carrier // M.mem x carrier}) (z : M.Carrier),
      InternalFunctionValue M neg a.val z ↔
        ∃ hz : M.mem z carrier, decode ⟨z, hz⟩ = -decode a)
    (hStarValue : ∀ (a : {x : M.Carrier // M.mem x carrier}) (z : M.Carrier),
      InternalFunctionValue M starGraph a.val z ↔
        ∃ hz : M.mem z carrier, decode ⟨z, hz⟩ = star (decode a))
    (hAddValue : ∀ (a b : {x : M.Carrier // M.mem x carrier}) (z : M.Carrier),
      InternalBinaryOperationValue M add a.val b.val z ↔
        ∃ hz : M.mem z carrier, decode ⟨z, hz⟩ = decode a + decode b)
    (hMulValue : ∀ (a b : {x : M.Carrier // M.mem x carrier}) (z : M.Carrier),
      InternalBinaryOperationValue M mul a.val b.val z ↔
        ∃ hz : M.mem z carrier, decode ⟨z, hz⟩ = decode a * decode b) :
    IsInternalUnitalStarRingCode M carrier square zero one add neg mul starGraph := by
  let Code := {x : M.Carrier // M.mem x carrier}
  let constants : InternalStarRingConstant → Code :=
    starRingConstantMap ⟨zero, hZero⟩ ⟨one, hOne⟩
  let unaries := starRingUnaryMap neg starGraph
  let binaries := starRingBinaryMap add mul
  let unaryOp := starRingUnaryMap (fun x : A => -x) (star : A → A)
  let binaryOp := starRingBinaryMap (fun x y : A => x + y) (fun x y : A => x * y)
  have hConstants : Subtype.val ∘ constants = starRingConstantMap zero one := by
    funext i
    cases i <;> rfl
  have hDecodedConstants : decode ∘ constants = starRingConstantMap (0 : A) 1 := by
    funext i
    cases i
    · exact hZeroCode
    · exact hOneCode
  have hUnary (u : InternalStarRingUnary) (x : Code) (val : M.Carrier) :
      InternalFunctionValue M (unaries u) x.val val ↔
        ∃ h : M.mem val carrier, decode ⟨val, h⟩ = unaryOp u (decode x) := by
    cases u
    · exact hNegValue x val
    · exact hStarValue x val
  have hBinary (b : InternalStarRingBinary) (x y : Code) (val : M.Carrier) :
      InternalBinaryOperationValue M (binaries b) x.val y.val val ↔
        ∃ h : M.mem val carrier, decode ⟨val, h⟩ = binaryOp b (decode x) (decode y) := by
    cases b
    · exact hAddValue x y val
    · exact hMulValue x y val
  refine ⟨hProduct, hZero, hOne, hAdd, hNeg, hMul, hStar, fun law => ?_⟩
  rw [← hConstants]
  apply (InternalGraphTerm.forall_sameValue_iff_forall_ambientEval_eq
    M decode constants unaries binaries unaryOp binaryOp hUnary hBinary
    (starRingLawTerms law).1 (starRingLawTerms law).2).mpr
  intro values
  rw [hDecodedConstants]
  fin_cases law <;>
    simp [starRingLawTerms, InternalGraphTerm.ambientEval, starRingConstantMap, unaryOp, binaryOp,
      starRingUnaryMap, starRingBinaryMap, add_assoc, add_comm, mul_assoc, mul_add, add_mul]

end Papers.DixmierSpectra260926319v2.Certificate
