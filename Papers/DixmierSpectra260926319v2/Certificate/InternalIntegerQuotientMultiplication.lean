module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerQuotientOperations
public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerPairMultiplication

/-!
# Represented multiplication on the integer quotient

The product relation is first-order in the membership language. Replacement
collects its graph on the represented square once cross-sum congruence
gives a unique output class.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- The representative pairs multiply to a representative of the output class. -/
def IsInternalIntegerClassMul (M : MembershipModel)
    (omega zero projection x y z : M.Carrier) : Prop :=
  ∃ a b, IsInternalIntegerPairProjection M projection a b x ∧
    ∃ c d, IsInternalIntegerPairProjection M projection c d y ∧
      ∃ u v, IsInternalIntegerPairProjection M projection u v z ∧
        IsInternalIntegerPairMul M omega zero a b c d u v

private noncomputable def integerSumOfProductsAt {α : Type*}
    (omega zero a b c d result : α) : MembershipLanguage.Formula α :=
  exOne fun i p => exOne fun j q =>
    let old := j ∘ i
    internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (old b) (j p) ⊓
      (internalNaturalMultiplicationFormula (old omega) (old zero) (old c) (old d) q ⊓
        internalNaturalAdditionFormula (old omega) (old zero) (j p) q (old result))

private theorem realize_integerSumOfProductsAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero a b c d result : α) :
    (integerSumOfProductsAt omega zero a b c d result).Realize valuation ↔
      ∃ p q,
        IsInternalNaturalMultiplication M (valuation omega) (valuation zero)
          (valuation a) (valuation b) p ∧
        IsInternalNaturalMultiplication M (valuation omega) (valuation zero)
          (valuation c) (valuation d) q ∧
        IsInternalNaturalAddition M (valuation omega) (valuation zero)
          p q (valuation result) := by
  simp only [integerSumOfProductsAt, realize_exOne M, Formula.realize_inf,
    internalNaturalAdditionFormula_realizes M, internalNaturalMultiplicationFormula_realizes M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- The membership-language formula for multiplication of formal differences. -/
@[no_expose] noncomputable def internalIntegerPairMulFormula {α : Type*}
    (omega zero a b c d u v : α) : MembershipLanguage.Formula α :=
  integerSumOfProductsAt omega zero a c b d u ⊓
    integerSumOfProductsAt omega zero a d b c v

theorem internalIntegerPairMulFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero a b c d u v : α) :
    (internalIntegerPairMulFormula omega zero a b c d u v).Realize valuation ↔
      IsInternalIntegerPairMul M (valuation omega) (valuation zero)
        (valuation a) (valuation b) (valuation c) (valuation d) (valuation u) (valuation v) := by
  simp only [internalIntegerPairMulFormula, Formula.realize_inf, realize_integerSumOfProductsAt M,
    IsInternalIntegerPairMul]
  constructor
  · rintro ⟨⟨ac, bd, hAC, hBD, hU⟩, ⟨ad, bc, hAD, hBC, hV⟩⟩
    exact ⟨ac, bd, ad, bc, hAC, hBD, hAD, hBC, hU, hV⟩
  · rintro ⟨ac, bd, ad, bc, hAC, hBD, hAD, hBC, hU, hV⟩
    exact ⟨⟨ac, bd, hAC, hBD, hU⟩, ⟨ad, bc, hAD, hBC, hV⟩⟩

private noncomputable def integerClassMulOutputFormula {α : Type*}
    (omega zero projection a b c d z : α) : MembershipLanguage.Formula α :=
  exOne fun i u => exOne fun j v =>
    let old := j ∘ i
    internalIntegerPairProjectionFormula (old projection) (j u) v (old z) ⊓
      internalIntegerPairMulFormula (old omega) (old zero)
        (old a) (old b) (old c) (old d) (j u) v

private theorem integerClassMulOutputFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection a b c d z : α) :
    (integerClassMulOutputFormula omega zero projection a b c d z).Realize valuation ↔
      ∃ u v, IsInternalIntegerPairProjection M (valuation projection) u v (valuation z) ∧
        IsInternalIntegerPairMul M (valuation omega) (valuation zero)
          (valuation a) (valuation b) (valuation c) (valuation d) u v := by
  simp only [integerClassMulOutputFormula, realize_exOne M, Formula.realize_inf,
    internalIntegerPairProjectionFormula_realizes M, internalIntegerPairMulFormula_realizes M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalIntegerClassMulFormula {α : Type*}
    (omega zero projection x y z : α) : MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b =>
    internalIntegerPairProjectionFormula (j (i projection)) (j a) b (j (i x)) ⊓
      (exOne fun k c => exOne fun l d =>
        let lift := l ∘ k
        let old := lift ∘ j ∘ i
        internalIntegerPairProjectionFormula (old projection) (l c) d (old y) ⊓
          integerClassMulOutputFormula (old omega) (old zero) (old projection)
            (lift (j a)) (lift b) (l c) d (old z))

theorem internalIntegerClassMulFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection x y z : α) :
    (internalIntegerClassMulFormula omega zero projection x y z).Realize valuation ↔
      IsInternalIntegerClassMul M (valuation omega) (valuation zero) (valuation projection)
        (valuation x) (valuation y) (valuation z) := by
  simp only [internalIntegerClassMulFormula, IsInternalIntegerClassMul, realize_exOne M,
    Formula.realize_inf, internalIntegerPairProjectionFormula_realizes M,
    integerClassMulOutputFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private theorem integerMulClass_hasPair (Z : ZFCModel)
    {omega product relation integers projection x : Z.1.Carrier}
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hCarrier : IsInternalQuotientCarrier Z.1 product relation integers)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (hx : Z.1.mem x integers) :
    ∃ left : InternalNatural Z.1 omega × InternalNatural Z.1 omega,
      IsInternalIntegerPairProjection Z.1 projection left.1.val left.2.val x := by
  obtain ⟨p, hp, hfiber⟩ := (hCarrier x).mp hx
  obtain ⟨a, b, ha, hb, hPair⟩ := (hProduct p).mp hp
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), p, hPair, (hProjection.2 p x).mpr ⟨hp, hfiber⟩⟩

private theorem integerMulPair_hasProjection (Z : ZFCModel)
    {omega product relation projection : Z.1.Carrier}
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (left : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    ∃ x, IsInternalIntegerPairProjection Z.1 projection left.1.val left.2.val x := by
  obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z left.1.val left.2.val
  have hpMem := (hProduct p).mpr ⟨_, _, left.1.property, left.2.property, hp⟩
  obtain ⟨x, hValue⟩ : ∃ x, InternalFunctionValue Z.1 projection p x :=
    hProjection.1.2.1 p hpMem
  exact ⟨x, p, hp, hValue⟩

private theorem internalIntegerClassMul_iff_typed (Z : ZFCModel)
    {omega zero projection x y z : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) :
    IsInternalIntegerClassMul Z.1 omega zero projection x y z ↔
      ∃ left right : InternalNatural Z.1 omega × InternalNatural Z.1 omega,
        IsInternalIntegerPairProjection Z.1 projection left.1.val left.2.val x ∧
        IsInternalIntegerPairProjection Z.1 projection right.1.val right.2.val y ∧
        IsInternalIntegerPairProjection Z.1 projection
          (InternalIntegerDifference.pairMul Z hOmega hZero left right).1.val
          (InternalIntegerDifference.pairMul Z hOmega hZero left right).2.val z := by
  constructor
  · rintro ⟨a, b, hx, c, d, hy, u, v, hz, hMul⟩
    obtain ⟨ac, bd, ad, bc, hAC, hBD, hAD, hBC, hU, hV⟩ := hMul
    let left : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨a, hAC.1⟩, ⟨b, hBD.1⟩)
    let right : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨c, hAC.2.1⟩, ⟨d, hBD.2.1⟩)
    let output : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨u, hU.2.2.1⟩, ⟨v, hV.2.2.1⟩)
    have hWitness : IsInternalIntegerPairMul Z.1 omega zero a b c d u v :=
      ⟨ac, bd, ad, bc, hAC, hBD, hAD, hBC, hU, hV⟩
    have hProductPair : InternalIntegerDifference.pairMul Z hOmega hZero left right = output :=
      (InternalIntegerDifference.pairMul_eq_iff_witnessed Z hOmega hZero left right output).mpr hWitness
    refine ⟨left, right, hx, hy, ?_⟩
    rw [hProductPair]
    exact hz
  · rintro ⟨left, right, hx, hy, hz⟩
    let output := InternalIntegerDifference.pairMul Z hOmega hZero left right
    exact ⟨left.1.val, left.2.val, hx, right.1.val, right.2.val, hy, output.1.val, output.2.val,
      hz, (InternalIntegerDifference.pairMul_eq_iff_witnessed Z hOmega hZero left right output).mp rfl⟩

private theorem internalIntegerClassMul_mem_carriers (M : MembershipModel)
    {omega zero product relation integers projection x y z : M.Carrier}
    (hCarrier : IsInternalQuotientCarrier M product relation integers)
    (hProjection : IsInternalQuotientProjection M product relation projection)
    (h : IsInternalIntegerClassMul M omega zero projection x y z) :
    M.mem x integers ∧ M.mem y integers ∧ M.mem z integers := by
  obtain ⟨_, _, hx, _, _, hy, _, _, hz, _⟩ := h
  exact ⟨internalIntegerPairProjection_mem_carrier M hCarrier hProjection hx,
    internalIntegerPairProjection_mem_carrier M hCarrier hProjection hy,
    internalIntegerPairProjection_mem_carrier M hCarrier hProjection hz⟩

/-- Each pair of integer classes has one represented product class. -/
theorem zfcModel_internalIntegerClassMul_existsUnique (Z : ZFCModel)
    {omega zero product relation integers projection x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} =>
      InternalRelation Z.1 relation p.val q.val))
    (hCarrier : IsInternalQuotientCarrier Z.1 product relation integers)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (hx : Z.1.mem x integers) (hy : Z.1.mem y integers) :
    ∃! z, IsInternalIntegerClassMul Z.1 omega zero projection x y z := by
  obtain ⟨left, hLeft⟩ := integerMulClass_hasPair Z hProduct hCarrier hProjection hx
  obtain ⟨right, hRight⟩ := integerMulClass_hasPair Z hProduct hCarrier hProjection hy
  obtain ⟨z, hz⟩ := integerMulPair_hasProjection Z hProduct hProjection
    (InternalIntegerDifference.pairMul Z hOmega hZero left right)
  refine ⟨z, (internalIntegerClassMul_iff_typed Z hOmega hZero).mpr
    ⟨left, right, hLeft, hRight, hz⟩, ?_⟩
  intro w hw
  obtain ⟨left', right', hLeft', hRight', hwValue⟩ :=
    (internalIntegerClassMul_iff_typed Z hOmega hZero).mp hw
  have hLeftEq := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := left') (right := left) hLeft' hLeft).mp rfl
  have hRightEq := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := right') (right := right) hRight' hRight).mp rfl
  exact (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection
    (left := InternalIntegerDifference.pairMul Z hOmega hZero left' right')
    (right := InternalIntegerDifference.pairMul Z hOmega hZero left right) hwValue hz).mpr
      (InternalIntegerDifference.pairMul_congr Z hOmega hZero hLeftEq hRightEq)

private noncomputable def integerClassMulOnPairFormula {α : Type*}
    (omega zero projection input output : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y =>
    pairAt (j x) y (j (i input)) ⊓ internalIntegerClassMulFormula
      (j (i omega)) (j (i zero)) (j (i projection)) (j x) y (j (i output))

private theorem integerClassMulOnPairFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection input output : α) :
    (integerClassMulOnPairFormula omega zero projection input output).Realize valuation ↔
      ∃ x y, M.IsKuratowskiPair x y (valuation input) ∧ IsInternalIntegerClassMul M
        (valuation omega) (valuation zero) (valuation projection) x y (valuation output) := by
  simp only [integerClassMulOnPairFormula, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, internalIntegerClassMulFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The model represents multiplication on its integer quotient as a binary operation graph. -/
theorem zfcModel_internalIntegerQuotientMultiplication (Z : ZFCModel)
    {omega zero product relation integers projection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} =>
      InternalRelation Z.1 relation p.val q.val))
    (hCarrier : IsInternalQuotientCarrier Z.1 product relation integers)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection) :
    ∃ square mulGraph : Z.1.Carrier,
      (∀ p : Z.1.Carrier, Z.1.mem p square ↔
        ∃ x y : Z.1.Carrier, Z.1.mem x integers ∧ Z.1.mem y integers ∧ Z.1.IsKuratowskiPair x y p) ∧
      IsInternalFunctionGraphInto Z.1 square integers mulGraph ∧
      ∀ x y z : Z.1.Carrier, InternalBinaryOperationValue Z.1 mulGraph x y z ↔
        IsInternalIntegerClassMul Z.1 omega zero projection x y z := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z integers
  let formula : MembershipLanguage.Formula (Fin 5) := integerClassMulOnPairFormula 0 1 2 3 4
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, projection]
  let R (p z : Z.1.Carrier) := ∃ x y, Z.1.IsKuratowskiPair x y p ∧
    IsInternalIntegerClassMul Z.1 omega zero projection x y z
  have hAt (p z : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params p) z) ↔ R p z :=
    integerClassMulOnPairFormula_realizes Z.1 (Fin.snoc (Fin.snoc params p) z) 0 1 2 3 4
  have hTotalUnique (p : Z.1.Carrier) (hp : Z.1.mem p square) : ∃! z, R p z := by
    obtain ⟨x, y, hx, hy, hPair⟩ := (hSquare p).mp hp
    obtain ⟨z, hz, hUnique⟩ := zfcModel_internalIntegerClassMul_existsUnique Z hOmega hZero
      hProduct hRelation hEquiv hCarrier hProjection hx hy
    refine ⟨z, ⟨x, y, hPair, hz⟩, ?_⟩
    rintro w ⟨x', y', hPair', hMul⟩
    obtain ⟨hx', hy'⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
    subst x'
    subst y'
    exact hUnique w hMul
  obtain ⟨mulGraph, hGraph, hLookup⟩ :=
    zfcModel_graphOfRealizedFunction Z square formula params R hAt hTotalUnique
  refine ⟨square, mulGraph, hSquare, ⟨hGraph, ?_⟩, ?_⟩
  · intro p z hp
    obtain ⟨_, x, y, _, hMul⟩ := (hLookup p z).mp hp
    exact (internalIntegerClassMul_mem_carriers Z.1 hCarrier hProjection hMul).2.2
  · intro x y z
    constructor
    · rintro ⟨p, hPair, hp⟩
      obtain ⟨_, x', y', hPair', hMul⟩ := (hLookup p z).mp hp
      obtain ⟨hx', hy'⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
      subst x'
      subst y'
      exact hMul
    · intro hMul
      obtain ⟨hx, hy, _⟩ := internalIntegerClassMul_mem_carriers Z.1 hCarrier hProjection hMul
      obtain ⟨p, hPair⟩ := zfcModel_kuratowskiPair_exists Z x y
      have hp := (hSquare p).mpr ⟨x, y, hx, hy, hPair⟩
      exact ⟨p, hPair, (hLookup p z).mpr ⟨hp, x, y, hPair, hMul⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
