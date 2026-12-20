module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerDifferenceGraph
public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerPairOperations
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# Represented addition on the integer quotient

The represented addition graph on integer classes is collected by
Replacement from the componentwise addition of representative pairs.
The cross-sum relation makes the projected result independent of both
representatives.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- The pair with the specified coordinates projects to the given integer class. -/
def IsInternalIntegerPairProjection (M : MembershipModel)
    (projection a b x : M.Carrier) : Prop :=
  ∃ p, M.IsKuratowskiPair a b p ∧ InternalFunctionValue M projection p x

/-- Project the componentwise sum of representative pairs to an integer class. -/
def IsInternalIntegerClassSum (M : MembershipModel)
    (omega zero projection x y z : M.Carrier) : Prop :=
  ∃ a b, IsInternalIntegerPairProjection M projection a b x ∧
    ∃ c d, IsInternalIntegerPairProjection M projection c d y ∧
      ∃ u v, IsInternalIntegerPairProjection M projection u v z ∧
        IsInternalIntegerPairSum M omega zero a b c d u v

@[no_expose] noncomputable def internalIntegerPairProjectionFormula {α : Type*}
    (projection a b x : α) : MembershipLanguage.Formula α :=
  exOne fun i p => pairAt (i a) (i b) p ⊓ valueAt (i projection) p (i x)

theorem internalIntegerPairProjectionFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (projection a b x : α) :
    (internalIntegerPairProjectionFormula projection a b x).Realize valuation ↔
      IsInternalIntegerPairProjection M (valuation projection) (valuation a)
        (valuation b) (valuation x) := by
  simp only [internalIntegerPairProjectionFormula, IsInternalIntegerPairProjection,
    realize_exOne M, Formula.realize_inf, realize_pairAt M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr]

private noncomputable def integerClassSumOutputFormula {α : Type*}
    (omega zero projection a b c d z : α) : MembershipLanguage.Formula α :=
  exOne fun i u => exOne fun j v =>
    let lift := j ∘ i
    internalIntegerPairProjectionFormula (lift projection) (j u) v (lift z) ⊓
      (internalNaturalAdditionFormula (lift omega) (lift zero) (lift a) (lift c) (j u) ⊓
        internalNaturalAdditionFormula (lift omega) (lift zero) (lift b) (lift d) v)

private theorem integerClassSumOutputFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection a b c d z : α) :
    (integerClassSumOutputFormula omega zero projection a b c d z).Realize valuation ↔
      ∃ u v, IsInternalIntegerPairProjection M (valuation projection) u v (valuation z) ∧
        IsInternalIntegerPairSum M (valuation omega) (valuation zero)
          (valuation a) (valuation b) (valuation c) (valuation d) u v := by
  simp only [integerClassSumOutputFormula, IsInternalIntegerPairSum, realize_exOne M,
    Formula.realize_inf, internalIntegerPairProjectionFormula_realizes M,
    internalNaturalAdditionFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalIntegerClassSumFormula {α : Type*}
    (omega zero projection x y z : α) : MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b =>
    internalIntegerPairProjectionFormula (j (i projection)) (j a) b (j (i x)) ⊓
      (exOne fun k c => exOne fun l d =>
        let lift := l ∘ k
        let old := lift ∘ j ∘ i
        internalIntegerPairProjectionFormula (old projection) (l c) d (old y) ⊓
          integerClassSumOutputFormula (old omega) (old zero) (old projection)
            (lift (j a)) (lift b) (l c) d (old z))

theorem internalIntegerClassSumFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection x y z : α) :
    (internalIntegerClassSumFormula omega zero projection x y z).Realize valuation ↔
      IsInternalIntegerClassSum M (valuation omega) (valuation zero) (valuation projection)
        (valuation x) (valuation y) (valuation z) := by
  simp only [internalIntegerClassSumFormula, IsInternalIntegerClassSum, realize_exOne M,
    Formula.realize_inf, internalIntegerPairProjectionFormula_realizes M,
    integerClassSumOutputFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- Each represented projection value belongs to the integer carrier. -/
theorem internalIntegerPairProjection_mem_carrier (M : MembershipModel)
    {product relation integers projection a b x : M.Carrier}
    (hCarrier : IsInternalQuotientCarrier M product relation integers)
    (hProjection : IsInternalQuotientProjection M product relation projection)
    (hx : IsInternalIntegerPairProjection M projection a b x) : M.mem x integers := by
  obtain ⟨p, _, hp⟩ := hx
  exact (hCarrier x).mpr ⟨p, (hProjection.2 p x).mp hp⟩

/-- Projected pairs have the same class precisely when their formal differences agree. -/
theorem internalIntegerPairProjection_value_eq_iff (Z : ZFCModel)
    {omega zero product relation projection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} =>
      InternalRelation Z.1 relation p.val q.val))
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    {left right : InternalNatural Z.1 omega × InternalNatural Z.1 omega} {x y : Z.1.Carrier}
    (hx : IsInternalIntegerPairProjection Z.1 projection left.1.val left.2.val x)
    (hy : IsInternalIntegerPairProjection Z.1 projection right.1.val right.2.val y) :
    x = y ↔ InternalIntegerDifference.Related Z hOmega hZero left right := by
  obtain ⟨p, hp, hxValue⟩ := hx
  obtain ⟨q, hq, hyValue⟩ := hy
  have hpMem := (hProduct p).mpr ⟨_, _, left.1.property, left.2.property, hp⟩
  have hqMem := (hProduct q).mpr ⟨_, _, right.1.property, right.2.property, hq⟩
  refine (internalQuotientProjection_value_eq_iff Z product relation projection
    hProjection hEquiv ⟨p, hpMem⟩ ⟨q, hqMem⟩ hxValue hyValue).trans ((hRelation p q).trans ?_)
  rw [InternalIntegerDifference.related_iff_witnessed Z hOmega hZero]
  constructor
  · rintro ⟨a, b, c, d, hp', hq', h⟩
    obtain ⟨ha, hb⟩ := zfcModel_kuratowskiPair_injective Z hp' hp
    obtain ⟨hc, hd⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
    subst a
    subst b
    subst c
    subst d
    exact h
  · intro h
    exact ⟨_, _, _, _, hp, hq, h⟩

private theorem integerClass_hasPair (Z : ZFCModel)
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

private theorem integerPair_hasProjection (Z : ZFCModel)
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

private theorem internalIntegerClassSum_iff_typed (Z : ZFCModel)
    {omega zero projection x y z : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) :
    IsInternalIntegerClassSum Z.1 omega zero projection x y z ↔
      ∃ left right : InternalNatural Z.1 omega × InternalNatural Z.1 omega,
        IsInternalIntegerPairProjection Z.1 projection left.1.val left.2.val x ∧
        IsInternalIntegerPairProjection Z.1 projection right.1.val right.2.val y ∧
        IsInternalIntegerPairProjection Z.1 projection
          (InternalIntegerDifference.pairAdd Z hOmega hZero left right).1.val
          (InternalIntegerDifference.pairAdd Z hOmega hZero left right).2.val z := by
  constructor
  · rintro ⟨a, b, hx, c, d, hy, u, v, hz, hSum⟩
    let left : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨a, hSum.1.1⟩, ⟨b, hSum.2.1⟩)
    let right : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨c, hSum.1.2.1⟩, ⟨d, hSum.2.2.1⟩)
    let output : InternalNatural Z.1 omega × InternalNatural Z.1 omega :=
      (⟨u, hSum.1.2.2.1⟩, ⟨v, hSum.2.2.2.1⟩)
    have hAdd : InternalIntegerDifference.pairAdd Z hOmega hZero left right = output :=
      (InternalIntegerDifference.pairAdd_eq_iff_witnessed Z hOmega hZero left right output).mpr hSum
    refine ⟨left, right, hx, hy, ?_⟩
    rw [hAdd]
    exact hz
  · rintro ⟨left, right, hx, hy, hz⟩
    let output := InternalIntegerDifference.pairAdd Z hOmega hZero left right
    exact ⟨left.1.val, left.2.val, hx, right.1.val, right.2.val, hy, output.1.val, output.2.val,
      hz, (InternalIntegerDifference.pairAdd_eq_iff_witnessed Z hOmega hZero left right output).mp rfl⟩

private theorem internalIntegerClassSum_mem_carriers (M : MembershipModel)
    {omega zero product relation integers projection x y z : M.Carrier}
    (hCarrier : IsInternalQuotientCarrier M product relation integers)
    (hProjection : IsInternalQuotientProjection M product relation projection)
    (h : IsInternalIntegerClassSum M omega zero projection x y z) :
    M.mem x integers ∧ M.mem y integers ∧ M.mem z integers := by
  obtain ⟨_, _, hx, _, _, hy, _, _, hz, _⟩ := h
  exact ⟨internalIntegerPairProjection_mem_carrier M hCarrier hProjection hx,
    internalIntegerPairProjection_mem_carrier M hCarrier hProjection hy,
    internalIntegerPairProjection_mem_carrier M hCarrier hProjection hz⟩

/-- Each pair of integer classes has one represented sum class. -/
theorem zfcModel_internalIntegerClassSum_existsUnique (Z : ZFCModel)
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
    ∃! z, IsInternalIntegerClassSum Z.1 omega zero projection x y z := by
  obtain ⟨left, hLeft⟩ := integerClass_hasPair Z hProduct hCarrier hProjection hx
  obtain ⟨right, hRight⟩ := integerClass_hasPair Z hProduct hCarrier hProjection hy
  obtain ⟨z, hz⟩ := integerPair_hasProjection Z hProduct hProjection
    (InternalIntegerDifference.pairAdd Z hOmega hZero left right)
  refine ⟨z, (internalIntegerClassSum_iff_typed Z hOmega hZero).mpr
    ⟨left, right, hLeft, hRight, hz⟩, ?_⟩
  intro w hw
  obtain ⟨left', right', hLeft', hRight', hwValue⟩ :=
    (internalIntegerClassSum_iff_typed Z hOmega hZero).mp hw
  have hLeftEq := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := left') (right := left) hLeft' hLeft).mp rfl
  have hRightEq := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := right') (right := right) hRight' hRight).mp rfl
  exact (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection
    (left := InternalIntegerDifference.pairAdd Z hOmega hZero left' right')
    (right := InternalIntegerDifference.pairAdd Z hOmega hZero left right) hwValue hz).mpr
      (InternalIntegerDifference.pairAdd_congr Z hOmega hZero hLeftEq hRightEq)

private noncomputable def integerClassSumOnPairFormula {α : Type*}
    (omega zero projection input output : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y =>
    pairAt (j x) y (j (i input)) ⊓ internalIntegerClassSumFormula
      (j (i omega)) (j (i zero)) (j (i projection)) (j x) y (j (i output))

private theorem integerClassSumOnPairFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection input output : α) :
    (integerClassSumOnPairFormula omega zero projection input output).Realize valuation ↔
      ∃ x y, M.IsKuratowskiPair x y (valuation input) ∧ IsInternalIntegerClassSum M
        (valuation omega) (valuation zero) (valuation projection) x y (valuation output) := by
  simp only [integerClassSumOnPairFormula, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, internalIntegerClassSumFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The model represents addition on its integer quotient as a binary operation graph. -/
theorem zfcModel_internalIntegerQuotientAddition (Z : ZFCModel)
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
    ∃ square addGraph : Z.1.Carrier,
      (∀ p : Z.1.Carrier, Z.1.mem p square ↔
        ∃ x y : Z.1.Carrier, Z.1.mem x integers ∧ Z.1.mem y integers ∧ Z.1.IsKuratowskiPair x y p) ∧
      IsInternalFunctionGraphInto Z.1 square integers addGraph ∧
      ∀ x y z : Z.1.Carrier, InternalBinaryOperationValue Z.1 addGraph x y z ↔
        IsInternalIntegerClassSum Z.1 omega zero projection x y z := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z integers
  let formula : MembershipLanguage.Formula (Fin 5) := integerClassSumOnPairFormula 0 1 2 3 4
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, projection]
  let R (p z : Z.1.Carrier) := ∃ x y, Z.1.IsKuratowskiPair x y p ∧
    IsInternalIntegerClassSum Z.1 omega zero projection x y z
  have hAt (p z : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params p) z) ↔ R p z :=
    integerClassSumOnPairFormula_realizes Z.1 (Fin.snoc (Fin.snoc params p) z) 0 1 2 3 4
  have hTotalUnique (p : Z.1.Carrier) (hp : Z.1.mem p square) : ∃! z, R p z := by
    obtain ⟨x, y, hx, hy, hPair⟩ := (hSquare p).mp hp
    obtain ⟨z, hz, hUnique⟩ := zfcModel_internalIntegerClassSum_existsUnique Z hOmega hZero
      hProduct hRelation hEquiv hCarrier hProjection hx hy
    refine ⟨z, ⟨x, y, hPair, hz⟩, ?_⟩
    rintro w ⟨x', y', hPair', hSum⟩
    obtain ⟨hx', hy'⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
    subst x'
    subst y'
    exact hUnique w hSum
  obtain ⟨addGraph, hGraph, hLookup⟩ :=
    zfcModel_graphOfRealizedFunction Z square formula params R hAt hTotalUnique
  refine ⟨square, addGraph, hSquare, ⟨hGraph, ?_⟩, ?_⟩
  · intro p z hp
    obtain ⟨_, x, y, _, hSum⟩ := (hLookup p z).mp hp
    exact (internalIntegerClassSum_mem_carriers Z.1 hCarrier hProjection hSum).2.2
  · intro x y z
    constructor
    · rintro ⟨p, hPair, hp⟩
      obtain ⟨_, x', y', hPair', hSum⟩ := (hLookup p z).mp hp
      obtain ⟨hx', hy'⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
      subst x'
      subst y'
      exact hSum
    · intro hSum
      obtain ⟨hx, hy, _⟩ := internalIntegerClassSum_mem_carriers Z.1 hCarrier hProjection hSum
      obtain ⟨p, hPair⟩ := zfcModel_kuratowskiPair_exists Z x y
      have hp := (hSquare p).mpr ⟨x, y, hx, hy, hPair⟩
      exact ⟨p, hPair, (hLookup p z).mpr ⟨hp, x, y, hPair, hSum⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
