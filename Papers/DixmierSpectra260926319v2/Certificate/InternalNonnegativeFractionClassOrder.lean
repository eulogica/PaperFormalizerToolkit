module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNonnegativeFractionOrder
public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientClassCorrespondence

/-!
# Represented strict comparison on nonnegative fraction classes

The class comparison holds when some representatives have strictly ordered
cross products. Cross-product congruence gives the same test for every
choice of representatives. Separation constructs its graph on the class square.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)
open InternalNatural (mul mul_spec mul_eq_of_rep fraction_cross_mem_congr)

def IsInternalNonnegativeFractionCrossLess (M : MembershipModel)
    (omega zero p q : M.Carrier) : Prop :=
  ∃ a b c d : M.Carrier,
    M.IsKuratowskiPair a b p ∧ M.IsKuratowskiPair c d q ∧ b ≠ zero ∧ d ≠ zero ∧
      ∃ left right, IsInternalNaturalMultiplication M omega zero a d left ∧
        IsInternalNaturalMultiplication M omega zero c b right ∧ M.mem left right

private noncomputable def fractionLessProductsAt {α : Type*}
    (omega zero a b c d : α) : MembershipLanguage.Formula α :=
  exOne fun i left => exOne fun j right =>
    let old := j ∘ i
    internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (old d) (j left) ⊓
      (internalNaturalMultiplicationFormula (old omega) (old zero) (old c) (old b) right ⊓
        memAt (j left) right)

private theorem realize_fractionLessProductsAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero a b c d : α) :
    (fractionLessProductsAt omega zero a b c d).Realize valuation ↔
      ∃ left right, IsInternalNaturalMultiplication M (valuation omega) (valuation zero)
        (valuation a) (valuation d) left ∧
        IsInternalNaturalMultiplication M (valuation omega) (valuation zero)
          (valuation c) (valuation b) right ∧ M.mem left right := by
  simp only [fractionLessProductsAt, realize_exOne M, Formula.realize_inf,
    internalNaturalMultiplicationFormula_realizes M, realize_memAt M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalNonnegativeFractionCrossLessFormula {α : Type*}
    (omega zero p q : α) : MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b => exOne fun k c => exOne fun l d =>
    let old := l ∘ k ∘ j ∘ i
    let aa := l (k (j a))
    let bb := l (k b)
    let cc := l c
    pairAt aa bb (old p) ⊓ (pairAt cc d (old q) ⊓
      (((Term.var bb).equal (Term.var (old zero))).not ⊓
        (((Term.var d).equal (Term.var (old zero))).not ⊓
          fractionLessProductsAt (old omega) (old zero) aa bb cc d)))

theorem internalNonnegativeFractionCrossLessFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero p q : α) :
    (internalNonnegativeFractionCrossLessFormula omega zero p q).Realize valuation ↔
      IsInternalNonnegativeFractionCrossLess M (valuation omega) (valuation zero)
        (valuation p) (valuation q) := by
  simp only [internalNonnegativeFractionCrossLessFormula, IsInternalNonnegativeFractionCrossLess,
    realize_exOne M, Formula.realize_inf, realize_pairAt M, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, realize_fractionLessProductsAt M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private theorem fractionCrossLess_iff_mem (Z : ZFCModel)
    {omega zero p q : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (a b c d : InternalNatural Z.1 omega)
    (hp : Z.1.IsKuratowskiPair a.val b.val p) (hq : Z.1.IsKuratowskiPair c.val d.val q)
    (hb : b.val ≠ zero) (hd : d.val ≠ zero) :
    IsInternalNonnegativeFractionCrossLess Z.1 omega zero p q ↔
      Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero c b).val := by
  constructor
  · rintro ⟨a', b', c', d', hp', hq', _, _, left, right, hLeft, hRight, hMem⟩
    obtain ⟨ha, hb'⟩ := zfcModel_kuratowskiPair_injective Z hp' hp
    obtain ⟨hc, hd'⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
    subst a'
    subst b'
    subst c'
    subst d'
    have hL : (mul Z hOmega hZero a d).val = left := congrArg Subtype.val
      (mul_eq_of_rep Z hOmega hZero (a := a) (b := d) (s := ⟨left, hLeft.2.2.1⟩) hLeft)
    have hR : (mul Z hOmega hZero c b).val = right := congrArg Subtype.val
      (mul_eq_of_rep Z hOmega hZero (a := c) (b := b) (s := ⟨right, hRight.2.2.1⟩) hRight)
    simpa only [hL, hR] using hMem
  · intro hMem
    exact ⟨a.val, b.val, c.val, d.val, hp, hq, hb, hd, _, _,
      mul_spec Z hOmega hZero a d, mul_spec Z hOmega hZero c b, hMem⟩

theorem internalNonnegativeFractionCrossLess_congr (Z : ZFCModel)
    {omega zero p p' q q' : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hp : IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p p')
    (hq : IsInternalNonnegativeFractionCrossEquality Z.1 omega zero q q') :
    IsInternalNonnegativeFractionCrossLess Z.1 omega zero p q ↔
      IsInternalNonnegativeFractionCrossLess Z.1 omega zero p' q' := by
  obtain ⟨a, b, a', b', hp, hp', hb, hb', x, hAB', hA'B⟩ := hp
  obtain ⟨c, d, c', d', hq, hq', hd, hd', y, hCD', hC'D⟩ := hq
  let A : InternalNatural Z.1 omega := ⟨a, hAB'.1⟩
  let B : InternalNatural Z.1 omega := ⟨b, hA'B.2.1⟩
  let A' : InternalNatural Z.1 omega := ⟨a', hA'B.1⟩
  let B' : InternalNatural Z.1 omega := ⟨b', hAB'.2.1⟩
  let C : InternalNatural Z.1 omega := ⟨c, hCD'.1⟩
  let D : InternalNatural Z.1 omega := ⟨d, hC'D.2.1⟩
  let C' : InternalNatural Z.1 omega := ⟨c', hC'D.1⟩
  let D' : InternalNatural Z.1 omega := ⟨d', hCD'.2.1⟩
  have hLeft : mul Z hOmega hZero A B' = mul Z hOmega hZero A' B :=
    (mul_eq_of_rep Z hOmega hZero (a := A) (b := B') (s := ⟨x, hAB'.2.2.1⟩) hAB').trans
      (mul_eq_of_rep Z hOmega hZero (a := A') (b := B) (s := ⟨x, hAB'.2.2.1⟩) hA'B).symm
  have hRight : mul Z hOmega hZero C D' = mul Z hOmega hZero C' D :=
    (mul_eq_of_rep Z hOmega hZero (a := C) (b := D') (s := ⟨y, hCD'.2.2.1⟩) hCD').trans
      (mul_eq_of_rep Z hOmega hZero (a := C') (b := D) (s := ⟨y, hCD'.2.2.1⟩) hC'D).symm
  exact (fractionCrossLess_iff_mem Z hOmega hZero A B C D hp hq hb hd).trans
    ((fraction_cross_mem_congr Z hOmega hZero A B A' B' C D C' D'
      hb hb' hd hd' hLeft hRight).trans
      (fractionCrossLess_iff_mem Z hOmega hZero A' B' C' D' hp' hq' hb' hd').symm)

/-- Strict comparison on represented classes via representatives assigned by the projection. -/
def IsInternalNonnegativeFractionClassLess (M : MembershipModel)
    (omega zero projection x y : M.Carrier) : Prop :=
  ∃ p q, InternalFunctionValue M projection p x ∧ InternalFunctionValue M projection q y ∧
    IsInternalNonnegativeFractionCrossLess M omega zero p q

@[no_expose] noncomputable def internalNonnegativeFractionClassLessFormula {α : Type*}
    (omega zero projection x y : α) : MembershipLanguage.Formula α :=
  exOne fun i p => exOne fun j q =>
    let old := j ∘ i
    valueAt (old projection) (j p) (old x) ⊓
      (valueAt (old projection) q (old y) ⊓
        internalNonnegativeFractionCrossLessFormula (old omega) (old zero) (j p) q)

theorem internalNonnegativeFractionClassLessFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection x y : α) :
    (internalNonnegativeFractionClassLessFormula omega zero projection x y).Realize valuation ↔
      IsInternalNonnegativeFractionClassLess M (valuation omega) (valuation zero)
        (valuation projection) (valuation x) (valuation y) := by
  simp only [internalNonnegativeFractionClassLessFormula, IsInternalNonnegativeFractionClassLess,
    realize_exOne M, Formula.realize_inf, realize_valueAt M,
    internalNonnegativeFractionCrossLessFormula_realizes M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- Class comparison is equivalent to comparison of any given projected representatives. -/
theorem internalNonnegativeFractionClassLess_iff_crossLess (Z : ZFCModel)
    {omega zero fractions equality projection p q x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} =>
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hx : InternalFunctionValue Z.1 projection p x)
    (hy : InternalFunctionValue Z.1 projection q y) :
    IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y ↔
      IsInternalNonnegativeFractionCrossLess Z.1 omega zero p q := by
  constructor
  · rintro ⟨p', q', hx', hy', hLess⟩
    have hp := (hProjection.2 p x).mp hx
    have hq := (hProjection.2 q y).mp hy
    have hp' := (hProjection.2 p' x).mp hx'
    have hq' := (hProjection.2 q' y).mp hy'
    have hLeft := (hEquality p' p).mp
      ((internalQuotientProjection_value_eq_iff Z fractions equality projection
        hProjection hEquiv ⟨p', hp'.1⟩ ⟨p, hp.1⟩ hx' hx).mp rfl)
    have hRight := (hEquality q' q).mp
      ((internalQuotientProjection_value_eq_iff Z fractions equality projection
        hProjection hEquiv ⟨q', hq'.1⟩ ⟨q, hq.1⟩ hy' hy).mp rfl)
    exact (internalNonnegativeFractionCrossLess_congr Z hOmega hZero hLeft hRight).mp hLess
  · intro hLess
    exact ⟨p, q, hx, hy, hLess⟩

private noncomputable def fractionClassLessEntryAt {α : Type*}
    (omega zero projection entry : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y =>
    pairAt (j x) y (j (i entry)) ⊓
      internalNonnegativeFractionClassLessFormula (j (i omega)) (j (i zero)) (j (i projection)) (j x) y

private theorem realize_fractionClassLessEntryAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega zero projection entry : α) :
    (fractionClassLessEntryAt omega zero projection entry).Realize valuation ↔
      ∃ x y, M.IsKuratowskiPair x y (valuation entry) ∧
        IsInternalNonnegativeFractionClassLess M (valuation omega) (valuation zero)
          (valuation projection) x y := by
  simp only [fractionClassLessEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    internalNonnegativeFractionClassLessFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- Separation represents strict nonnegative fraction comparison as a set of ordered pairs. -/
theorem zfcModel_internalNonnegativeFractionClassLessGraph (Z : ZFCModel)
    {omega zero fractions equality quotient projection : Z.1.Carrier}
    (hCarrier : IsInternalQuotientCarrier Z.1 fractions equality quotient)
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection) :
    ∃ graph : Z.1.Carrier,
      ∀ x y, InternalRelation Z.1 graph x y ↔
        IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z quotient
  let formula : MembershipLanguage.Formula (Fin 4) := fractionClassLessEntryAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, projection]
  obtain ⟨graph, hGraph⟩ := zfcModel_separateMembershipFormula Z formula params square
  have hAt (entry : Z.1.Carrier) : formula.Realize (Fin.snoc params entry) ↔
      ∃ x y, Z.1.IsKuratowskiPair x y entry ∧
        IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y :=
    realize_fractionClassLessEntryAt Z.1 (Fin.snoc params entry) 0 1 2 3
  refine ⟨graph, fun x y => ?_⟩
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    obtain ⟨x', y', hPair', hLess⟩ := (hAt entry).mp ((hGraph entry).mp hEntry).2
    obtain ⟨hx, hy⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
    subst x'
    subst y'
    exact hLess
  · intro hLess
    obtain ⟨p, q, hp, hq, hCross⟩ := hLess
    have hx := (hCarrier x).mpr ⟨p, (hProjection.2 p x).mp hp⟩
    have hy := (hCarrier y).mpr ⟨q, (hProjection.2 q y).mp hq⟩
    obtain ⟨entry, hPair⟩ := zfcModel_kuratowskiPair_exists Z x y
    exact ⟨entry, (hGraph entry).mpr ⟨(hSquare entry).mpr ⟨x, y, hx, hy, hPair⟩,
      (hAt entry).mpr ⟨x, y, hPair, p, q, hp, hq, hCross⟩⟩, hPair⟩

end Papers.DixmierSpectra260926319v2.Certificate
