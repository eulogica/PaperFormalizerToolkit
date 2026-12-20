module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNonnegativeFractionClassOrder

/-!
# Strict order laws for represented nonnegative fraction classes

Comparison uses the internal ordinal order on the represented cross products.
For transitivity, scale both inequalities to the same middle cross product,
use ordinal transitivity, and reflect order through the middle denominator.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)
open InternalNatural (mul mul_spec mul_eq_of_rep mul_assoc mul_comm mul_right_strict_iff)

private theorem fractionOrderLaws_mul_val_eq (Z : ZFCModel)
    {omega zero result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (a b : InternalNatural Z.1 omega)
    (hMul : IsInternalNaturalMultiplication Z.1 omega zero a.val b.val result) :
    (mul Z hOmega hZero a b).val = result :=
  congrArg Subtype.val
    (mul_eq_of_rep Z hOmega hZero (a := a) (b := b) (s := ⟨result, hMul.2.2.1⟩) hMul)

private theorem fractionOrderLaws_mul_swap (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (a b c : InternalNatural Z.1 omega) :
    mul Z hOmega hZero (mul Z hOmega hZero a b) c =
      mul Z hOmega hZero (mul Z hOmega hZero a c) b := by
  rw [mul_assoc Z hOmega hZero a b c, mul_assoc Z hOmega hZero a c b,
    mul_comm Z hOmega hZero b c]

private theorem fractionOrderLaws_mul_mem_trans (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (a b c d e f : InternalNatural Z.1 omega)
    (hb : b.val ≠ zero) (hd : d.val ≠ zero) (hf : f.val ≠ zero)
    (hAB : Z.1.mem (mul Z hOmega hZero a d).val (mul Z hOmega hZero c b).val)
    (hBC : Z.1.mem (mul Z hOmega hZero c f).val (mul Z hOmega hZero e d).val) :
    Z.1.mem (mul Z hOmega hZero a f).val (mul Z hOmega hZero e b).val := by
  let product := mul Z hOmega hZero
  have hLeft := (mul_right_strict_iff Z hOmega hZero (product a d) (product c b) f hf).mpr hAB
  have hRight := (mul_right_strict_iff Z hOmega hZero (product c f) (product e d) b hb).mpr hBC
  change Z.1.mem (product (product a d) f).val (product (product c b) f).val at hLeft
  change Z.1.mem (product (product c f) b).val (product (product e d) b).val at hRight
  have hADF : product (product a d) f = product (product a f) d :=
    fractionOrderLaws_mul_swap Z hOmega hZero a d f
  have hCBF : product (product c b) f = product (product c f) b :=
    fractionOrderLaws_mul_swap Z hOmega hZero c b f
  have hEDB : product (product e d) b = product (product e b) d :=
    fractionOrderLaws_mul_swap Z hOmega hZero e d b
  rw [hADF, hCBF] at hLeft
  rw [hEDB] at hRight
  have hTrans := (zfcModel_internalOmega_member_ordinal_subset Z hOmega
    (product (product e b) d).property).1.1
  have hCombined : Z.1.mem (product (product a f) d).val (product (product e b) d).val :=
    hTrans _ hRight _ hLeft
  exact (mul_right_strict_iff Z hOmega hZero (product a f) (product e b) d hd).mp hCombined

private theorem fractionOrderLaws_cross_irrefl (Z : ZFCModel)
    {omega zero p : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    ¬ IsInternalNonnegativeFractionCrossLess Z.1 omega zero p p := by
  rintro ⟨a, b, c, d, hp, hp', _, _, left, right, hLeft, hRight, hMem⟩
  obtain ⟨hc, hd⟩ := zfcModel_kuratowskiPair_injective Z hp' hp
  subst c
  subst d
  obtain ⟨_, _, hUnique⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hLeft.1 hLeft.2.1
  have hEq : left = right := (hUnique left hLeft).trans (hUnique right hRight).symm
  exact zfcModel_internalMem_irrefl Z right (hEq ▸ hMem)

private theorem fractionOrderLaws_cross_trans (Z : ZFCModel)
    {omega zero p q r : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hPQ : IsInternalNonnegativeFractionCrossLess Z.1 omega zero p q)
    (hQR : IsInternalNonnegativeFractionCrossLess Z.1 omega zero q r) :
    IsInternalNonnegativeFractionCrossLess Z.1 omega zero p r := by
  obtain ⟨a, b, c, d, hp, hq, hb, hd, left, middle, hAD, hCB, hLM⟩ := hPQ
  obtain ⟨c', d', e, f, hq', hr, _, hf, middle', right, hCF, hED, hMR⟩ := hQR
  obtain ⟨hc, hden⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
  subst c'
  subst d'
  let A : InternalNatural Z.1 omega := ⟨a, hAD.1⟩
  let B : InternalNatural Z.1 omega := ⟨b, hCB.2.1⟩
  let C : InternalNatural Z.1 omega := ⟨c, hCB.1⟩
  let D : InternalNatural Z.1 omega := ⟨d, hAD.2.1⟩
  let E : InternalNatural Z.1 omega := ⟨e, hED.1⟩
  let F : InternalNatural Z.1 omega := ⟨f, hCF.2.1⟩
  have hFirst : Z.1.mem (mul Z hOmega hZero A D).val (mul Z hOmega hZero C B).val := by
    rw [fractionOrderLaws_mul_val_eq Z hOmega hZero A D hAD,
      fractionOrderLaws_mul_val_eq Z hOmega hZero C B hCB]
    exact hLM
  have hSecond : Z.1.mem (mul Z hOmega hZero C F).val (mul Z hOmega hZero E D).val := by
    rw [fractionOrderLaws_mul_val_eq Z hOmega hZero C F hCF,
      fractionOrderLaws_mul_val_eq Z hOmega hZero E D hED]
    exact hMR
  have hResult := fractionOrderLaws_mul_mem_trans Z hOmega hZero A B C D E F hb hd hf hFirst hSecond
  exact ⟨a, b, e, f, hp, hr, hb, hf, _, _, mul_spec Z hOmega hZero A F,
    mul_spec Z hOmega hZero E B, hResult⟩

/-- No represented class is strictly below itself. -/
theorem internalNonnegativeFractionClassLess_irrefl (Z : ZFCModel)
    {omega zero fractions equality projection x : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} =>
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection) :
    ¬ IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x x := by
  rintro ⟨p, q, hp, hq, hLess⟩
  have hSelf :=
    (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
      hProjection hp hp).mp ⟨p, q, hp, hq, hLess⟩
  exact fractionOrderLaws_cross_irrefl Z hOmega hZero hSelf

/-- Strict comparison of represented classes is transitive. -/
theorem internalNonnegativeFractionClassLess_trans (Z : ZFCModel)
    {omega zero fractions equality projection x y z : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} =>
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hXY : IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y)
    (hYZ : IsInternalNonnegativeFractionClassLess Z.1 omega zero projection y z) :
    IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x z := by
  obtain ⟨p, q, hp, hq, hPQ⟩ := hXY
  obtain ⟨q', r, hq', hr, hQ'R⟩ := hYZ
  have hQR :=
    (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
      hProjection hq hr).mp ⟨q', r, hq', hr, hQ'R⟩
  exact ⟨p, r, hp, hr, fractionOrderLaws_cross_trans Z hOmega hZero hPQ hQR⟩

/-- Two members of the represented quotient are equal or strictly ordered. -/
theorem internalNonnegativeFractionClassLess_trichotomy (Z : ZFCModel)
    {omega zero denominators fractions equality quotient projection x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} =>
      InternalRelation Z.1 equality a.val b.val))
    (hCarrier : IsInternalQuotientCarrier Z.1 fractions equality quotient)
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hx : Z.1.mem x quotient) (hy : Z.1.mem y quotient) :
    x = y ∨ IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y ∨
      IsInternalNonnegativeFractionClassLess Z.1 omega zero projection y x := by
  obtain ⟨p, hp, hpFiber⟩ := (hCarrier x).mp hx
  obtain ⟨q, hq, hqFiber⟩ := (hCarrier y).mp hy
  have hpx := (hProjection.2 p x).mpr ⟨hp, hpFiber⟩
  have hqy := (hProjection.2 q y).mpr ⟨hq, hqFiber⟩
  obtain ⟨a, b, ha, hb, hpPair⟩ := (hFractions p).mp hp
  obtain ⟨c, d, hc, hd, hqPair⟩ := (hFractions q).mp hq
  obtain ⟨hbOmega, hbNe⟩ := (hDenominators b).mp hb
  obtain ⟨hdOmega, hdNe⟩ := (hDenominators d).mp hd
  let A : InternalNatural Z.1 omega := ⟨a, ha⟩
  let B : InternalNatural Z.1 omega := ⟨b, hbOmega⟩
  let C : InternalNatural Z.1 omega := ⟨c, hc⟩
  let D : InternalNatural Z.1 omega := ⟨d, hdOmega⟩
  let left := mul Z hOmega hZero A D
  let right := mul Z hOmega hZero C B
  have hAD : IsInternalNaturalMultiplication Z.1 omega zero a d left.val :=
    mul_spec Z hOmega hZero A D
  have hCB : IsInternalNaturalMultiplication Z.1 omega zero c b right.val :=
    mul_spec Z hOmega hZero C B
  rcases zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega left.property).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega right.property).1 with heq | hlt | hgt
  · have hSame : IsInternalNaturalMultiplication Z.1 omega zero c b left.val := by
      rw [heq]
      exact hCB
    have hCross : IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p q :=
      ⟨a, b, c, d, hpPair, hqPair, hbNe, hdNe, left.val, hAD, hSame⟩
    exact Or.inl ((internalQuotientProjection_value_eq_iff Z fractions equality projection
      hProjection hEquiv ⟨p, hp⟩ ⟨q, hq⟩ hpx hqy).mpr ((hEquality p q).mpr hCross))
  · exact Or.inr (Or.inl ⟨p, q, hpx, hqy, a, b, c, d, hpPair, hqPair, hbNe, hdNe,
      left.val, right.val, hAD, hCB, hlt⟩)
  · exact Or.inr (Or.inr ⟨q, p, hqy, hpx, c, d, a, b, hqPair, hpPair, hdNe, hbNe,
      right.val, left.val, hCB, hAD, hgt⟩)

end Papers.DixmierSpectra260926319v2.Certificate
