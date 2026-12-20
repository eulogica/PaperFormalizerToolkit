module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNonnegativeFractionCrossRelation
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplicationSemiring
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplicationCancel

/-!
# The represented quotient of nonnegative fraction pairs

Commutativity and associativity rearrange the cross products. Cancellation
by a nonzero denominator proves transitivity. The resulting set of
equivalence classes and its projection are represented in the model.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)

private theorem fraction_mul_swap (Z : ZFCModel)
    {omega zero a b c ab ac t : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hAB : IsInternalNaturalMultiplication Z.1 omega zero a b ab)
    (hAC : IsInternalNaturalMultiplication Z.1 omega zero a c ac)
    (hResult : IsInternalNaturalMultiplication Z.1 omega zero ab c t) :
    IsInternalNaturalMultiplication Z.1 omega zero ac b t := by
  obtain ⟨bc, hBC, _⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAB.2.1 hAC.2.1
  have hA_BC := zfcModel_internalNaturalMultiplication_assoc Z hOmega hZero hAB hBC hResult
  have hCB := zfcModel_internalNaturalMultiplication_comm Z hOmega hZero hBC
  obtain ⟨w, hw, _⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAC.2.2.1 hAB.2.1
  have hA_CB := zfcModel_internalNaturalMultiplication_assoc Z hOmega hZero hAC hCB hw
  obtain ⟨v, _, hUnique⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hA_BC.1 hA_BC.2.1
  have hEq : w = t := (hUnique w hA_CB).trans (hUnique t hA_BC).symm
  exact hEq ▸ hw

/-- Cross-product equality is an equivalence when nonzero factors can be cancelled. -/
theorem internalNonnegativeFractionCrossEquality_equivalence_of_cancel (Z : ZFCModel)
    {omega zero denominators fractions : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hCancel : ∀ {x y d product : Z.1.Carrier}, d ≠ zero →
      IsInternalNaturalMultiplication Z.1 omega zero x d product →
      IsInternalNaturalMultiplication Z.1 omega zero y d product → x = y) :
    Equivalence (fun p q : {x : Z.1.Carrier // Z.1.mem x fractions} =>
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p.val q.val) := by
  constructor
  · intro p
    obtain ⟨n, d, hn, hd, hp⟩ := (hFractions p.val).mp p.property
    obtain ⟨hdOmega, hdNonzero⟩ := (hDenominators d).mp hd
    obtain ⟨t, ht, _⟩ := zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hn hdOmega
    exact ⟨n, d, n, d, hp, hp, hdNonzero, hdNonzero, t, ht, ht⟩
  · rintro p q ⟨n, d, n', d', hp, hq, hd, hd', t, ht, ht'⟩
    exact ⟨n', d', n, d, hq, hp, hd', hd, t, ht', ht⟩
  · rintro p q r ⟨a, b, c, d, hp, hq, hb, hd, u, hAD, hCB⟩
      ⟨c', d', e, f, hq', hr, _, hf, v, hCF, hED⟩
    obtain ⟨hc, hd'⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
    subst c'
    subst d'
    obtain ⟨left, hLeft, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAD.1 hCF.2.1
    obtain ⟨right, hRight, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hED.1 hCB.2.1
    obtain ⟨t, ht, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAD.2.2.1 hCF.2.1
    have hLeftScaled := fraction_mul_swap Z hOmega hZero hAD hLeft ht
    have hIntermediate := fraction_mul_swap Z hOmega hZero hCB hCF ht
    have hRightScaled := fraction_mul_swap Z hOmega hZero hED hRight hIntermediate
    have hEq : left = right := hCancel hd hLeftScaled hRightScaled
    exact ⟨a, b, e, f, hp, hr, hb, hf, left, hLeft, hEq.symm ▸ hRight⟩

/-- The represented quotient carrier for nonnegative fractions. -/
theorem zfcModel_internalNonnegativeFractionQuotient (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    ∃ denominators fractions relation quotient projection : Z.1.Carrier,
      IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators ∧
      IsInternalCartesianProduct Z.1 omega denominators fractions ∧
      (∀ p q, InternalRelation Z.1 relation p q ↔
        IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p q) ∧
      Equivalence (fun p q : {x : Z.1.Carrier // Z.1.mem x fractions} =>
        InternalRelation Z.1 relation p.val q.val) ∧
      IsInternalQuotientCarrier Z.1 fractions relation quotient ∧
      IsInternalQuotientProjection Z.1 fractions relation projection := by
  have hCancel {x y d product : Z.1.Carrier} (hd : d ≠ zero)
      (hx : IsInternalNaturalMultiplication Z.1 omega zero x d product)
      (hy : IsInternalNaturalMultiplication Z.1 omega zero y d product) : x = y :=
    zfcModel_internalNaturalMultiplication_right_injective Z hOmega hZero hd
      (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero hx)
      (zfcModel_internalNaturalMultiplication_comm Z hOmega hZero hy)
  obtain ⟨denominators, fractions, relation, hD, hF, hR⟩ :=
    zfcModel_internalNonnegativeFractionCrossRelation Z omega zero
  have hCross := internalNonnegativeFractionCrossEquality_equivalence_of_cancel
    Z hOmega hZero hD hF hCancel
  have hEquiv : Equivalence (fun p q : {x : Z.1.Carrier // Z.1.mem x fractions} =>
      InternalRelation Z.1 relation p.val q.val) := by
    constructor
    · intro p
      exact (hR p.val p.val).mpr (hCross.refl p)
    · intro p q hpq
      exact (hR q.val p.val).mpr (hCross.symm ((hR p.val q.val).mp hpq))
    · intro p q r hpq hqr
      exact (hR p.val r.val).mpr (hCross.trans ((hR p.val q.val).mp hpq) ((hR q.val r.val).mp hqr))
  obtain ⟨quotient, projection, hQ, hProj⟩ :=
    zfcModel_internalQuotientPresentation Z fractions relation
  exact ⟨denominators, fractions, relation, quotient, projection, hD, hF, hR, hEquiv, hQ, hProj⟩

end Papers.DixmierSpectra260926319v2.Certificate
