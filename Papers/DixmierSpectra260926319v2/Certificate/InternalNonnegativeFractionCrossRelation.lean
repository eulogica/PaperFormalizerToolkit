module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalCartesianProduct
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplication

/-!
# Represented fraction pairs and equal cross products

A nonnegative fraction pair has a model natural numerator and a
nonzero model natural denominator. The represented comparison reads
the two cross products in the previously defined multiplication
relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

def IsInternalNonzeroNaturalCarrier (M : MembershipModel)
    (omega zero nonzero : M.Carrier) : Prop :=
  ∀ n : M.Carrier, M.mem n nonzero ↔ M.mem n omega ∧ n ≠ zero

/-- Separation constructs the model naturals other than the specified zero. -/
theorem zfcModel_internalNonzeroNaturalCarrier (Z : ZFCModel) (omega zero : Z.1.Carrier) :
    ∃ nonzero, IsInternalNonzeroNaturalCarrier Z.1 omega zero nonzero := by
  let formula : MembershipLanguage.Formula (Fin 2) :=
    ((Term.var (1 : Fin 2)).equal (Term.var 0)).not
  let params : Fin 1 → Z.1.Carrier := ![zero]
  obtain ⟨nonzero, hSet⟩ := zfcModel_separateMembershipFormula Z formula params omega
  refine ⟨nonzero, fun n => (hSet n).trans (and_congr Iff.rfl ?_)⟩
  simp only [formula, Formula.realize_not, Formula.realize_equal, Term.realize_var] <;> rfl

def IsInternalEqualFractionProducts (M : MembershipModel)
    (omega zero n d n' d' : M.Carrier) : Prop :=
  ∃ t, IsInternalNaturalMultiplication M omega zero n d' t ∧
    IsInternalNaturalMultiplication M omega zero n' d t

/-- Equality of cross products of two represented fraction pairs. -/
def IsInternalNonnegativeFractionCrossEquality (M : MembershipModel)
    (omega zero p q : M.Carrier) : Prop :=
  ∃ n d n' d' : M.Carrier,
    M.IsKuratowskiPair n d p ∧ M.IsKuratowskiPair n' d' q ∧
    d ≠ zero ∧ d' ≠ zero ∧ IsInternalEqualFractionProducts M omega zero n d n' d'

private noncomputable def equalFractionProductsAt {α : Type*} (omega zero n d n' d' : α) :
    MembershipLanguage.Formula α :=
  exOne fun i t =>
    internalNaturalMultiplicationFormula (i omega) (i zero) (i n) (i d') t ⊓
      internalNaturalMultiplicationFormula (i omega) (i zero) (i n') (i d) t

private theorem realize_equalFractionProductsAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero n d n' d' : α) :
    (equalFractionProductsAt omega zero n d n' d').Realize v ↔
      IsInternalEqualFractionProducts M (v omega) (v zero) (v n) (v d) (v n') (v d') := by
  simp only [equalFractionProductsAt, IsInternalEqualFractionProducts, realize_exOne M,
    Formula.realize_inf, internalNaturalMultiplicationFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalNonnegativeFractionCrossEqualityFormula {α : Type*}
    (omega zero p q : α) : MembershipLanguage.Formula α :=
  exOne fun i n => exOne fun j d => exOne fun k n' => exOne fun l d' =>
    let lift := l ∘ k ∘ j ∘ i
    let a := l (k (j n))
    let b := l (k d)
    let c := l n'
    pairAt a b (lift p) ⊓ (pairAt c d' (lift q) ⊓
      (((Term.var b).equal (Term.var (lift zero))).not ⊓
        (((Term.var d').equal (Term.var (lift zero))).not ⊓
          equalFractionProductsAt (lift omega) (lift zero) a b c d')))

theorem internalNonnegativeFractionCrossEqualityFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (omega zero p q : α) :
    (internalNonnegativeFractionCrossEqualityFormula omega zero p q).Realize v ↔
      IsInternalNonnegativeFractionCrossEquality M (v omega) (v zero) (v p) (v q) := by
  simp only [internalNonnegativeFractionCrossEqualityFormula, IsInternalNonnegativeFractionCrossEquality,
    realize_exOne M, Formula.realize_inf, realize_pairAt M, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, realize_equalFractionProductsAt M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private noncomputable def fractionRelationEntryAt {α : Type*} (omega zero entry : α) :
    MembershipLanguage.Formula α :=
  exOne fun i p => exOne fun j q => pairAt (j p) q (j (i entry)) ⊓
    internalNonnegativeFractionCrossEqualityFormula (j (i omega)) (j (i zero)) (j p) q

private theorem realize_fractionRelationEntryAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero entry : α) :
    (fractionRelationEntryAt omega zero entry).Realize v ↔
      ∃ p q : M.Carrier, M.IsKuratowskiPair p q (v entry) ∧
        IsInternalNonnegativeFractionCrossEquality M (v omega) (v zero) p q := by
  simp only [fractionRelationEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    internalNonnegativeFractionCrossEqualityFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The represented carrier of fraction pairs and the graph of equal cross products. -/
theorem zfcModel_internalNonnegativeFractionCrossRelation (Z : ZFCModel)
    (omega zero : Z.1.Carrier) :
    ∃ denominators fractions relation : Z.1.Carrier,
      IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators ∧
      IsInternalCartesianProduct Z.1 omega denominators fractions ∧
      ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
        IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p q := by
  obtain ⟨denominators, hDenominators⟩ := zfcModel_internalNonzeroNaturalCarrier Z omega zero
  obtain ⟨fractions, hFractions⟩ := zfcModel_internalCartesianProduct Z omega denominators
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z fractions
  let formula : MembershipLanguage.Formula (Fin 3) := fractionRelationEntryAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  obtain ⟨relation, hRelation⟩ := zfcModel_separateMembershipFormula Z formula params square
  have hAt (entry : Z.1.Carrier) : formula.Realize (Fin.snoc params entry) ↔
      ∃ p q : Z.1.Carrier, Z.1.IsKuratowskiPair p q entry ∧
        IsInternalNonnegativeFractionCrossEquality Z.1 omega zero p q :=
    realize_fractionRelationEntryAt Z.1 (Fin.snoc params entry) 0 1 2
  refine ⟨denominators, fractions, relation, hDenominators, hFractions, fun p q => ?_⟩
  constructor
  · rintro ⟨entry, he, hPair⟩
    obtain ⟨p', q', hPair', hEq⟩ := (hAt entry).mp ((hRelation entry).mp he).2
    obtain ⟨hp, hq⟩ := zfcModel_kuratowskiPair_injective Z hPair hPair'
    subst p'
    subst q'
    exact hEq
  · rintro ⟨n, d, n', d', hp, hq, hd, hd', t, hMul, hMul'⟩
    have hpMem := (hFractions p).mpr
      ⟨n, d, hMul.1, (hDenominators d).mpr ⟨hMul'.2.1, hd⟩, hp⟩
    have hqMem := (hFractions q).mpr
      ⟨n', d', hMul'.1, (hDenominators d').mpr ⟨hMul.2.1, hd'⟩, hq⟩
    obtain ⟨entry, hPair⟩ := zfcModel_kuratowskiPair_exists Z p q
    have heSquare := (hSquare entry).mpr ⟨p, q, hpMem, hqMem, hPair⟩
    have heFormula := (hAt entry).mpr ⟨p, q, hPair, n, d, n', d', hp, hq, hd, hd', t, hMul, hMul'⟩
    exact ⟨entry, (hRelation entry).mpr ⟨heSquare, heFormula⟩, hPair⟩

end Papers.DixmierSpectra260926319v2.Certificate
