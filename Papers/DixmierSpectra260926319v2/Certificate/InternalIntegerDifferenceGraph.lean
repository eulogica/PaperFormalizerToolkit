module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerDifference
public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientClassCorrespondence

/-!
# Represented equality of formal integer differences

Two pairs of model naturals represent equal differences when their cross
sums coincide. Separation collects the graph in the square of the
represented natural-pair carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

def IsInternalIntegerDifferenceEquality (M : MembershipModel)
    (omega zero p q : M.Carrier) : Prop :=
  ∃ a b c d : M.Carrier, M.IsKuratowskiPair a b p ∧ M.IsKuratowskiPair c d q ∧
    IsInternalIntegerDifferenceRelated M omega zero a b c d

private noncomputable def crossSumAt {α : Type*} (omega zero a b c d : α) :
    MembershipLanguage.Formula α :=
  exOne fun i sum =>
    internalNaturalAdditionFormula (i omega) (i zero) (i a) (i d) sum ⊓
      internalNaturalAdditionFormula (i omega) (i zero) (i c) (i b) sum

private theorem realize_crossSumAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero a b c d : α) :
    (crossSumAt omega zero a b c d).Realize v ↔
      IsInternalIntegerDifferenceRelated M (v omega) (v zero) (v a) (v b) (v c) (v d) := by
  simp only [crossSumAt, IsInternalIntegerDifferenceRelated, realize_exOne M, Formula.realize_inf,
    internalNaturalAdditionFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The first-order comparison of the differences coded by two model pairs. -/
@[no_expose] noncomputable def internalIntegerDifferenceEqualityFormula {α : Type*}
    (omega zero p q : α) : MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b => exOne fun k c => exOne fun l d =>
    let old := l ∘ k ∘ j ∘ i
    let a' := l (k (j a))
    let b' := l (k b)
    let c' := l c
    pairAt a' b' (old p) ⊓ (pairAt c' d (old q) ⊓ crossSumAt (old omega) (old zero) a' b' c' d)

theorem internalIntegerDifferenceEqualityFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (omega zero p q : α) :
    (internalIntegerDifferenceEqualityFormula omega zero p q).Realize v ↔
      IsInternalIntegerDifferenceEquality M (v omega) (v zero) (v p) (v q) := by
  simp only [internalIntegerDifferenceEqualityFormula, IsInternalIntegerDifferenceEquality,
    realize_exOne M, Formula.realize_inf, realize_pairAt M, realize_crossSumAt M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private noncomputable def differenceEntryAt {α : Type*} (omega zero entry : α) :
    MembershipLanguage.Formula α :=
  exOne fun i p => exOne fun j q => pairAt (j p) q (j (i entry)) ⊓
    internalIntegerDifferenceEqualityFormula (j (i omega)) (j (i zero)) (j p) q

private theorem realize_differenceEntryAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero entry : α) :
    (differenceEntryAt omega zero entry).Realize v ↔
      ∃ p q : M.Carrier, M.IsKuratowskiPair p q (v entry) ∧
        IsInternalIntegerDifferenceEquality M (v omega) (v zero) p q := by
  simp only [differenceEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    internalIntegerDifferenceEqualityFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- Construct the carrier of natural pairs and the graph of formal difference equality. -/
theorem zfcModel_internalIntegerDifferenceGraph (Z : ZFCModel) (omega zero : Z.1.Carrier) :
    ∃ product relation : Z.1.Carrier,
      (∀ p : Z.1.Carrier, Z.1.mem p product ↔
        ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p) ∧
      (∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
        IsInternalIntegerDifferenceEquality Z.1 omega zero p q) := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct Z omega
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z product
  let formula : MembershipLanguage.Formula (Fin 3) := differenceEntryAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  obtain ⟨relation, hRelation⟩ := zfcModel_separateMembershipFormula Z formula params square
  have hAt (entry : Z.1.Carrier) : formula.Realize (Fin.snoc params entry) ↔
      ∃ p q : Z.1.Carrier, Z.1.IsKuratowskiPair p q entry ∧
        IsInternalIntegerDifferenceEquality Z.1 omega zero p q :=
    realize_differenceEntryAt Z.1 (Fin.snoc params entry) 0 1 2
  refine ⟨product, relation, hProduct, fun p q => ?_⟩
  constructor
  · rintro ⟨entry, he, hEntry⟩
    obtain ⟨p', q', hEntry', hEq⟩ := (hAt entry).mp ((hRelation entry).mp he).2
    obtain ⟨hp, hq⟩ := zfcModel_kuratowskiPair_injective Z hEntry hEntry'
    subst p'
    subst q'
    exact hEq
  · rintro ⟨a, b, c, d, hp, hq, sum, ha, hc⟩
    have hpMem := (hProduct p).mpr ⟨a, b, ha.1, hc.2.1, hp⟩
    have hqMem := (hProduct q).mpr ⟨c, d, hc.1, ha.2.1, hq⟩
    obtain ⟨entry, hEntry⟩ := zfcModel_kuratowskiPair_exists Z p q
    exact ⟨entry, (hRelation entry).mpr ⟨(hSquare entry).mpr ⟨p, q, hpMem, hqMem, hEntry⟩,
      (hAt entry).mpr ⟨p, q, hEntry, a, b, c, d, hp, hq, sum, ha, hc⟩⟩, hEntry⟩

/-- The represented classes of formal differences of model naturals.

The projection identifies exactly the represented cross-sum relation.
The theorem concerns the carrier and its equality relation. -/
theorem zfcModel_internalIntegerCarrier (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    ∃ product relation integers projection : Z.1.Carrier,
      (∀ p : Z.1.Carrier, Z.1.mem p product ↔
        ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p) ∧
      (∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
        IsInternalIntegerDifferenceEquality Z.1 omega zero p q) ∧
      Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} =>
        InternalRelation Z.1 relation p.val q.val) ∧
      IsInternalQuotientCarrier Z.1 product relation integers ∧
      IsInternalQuotientProjection Z.1 product relation projection := by
  classical
  obtain ⟨product, relation, hProduct, hRelation⟩ := zfcModel_internalIntegerDifferenceGraph Z omega zero
  let P := {p : Z.1.Carrier // Z.1.mem p product}
  have hCoordinates (p : P) : ∃ a b : InternalNatural Z.1 omega,
      Z.1.IsKuratowskiPair a.val b.val p.val := by
    obtain ⟨a, b, ha, hb, hPair⟩ := (hProduct p.val).mp p.property
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hPair⟩
  choose left right hPair using hCoordinates
  let decode (p : P) : InternalNatural Z.1 omega × InternalNatural Z.1 omega := (left p, right p)
  have hDecode (p q : P) : InternalRelation Z.1 relation p.val q.val ↔
      InternalIntegerDifference.Related Z hOmega hZero (decode p) (decode q) := by
    rw [hRelation p.val q.val,
      InternalIntegerDifference.related_iff_witnessed Z hOmega hZero]
    change IsInternalIntegerDifferenceEquality Z.1 omega zero p.val q.val ↔
      IsInternalIntegerDifferenceRelated Z.1 omega zero (left p).val (right p).val
        (left q).val (right q).val
    constructor
    · rintro ⟨a, b, c, d, hp, hq, hEq⟩
      obtain ⟨ha, hb⟩ := zfcModel_kuratowskiPair_injective Z hp (hPair p)
      obtain ⟨hc, hd⟩ := zfcModel_kuratowskiPair_injective Z hq (hPair q)
      subst a
      subst b
      subst c
      subst d
      exact hEq
    · exact fun hEq => ⟨_, _, _, _, hPair p, hPair q, hEq⟩
  have hEquiv : Equivalence (fun p q : P => InternalRelation Z.1 relation p.val q.val) := by
    have hTyped := InternalIntegerDifference.equivalence Z hOmega hZero
    constructor
    · intro p
      exact (hDecode p p).mpr (hTyped.refl (decode p))
    · intro p q h
      exact (hDecode q p).mpr (hTyped.symm ((hDecode p q).mp h))
    · intro p q r hpq hqr
      exact (hDecode p r).mpr (hTyped.trans ((hDecode p q).mp hpq) ((hDecode q r).mp hqr))
  obtain ⟨integers, projection, hCarrier, hProjection⟩ :=
    zfcModel_internalQuotientPresentation Z product relation
  exact ⟨product, relation, integers, projection, hProduct, hRelation, hEquiv, hCarrier, hProjection⟩

end Papers.DixmierSpectra260926319v2.Certificate
