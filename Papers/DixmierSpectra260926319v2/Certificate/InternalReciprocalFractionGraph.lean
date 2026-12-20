module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNonnegativeFractionClassOrder

/-!
# The represented reciprocal map on nonzero natural denominators

Replacement collects the values obtained by projecting the pairs `(one, d)`.
Cross-product comparison of two such pairs reads the natural membership
relation in the opposite direction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective zfcModel_kuratowskiPair_unique)

/-- The projection assigns the pair of one and the denominator to this value. -/
def IsInternalReciprocalFractionValue (M : MembershipModel)
    (one projection denominator result : M.Carrier) : Prop :=
  ∃ p, M.IsKuratowskiPair one denominator p ∧ InternalFunctionValue M projection p result

@[no_expose] noncomputable def internalReciprocalFractionValueFormula {α : Type*}
    (one projection denominator result : α) : MembershipLanguage.Formula α :=
  exOne fun i p => pairAt (i one) (i denominator) p ⊓ valueAt (i projection) p (i result)

theorem internalReciprocalFractionValueFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (one projection denominator result : α) :
    (internalReciprocalFractionValueFormula one projection denominator result).Realize v ↔
      IsInternalReciprocalFractionValue M (v one) (v projection) (v denominator) (v result) := by
  simp only [internalReciprocalFractionValueFormula, IsInternalReciprocalFractionValue,
    realize_exOne M, Formula.realize_inf, realize_pairAt M, realize_valueAt M,
    Sum.elim_inl, Sum.elim_inr]

private theorem reciprocalFraction_one_mem (Z : ZFCModel)
    {omega zero one : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hOne : Z.1.IsSuccessor zero one) :
    Z.1.mem one omega := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heEq : e = zero := Z.2.extensionality e zero fun x ↦
    ⟨fun hx ↦ (he x hx).elim, fun hx ↦ (hZero x hx).elim⟩
  have hZeroMem : Z.1.mem zero omega := heEq ▸ heOmega
  obtain ⟨s, hs, hsOmega⟩ := hOmega.1.2 zero hZeroMem
  have hsEq : s = one := Z.2.extensionality s one fun x ↦ (hs x).trans (hOne x).symm
  exact hsEq ▸ hsOmega

/-- A value of the reciprocal relation uses a denominator from the represented domain. -/
theorem internalReciprocalFractionValue_mem_denominators (Z : ZFCModel)
    {omega one denominators fractions equality projection d x : Z.1.Carrier}
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hValue : IsInternalReciprocalFractionValue Z.1 one projection d x) :
    Z.1.mem d denominators := by
  obtain ⟨p, hp, hpx⟩ := hValue
  obtain ⟨a, b, _, hb, hPair⟩ := (hFractions p).mp ((hProjection.2 p x).mp hpx).1
  have hEq : b = d := (zfcModel_kuratowskiPair_injective Z hPair hp).2
  exact hEq ▸ hb

/-- The projection of `(one, d)` is represented by a graph on the denominator set. -/
theorem zfcModel_internalReciprocalFractionGraph (Z : ZFCModel)
    {omega zero one denominators fractions equality quotient projection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hCarrier : IsInternalQuotientCarrier Z.1 fractions equality quotient)
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection) :
    ∃ graph : Z.1.Carrier, IsInternalFunctionGraphInto Z.1 denominators quotient graph ∧
      ∀ d x : Z.1.Carrier, InternalFunctionValue Z.1 graph d x ↔
        IsInternalReciprocalFractionValue Z.1 one projection d x := by
  let formula : MembershipLanguage.Formula (Fin 4) := internalReciprocalFractionValueFormula 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![one, projection]
  have hAt (d x : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params d) x) ↔
        IsInternalReciprocalFractionValue Z.1 one projection d x :=
    internalReciprocalFractionValueFormula_realizes Z.1 (Fin.snoc (Fin.snoc params d) x) 0 1 2 3
  have hOneMem := reciprocalFraction_one_mem Z hOmega hZero hOne
  have hUnique (d : Z.1.Carrier) (hd : Z.1.mem d denominators) :
      ∃! x, IsInternalReciprocalFractionValue Z.1 one projection d x := by
    obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z one d
    have hpMem := (hFractions p).mpr ⟨one, d, hOneMem, hd, hp⟩
    obtain ⟨x, hpx⟩ : ∃ x, InternalFunctionValue Z.1 projection p x :=
      hProjection.1.2.1 p hpMem
    refine ⟨x, ⟨p, hp, hpx⟩, ?_⟩
    rintro y ⟨q, hq, hqy⟩
    have hEq : q = p := zfcModel_kuratowskiPair_unique Z hq hp
    subst q
    exact graphValue_unique Z.1 hProjection.1 hqy hpx
  obtain ⟨graph, hGraph, hLookup⟩ := zfcModel_graphOfRealizedFunction Z denominators formula params
    (IsInternalReciprocalFractionValue Z.1 one projection) hAt hUnique
  refine ⟨graph, ⟨hGraph, ?_⟩, ?_⟩
  · intro d x hValue
    obtain ⟨p, _, hpx⟩ := ((hLookup d x).mp hValue).2
    exact (hCarrier x).mpr ⟨p, (hProjection.2 p x).mp hpx⟩
  · intro d x
    refine ⟨fun h ↦ ((hLookup d x).mp h).2, ?_⟩
    intro h
    exact (hLookup d x).mpr
      ⟨internalReciprocalFractionValue_mem_denominators Z hFractions hProjection h, h⟩

/-- Comparison of reciprocal values reverses membership of their denominators. -/
theorem internalReciprocalFractionValue_classLess_iff (Z : ZFCModel)
    {omega zero one denominators fractions equality projection d e x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} ↦
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hx : IsInternalReciprocalFractionValue Z.1 one projection d x)
    (hy : IsInternalReciprocalFractionValue Z.1 one projection e y) :
    IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y ↔ Z.1.mem e d := by
  have hd := (hDenominators d).mp
    (internalReciprocalFractionValue_mem_denominators Z hFractions hProjection hx)
  have he := (hDenominators e).mp
    (internalReciprocalFractionValue_mem_denominators Z hFractions hProjection hy)
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  have hD := zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne hd.1
  have hE := zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne he.1
  refine (internalNonnegativeFractionClassLess_iff_crossLess Z hOmega hZero hEquality hEquiv
    hProjection hpx hqy).trans ?_
  constructor
  · rintro ⟨a, b, c, f, hp', hq', _, _, left, right, hLeft, hRight, hLess⟩
    obtain ⟨ha, hb⟩ := zfcModel_kuratowskiPair_injective Z hp' hp
    obtain ⟨hc, hf⟩ := zfcModel_kuratowskiPair_injective Z hq' hq
    subst a
    subst b
    subst c
    subst f
    obtain ⟨_, _, hUniqueE⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hE.1 he.1
    obtain ⟨_, _, hUniqueD⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hD.1 hd.1
    have hLeftEq : left = e := (hUniqueE left hLeft).trans (hUniqueE e hE).symm
    have hRightEq : right = d := (hUniqueD right hRight).trans (hUniqueD d hD).symm
    simpa only [hLeftEq, hRightEq] using hLess
  · intro hLess
    exact ⟨one, d, one, e, hp, hq, hd.2, he.2, e, d, hE, hD, hLess⟩

/-- Graph values satisfy the same order reversal with the exact lookup specification. -/
theorem internalReciprocalFractionGraph_value_classLess_iff (Z : ZFCModel)
    {omega zero one denominators fractions equality projection graph d e x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hOne : Z.1.IsSuccessor zero one)
    (hDenominators : IsInternalNonzeroNaturalCarrier Z.1 omega zero denominators)
    (hFractions : IsInternalCartesianProduct Z.1 omega denominators fractions)
    (hEquality : ∀ a b, InternalRelation Z.1 equality a b ↔
      IsInternalNonnegativeFractionCrossEquality Z.1 omega zero a b)
    (hEquiv : Equivalence (fun a b : {z : Z.1.Carrier // Z.1.mem z fractions} ↦
      InternalRelation Z.1 equality a.val b.val))
    (hProjection : IsInternalQuotientProjection Z.1 fractions equality projection)
    (hLookup : ∀ a b, InternalFunctionValue Z.1 graph a b ↔
      IsInternalReciprocalFractionValue Z.1 one projection a b)
    (hx : InternalFunctionValue Z.1 graph d x) (hy : InternalFunctionValue Z.1 graph e y) :
    IsInternalNonnegativeFractionClassLess Z.1 omega zero projection x y ↔ Z.1.mem e d :=
  internalReciprocalFractionValue_classLess_iff Z hOmega hZero hOne hDenominators hFractions
    hEquality hEquiv hProjection ((hLookup d x).mp hx) ((hLookup e y).mp hy)

end Papers.DixmierSpectra260926319v2.Certificate
