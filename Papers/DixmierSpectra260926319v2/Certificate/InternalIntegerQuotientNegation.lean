module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerQuotientOperations

/-!
# Represented negation on the integer quotient

Negation exchanges the natural coordinates of a representative and projects the
new pair. Cross-sum congruence makes the projected value independent of the
representative. Replacement collects the resulting function on integer classes.
-/

@[expose] public section
namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_exists)

/-- Two integer classes are negatives when swapped natural pairs represent them. -/
def IsInternalIntegerClassNeg (M : MembershipModel)
    (omega projection x y : M.Carrier) : Prop :=
  ∃ a b, M.mem a omega ∧ M.mem b omega ∧
    IsInternalIntegerPairProjection M projection a b x ∧
    IsInternalIntegerPairProjection M projection b a y

@[no_expose] noncomputable def internalIntegerClassNegFormula {α : Type*}
    (omega projection x y : α) : MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b =>
    memAt (j a) (j (i omega)) ⊓
      (memAt b (j (i omega)) ⊓
        (internalIntegerPairProjectionFormula (j (i projection)) (j a) b (j (i x)) ⊓
          internalIntegerPairProjectionFormula (j (i projection)) b (j a) (j (i y))))

theorem internalIntegerClassNegFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega projection x y : α) :
    (internalIntegerClassNegFormula omega projection x y).Realize valuation ↔
      IsInternalIntegerClassNeg M (valuation omega) (valuation projection)
        (valuation x) (valuation y) := by
  simp only [internalIntegerClassNegFormula, IsInternalIntegerClassNeg,
    realize_exOne M, Formula.realize_inf, realize_memAt M,
    internalIntegerPairProjectionFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

private theorem internalIntegerClassNeg_iff_typed (M : MembershipModel)
    {omega projection x y : M.Carrier} :
    IsInternalIntegerClassNeg M omega projection x y ↔
      ∃ p : InternalNatural M omega × InternalNatural M omega,
        IsInternalIntegerPairProjection M projection p.1.val p.2.val x ∧
        IsInternalIntegerPairProjection M projection
          (InternalIntegerDifference.pairNeg p).1.val
          (InternalIntegerDifference.pairNeg p).2.val y := by
  constructor
  · rintro ⟨a, b, ha, hb, hx, hy⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hx, hy⟩
  · rintro ⟨p, hx, hy⟩
    exact ⟨p.1.val, p.2.val, p.1.property, p.2.property, hx, hy⟩

/-- Swapping the coordinates twice restores the input class. -/
theorem internalIntegerClassNeg_symm (M : MembershipModel) {omega projection x y : M.Carrier}
    (h : IsInternalIntegerClassNeg M omega projection x y) :
    IsInternalIntegerClassNeg M omega projection y x := by
  obtain ⟨a, b, ha, hb, hx, hy⟩ := h
  exact ⟨b, a, hb, ha, hy, hx⟩

private theorem negation_pair_hasProjection (Z : ZFCModel)
    {omega product relation projection : Z.1.Carrier}
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (p : InternalNatural Z.1 omega × InternalNatural Z.1 omega) :
    ∃ x, IsInternalIntegerPairProjection Z.1 projection p.1.val p.2.val x := by
  obtain ⟨entry, hPair⟩ := zfcModel_kuratowskiPair_exists Z p.1.val p.2.val
  have hEntry := (hProduct entry).mpr ⟨_, _, p.1.property, p.2.property, hPair⟩
  obtain ⟨x, hValue⟩ : ∃ x, InternalFunctionValue Z.1 projection entry x :=
    hProjection.1.2.1 entry hEntry
  exact ⟨x, entry, hPair, hValue⟩

/-- Every represented integer class has a unique negative class. -/
theorem zfcModel_internalIntegerClassNeg_existsUnique (Z : ZFCModel)
    {omega zero product relation integers projection x : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} ↦
      InternalRelation Z.1 relation p.val q.val))
    (hCarrier : IsInternalQuotientCarrier Z.1 product relation integers)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (hx : Z.1.mem x integers) :
    ∃! y, IsInternalIntegerClassNeg Z.1 omega projection x y := by
  obtain ⟨entry, he, hFiber⟩ := (hCarrier x).mp hx
  obtain ⟨a, b, ha, hb, hPair⟩ := (hProduct entry).mp he
  let p : InternalNatural Z.1 omega × InternalNatural Z.1 omega := (⟨a, ha⟩, ⟨b, hb⟩)
  have hX : IsInternalIntegerPairProjection Z.1 projection p.1.val p.2.val x :=
    ⟨entry, hPair, (hProjection.2 entry x).mpr ⟨he, hFiber⟩⟩
  obtain ⟨y, hY⟩ := negation_pair_hasProjection Z hProduct hProjection
    (InternalIntegerDifference.pairNeg p)
  refine ⟨y, (internalIntegerClassNeg_iff_typed Z.1).mpr ⟨p, hX, hY⟩, ?_⟩
  intro w hw
  obtain ⟨q, hX', hW⟩ := (internalIntegerClassNeg_iff_typed Z.1).mp hw
  have hRelated := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := q) (right := p) hX' hX).mp rfl
  exact (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection
    (left := InternalIntegerDifference.pairNeg q)
    (right := InternalIntegerDifference.pairNeg p) hW hY).mpr
      (InternalIntegerDifference.pairNeg_congr Z hOmega hZero hRelated)

/-- The model contains a total negation graph with exact lookup on raw carrier elements. -/
theorem zfcModel_internalIntegerQuotientNegation (Z : ZFCModel)
    {omega zero product relation integers projection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} ↦
      InternalRelation Z.1 relation p.val q.val))
    (hCarrier : IsInternalQuotientCarrier Z.1 product relation integers)
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection) :
    ∃ graph : Z.1.Carrier, IsInternalFunctionGraphInto Z.1 integers integers graph ∧
      ∀ x y : Z.1.Carrier, InternalFunctionValue Z.1 graph x y ↔
        IsInternalIntegerClassNeg Z.1 omega projection x y := by
  let formula : MembershipLanguage.Formula (Fin 4) := internalIntegerClassNegFormula 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![omega, projection]
  have hAt (x y : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params x) y) ↔
        IsInternalIntegerClassNeg Z.1 omega projection x y :=
    internalIntegerClassNegFormula_realizes Z.1 (Fin.snoc (Fin.snoc params x) y) 0 1 2 3
  obtain ⟨graph, hGraph, hLookup⟩ := zfcModel_graphOfRealizedFunction Z integers formula params
    (IsInternalIntegerClassNeg Z.1 omega projection) hAt
    (fun x hx ↦ zfcModel_internalIntegerClassNeg_existsUnique Z hOmega hZero
      hProduct hRelation hEquiv hCarrier hProjection hx)
  refine ⟨graph, ⟨hGraph, ?_⟩, ?_⟩
  · intro x y hy
    obtain ⟨_, _, _, _, _, hY⟩ := ((hLookup x y).mp hy).2
    exact internalIntegerPairProjection_mem_carrier Z.1 hCarrier hProjection hY
  · intro x y
    refine ⟨fun h ↦ ((hLookup x y).mp h).2, ?_⟩
    intro h
    obtain ⟨a, b, ha, hb, hX, hY⟩ := h
    exact (hLookup x y).mpr
      ⟨internalIntegerPairProjection_mem_carrier Z.1 hCarrier hProjection hX,
        a, b, ha, hb, hX, hY⟩

/-- Values of the represented negation graph satisfy the involution law. -/
theorem internalIntegerQuotientNegation_value_involutive (M : MembershipModel)
    {omega integers projection graph x y z : M.Carrier}
    (hGraph : IsInternalFunctionGraphInto M integers integers graph)
    (hLookup : ∀ x y : M.Carrier, InternalFunctionValue M graph x y ↔
      IsInternalIntegerClassNeg M omega projection x y)
    (hXY : InternalFunctionValue M graph x y) (hYZ : InternalFunctionValue M graph y z) :
    z = x := by
  have hYX := (hLookup y x).mpr (internalIntegerClassNeg_symm M ((hLookup x y).mp hXY))
  exact graphValue_unique M hGraph.1 hYZ hYX

/-- A class plus its negative is the class of the pair of zeros. -/
theorem zfcModel_internalIntegerClassSum_of_neg (Z : ZFCModel)
    {omega zero product relation projection x y z : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ a b : Z.1.Carrier, Z.1.mem a omega ∧ Z.1.mem b omega ∧ Z.1.IsKuratowskiPair a b p)
    (hRelation : ∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
      IsInternalIntegerDifferenceEquality Z.1 omega zero p q)
    (hEquiv : Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} ↦
      InternalRelation Z.1 relation p.val q.val))
    (hProjection : IsInternalQuotientProjection Z.1 product relation projection)
    (hNeg : IsInternalIntegerClassNeg Z.1 omega projection x y)
    (hZ : IsInternalIntegerPairProjection Z.1 projection zero zero z) :
    IsInternalIntegerClassSum Z.1 omega zero projection x y z := by
  obtain ⟨p, hX, hY⟩ := (internalIntegerClassNeg_iff_typed Z.1).mp hNeg
  let q := InternalIntegerDifference.pairNeg p
  let output := InternalIntegerDifference.pairAdd Z hOmega hZero p q
  obtain ⟨w, hW⟩ := negation_pair_hasProjection Z hProduct hProjection output
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heZero : e = zero := Z.2.extensionality e zero fun t ↦
    ⟨fun h ↦ (he t h).elim, fun h ↦ (hZero t h).elim⟩
  let zeroCode : InternalNatural Z.1 omega := ⟨zero, heZero ▸ heOmega⟩
  have hwz : w = z := (internalIntegerPairProjection_value_eq_iff Z hOmega hZero
    hProduct hRelation hEquiv hProjection (left := output) (right := (zeroCode, zeroCode))
    hW hZ).mpr (InternalIntegerDifference.pairAdd_pairNeg_related_diagonal Z hOmega hZero
      p zeroCode)
  exact ⟨p.1.val, p.2.val, hX, q.1.val, q.2.val, hY, output.1.val, output.2.val,
    hwz ▸ hW,
    (InternalIntegerDifference.pairAdd_eq_iff_witnessed Z hOmega hZero p q output).mp rfl⟩

end Papers.DixmierSpectra260926319v2.Certificate
