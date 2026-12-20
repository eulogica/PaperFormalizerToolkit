module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalRealUpperCuts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Represented order of closed upper cuts

The order on real codes reverses inclusion. Separation in the square of
the supplied carrier gives both order graphs. Faithful decoding of
rational membership identifies these comparisons with the ordinary
order on the decoded real values.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (InternalRelation zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- The modeled upper cut for the larger real is contained in the smaller real's cut. -/
def IsInternalRealUpperCutLE (M : MembershipModel) (reals x y : M.Carrier) : Prop :=
  M.mem x reals ∧ M.mem y reals ∧ InternalSubset M y x

/-- Strict order is proper reverse inclusion on the supplied carrier. -/
def IsInternalRealUpperCutLT (M : MembershipModel) (reals x y : M.Carrier) : Prop :=
  IsInternalRealUpperCutLE M reals x y ∧ ¬ InternalSubset M x y

/-- Membership-language syntax for nonstrict upper-cut order. -/
@[no_expose] noncomputable def internalRealUpperCutLEFormula {α : Type*}
    (reals x y : α) : MembershipLanguage.Formula α :=
  memAt x reals ⊓ (memAt y reals ⊓ internalSubsetFormula y x)

/-- Membership-language syntax for strict upper-cut order. -/
@[no_expose] noncomputable def internalRealUpperCutLTFormula {α : Type*}
    (reals x y : α) : MembershipLanguage.Formula α :=
  internalRealUpperCutLEFormula reals x y ⊓ (internalSubsetFormula x y).not

theorem internalRealUpperCutLEFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (reals x y : α) :
    (internalRealUpperCutLEFormula reals x y).Realize v ↔
      IsInternalRealUpperCutLE M (v reals) (v x) (v y) := by
  simp only [internalRealUpperCutLEFormula, IsInternalRealUpperCutLE, Formula.realize_inf,
    realize_memAt M, internalSubsetFormula_realizes M]

theorem internalRealUpperCutLTFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (reals x y : α) :
    (internalRealUpperCutLTFormula reals x y).Realize v ↔
      IsInternalRealUpperCutLT M (v reals) (v x) (v y) := by
  simp only [internalRealUpperCutLTFormula, IsInternalRealUpperCutLT,
    Formula.realize_inf, Formula.realize_not, internalRealUpperCutLEFormula_realizes M,
    internalSubsetFormula_realizes M]

private theorem separateRealCutOrderGraph (Z : ZFCModel) (reals square : Z.1.Carrier)
    (hSquare : IsInternalComplexPairCarrier Z.1 reals square)
    (formula : MembershipLanguage.Formula (Fin 2)) (comparison : Z.1.Carrier → Z.1.Carrier → Prop)
    (hTruth : ∀ entry, formula.Realize (Fin.snoc ![reals] entry) ↔
      ∃ x y : Z.1.Carrier, Z.1.IsKuratowskiPair x y entry ∧ comparison x y)
    (hEndpoints : ∀ x y, comparison x y → Z.1.mem x reals ∧ Z.1.mem y reals) :
    ∃ graph : Z.1.Carrier,
      ∀ x y, InternalRelation Z.1 graph x y ↔ comparison x y := by
  obtain ⟨graph, hGraph⟩ := zfcModel_separateMembershipFormula Z formula ![reals] square
  refine ⟨graph, fun x y => ?_⟩
  constructor
  · rintro ⟨entry, he, hEntry⟩
    obtain ⟨x', y', hPair, hComparison⟩ := (hTruth entry).mp ((hGraph entry).mp he).2
    obtain ⟨hx, hy⟩ := zfcModel_kuratowskiPair_injective Z hEntry hPair
    subst x'
    subst y'
    exact hComparison
  · intro hComparison
    obtain ⟨hx, hy⟩ := hEndpoints x y hComparison
    obtain ⟨entry, hEntry⟩ := zfcModel_kuratowskiPair_exists Z x y
    exact ⟨entry, (hGraph entry).mpr ⟨(hSquare entry).mpr ⟨x, y, hx, hy, hEntry⟩,
      (hTruth entry).mpr ⟨x, y, hEntry, hComparison⟩⟩, hEntry⟩

/-- Both upper-cut comparisons have represented graphs on the supplied carrier. -/
theorem zfcModel_internalRealUpperCutOrderGraphs (Z : ZFCModel) (reals : Z.1.Carrier) :
    ∃ leGraph ltGraph : Z.1.Carrier,
      (∀ x y, InternalRelation Z.1 leGraph x y ↔ IsInternalRealUpperCutLE Z.1 reals x y) ∧
      (∀ x y, InternalRelation Z.1 ltGraph x y ↔ IsInternalRealUpperCutLT Z.1 reals x y) := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z reals
  let leFormula : MembershipLanguage.Formula (Fin 2) :=
    exOne fun i x => exOne fun j y => pairAt (j x) y (j (i 1)) ⊓
      internalRealUpperCutLEFormula (j (i 0)) (j x) y
  let ltFormula : MembershipLanguage.Formula (Fin 2) :=
    exOne fun i x => exOne fun j y => pairAt (j x) y (j (i 1)) ⊓
      internalRealUpperCutLTFormula (j (i 0)) (j x) y
  have hLeFormula (entry : Z.1.Carrier) : leFormula.Realize (Fin.snoc ![reals] entry) ↔
      ∃ x y : Z.1.Carrier, Z.1.IsKuratowskiPair x y entry ∧
        IsInternalRealUpperCutLE Z.1 reals x y := by
    simp only [leFormula, realize_exOne Z.1, Formula.realize_inf, realize_pairAt Z.1,
      internalRealUpperCutLEFormula_realizes Z.1, Sum.elim_inl, Sum.elim_inr] <;> rfl
  have hLtFormula (entry : Z.1.Carrier) : ltFormula.Realize (Fin.snoc ![reals] entry) ↔
      ∃ x y : Z.1.Carrier, Z.1.IsKuratowskiPair x y entry ∧
        IsInternalRealUpperCutLT Z.1 reals x y := by
    simp only [ltFormula, realize_exOne Z.1, Formula.realize_inf, realize_pairAt Z.1,
      internalRealUpperCutLTFormula_realizes Z.1, Sum.elim_inl, Sum.elim_inr] <;> rfl
  obtain ⟨leGraph, hLeGraph⟩ := separateRealCutOrderGraph Z reals square hSquare leFormula
    (IsInternalRealUpperCutLE Z.1 reals) hLeFormula (fun _ _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨ltGraph, hLtGraph⟩ := separateRealCutOrderGraph Z reals square hSquare ltFormula
    (IsInternalRealUpperCutLT Z.1 reals) hLtFormula (fun _ _ h => ⟨h.1.1, h.1.2.1⟩)
  exact ⟨leGraph, ltGraph, hLeGraph, hLtGraph⟩

/-- A faithful decoding of rational membership identifies reverse inclusion with real order. -/
theorem internalRealUpperCutLE_iff_decoded_le (M : MembershipModel)
    {rationals strictLess reals : M.Carrier}
    (hCarrier : IsInternalRealUpperCutCarrier M rationals strictLess reals)
    (decodeRational : {q : M.Carrier // M.mem q rationals} ≃ ℚ)
    (decodeReal : {cut : M.Carrier // M.mem cut reals} → ℝ)
    (hDecode : ∀ x q, M.mem q.val x.val ↔ decodeReal x ≤ (decodeRational q : ℝ))
    (x y : {cut : M.Carrier // M.mem cut reals}) :
    IsInternalRealUpperCutLE M reals x.val y.val ↔ decodeReal x ≤ decodeReal y := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hyx
    obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hyx
    let qCode := decodeRational.symm q
    have hqCode : decodeRational qCode = q := decodeRational.apply_symm_apply q
    have hyMem : M.mem qCode.val y.val :=
      (hDecode y qCode).mpr (by simpa only [hqCode] using le_of_lt hyq)
    have hxMem := h.2.2 qCode.val hyMem
    have hxq : decodeReal x ≤ (q : ℝ) := by
      simpa only [hqCode] using (hDecode x qCode).mp hxMem
    exact (not_le_of_gt hqx) hxq
  · intro hxy
    refine ⟨x.property, y.property, fun q hq => ?_⟩
    have hqRat : M.mem q rationals := ((hCarrier y.val).mp y.property).1 q hq
    let qCode : {q : M.Carrier // M.mem q rationals} := ⟨q, hqRat⟩
    exact (hDecode x qCode).mpr (hxy.trans ((hDecode y qCode).mp hq))

/-- The same decoding identifies proper reverse inclusion with strict real order. -/
theorem internalRealUpperCutLT_iff_decoded_lt (M : MembershipModel)
    {rationals strictLess reals : M.Carrier}
    (hCarrier : IsInternalRealUpperCutCarrier M rationals strictLess reals)
    (decodeRational : {q : M.Carrier // M.mem q rationals} ≃ ℚ)
    (decodeReal : {cut : M.Carrier // M.mem cut reals} → ℝ)
    (hDecode : ∀ x q, M.mem q.val x.val ↔ decodeReal x ≤ (decodeRational q : ℝ))
    (x y : {cut : M.Carrier // M.mem cut reals}) :
    IsInternalRealUpperCutLT M reals x.val y.val ↔ decodeReal x < decodeReal y := by
  have hForward := internalRealUpperCutLE_iff_decoded_le M hCarrier
    decodeRational decodeReal hDecode x y
  have hReverse := internalRealUpperCutLE_iff_decoded_le M hCarrier
    decodeRational decodeReal hDecode y x
  constructor
  · intro h
    apply lt_of_not_ge
    intro hyx
    exact h.2 (hReverse.mpr hyx).2.2
  · intro h
    refine ⟨hForward.mpr (le_of_lt h), fun hSubset => ?_⟩
    exact (not_le_of_gt h) (hReverse.mp ⟨y.property, x.property, hSubset⟩)

end Papers.DixmierSpectra260926319v2.Certificate
