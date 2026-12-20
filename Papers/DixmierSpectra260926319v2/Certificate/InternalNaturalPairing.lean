module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAdditionOrder
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalIndexFamilies
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalTriangular

/-!
# Pairing on the model's natural numbers

A pair with coordinate sum s is assigned T(s) plus its first coordinate,
where T is the represented triangular recursion. The intervals belonging
to distinct sums are disjoint, and right cancellation recovers the
coordinates within each interval. Replacement collects the coding graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_injective zfcModel_kuratowskiPair_unique)

private noncomputable def triangularSeparationAt {α : Type*} (omega zero upper : α) :
    MembershipLanguage.Formula α :=
  allOne fun i lower => (memAt lower (i upper)).imp
    (allOne fun j lowerTriangle =>
      (internalNaturalTriangularFormula (j (i omega)) (j (i zero)) (j lower) lowerTriangle).imp
        (allOne fun k upperTriangle =>
          (internalNaturalTriangularFormula (k (j (i omega))) (k (j (i zero)))
            (k (j (i upper))) upperTriangle).imp
            (allOne fun l endpoint =>
              (internalNaturalAdditionFormula (l (k (j (i omega)))) (l (k (j (i zero))))
                (l (k lowerTriangle)) (l (k (j lower))) endpoint).imp
                (memAt endpoint (l upperTriangle)))))

private theorem triangularSeparationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero upper : α) :
    (triangularSeparationAt omega zero upper).Realize v ↔
      ∀ lower : M.Carrier, M.mem lower (v upper) →
        ∀ lowerTriangle : M.Carrier,
          IsInternalNaturalTriangular M (v omega) (v zero) lower lowerTriangle →
          ∀ upperTriangle : M.Carrier,
            IsInternalNaturalTriangular M (v omega) (v zero) (v upper) upperTriangle →
            ∀ endpoint : M.Carrier,
              IsInternalNaturalAddition M (v omega) (v zero) lowerTriangle lower endpoint →
              M.mem endpoint upperTriangle := by
  simp only [triangularSeparationAt, realize_allOne M, Formula.realize_imp, realize_memAt M,
    internalNaturalTriangularFormula_realizes M, internalNaturalAdditionFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- The endpoint T(r) + r lies strictly below T(s) for internal naturals r < s. -/
theorem zfcModel_internalNaturalTriangular_interval (Z : ZFCModel)
    {omega zero lower upper lowerTriangle upperTriangle endpoint : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLT : Z.1.mem lower upper)
    (hLower : IsInternalNaturalTriangular Z.1 omega zero lower lowerTriangle)
    (hUpper : IsInternalNaturalTriangular Z.1 omega zero upper upperTriangle)
    (hEnd : IsInternalNaturalAddition Z.1 omega zero lowerTriangle lower endpoint) :
    Z.1.mem endpoint upperTriangle := by
  let formula : MembershipLanguage.Formula (Fin 3) := triangularSeparationAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  have hAt (s : Z.1.Carrier) : formula.Realize (Fin.snoc params s) ↔
      ∀ r : Z.1.Carrier, Z.1.mem r s →
        ∀ tr : Z.1.Carrier, IsInternalNaturalTriangular Z.1 omega zero r tr →
          ∀ ts : Z.1.Carrier, IsInternalNaturalTriangular Z.1 omega zero s ts →
            ∀ z : Z.1.Carrier, IsInternalNaturalAddition Z.1 omega zero tr r z →
              Z.1.mem z ts :=
    triangularSeparationAt_realizes Z.1 (Fin.snoc params s) 0 1 2
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro r hr
    exact (hEmpty r hr).elim
  have hStep (k s : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro r hr tr hTr ts hTs z hZ
    rcases (hs r).mp hr with hrk | hrk
    · obtain ⟨tk, hTk, _⟩ := zfcModel_internalNaturalTriangular_existsUnique Z hOmega hZero hk
      have hzTk := (hAt k).mp hPrev r hrk tr hTr tk hTk z hZ
      obtain ⟨cut, hCut, _⟩ :=
        zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hTk.2.1 hk
      have hTsSucc := zfcModel_internalNaturalTriangular_successor Z hOmega hZero hs hTk hTs hCut
      have hTkTs : Z.1.mem tk ts := by
        rcases zfcModel_internalNaturalAddition_left_eq_or_mem Z hOmega hZero hCut with hEq | hMem
        · exact (hTsSucc tk).mpr (Or.inr hEq)
        · exact (hTsSucc tk).mpr (Or.inl hMem)
      have hOrdinal := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hTs.2.1).1
      exact hOrdinal.1 tk hTkTs z hzTk
    · subst r
      have hTsSucc := zfcModel_internalNaturalTriangular_successor Z hOmega hZero hs hTr hTs hZ
      exact (hTsSucc z).mpr (Or.inr rfl)
  exact (hAt upper).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep upper hUpper.1)
    lower hLT lowerTriangle hLower upperTriangle hUpper endpoint hEnd

/-- Two different coordinate sums cannot give the same triangular pairing code. -/
private theorem triangularPairing_distinct_sums (Z : ZFCModel)
    {omega zero a a' s s' t t' code : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hs : Z.1.mem s omega) (ha : a = s ∨ Z.1.mem a s)
    (hLT : Z.1.mem s s')
    (hTri : IsInternalNaturalTriangular Z.1 omega zero s t)
    (hTri' : IsInternalNaturalTriangular Z.1 omega zero s' t')
    (hCode : IsInternalNaturalAddition Z.1 omega zero t a code)
    (hCode' : IsInternalNaturalAddition Z.1 omega zero t' a' code) : False := by
  obtain ⟨cut, hCut, hUnique⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hTri.2.1 hs
  have hCodeCut : code = cut ∨ Z.1.mem code cut := by
    rcases ha with hEq | hMem
    · exact Or.inl (hUnique code (hEq ▸ hCode))
    · exact Or.inr (zfcModel_internalNaturalAddition_right_strict Z hOmega hZero hMem hCode hCut)
  have hCutTri' := zfcModel_internalNaturalTriangular_interval Z hOmega hZero hLT hTri hTri' hCut
  have hCutCode := zfcModel_internalNaturalAddition_left_subset Z hOmega hZero hCode' cut hCutTri'
  have hIrrefl := zfcModel_internalMem_irrefl Z code
  rcases hCodeCut with hEq | hMem
  · exact hIrrefl (hEq.symm ▸ hCutCode)
  · have hOrd := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hCode.2.2.1).1
    exact hIrrefl (hOrd.1 cut hCutCode code hMem)

/-- The triangular code of a represented ordered pair of model naturals. -/
def IsInternalNaturalPairCode (M : MembershipModel)
    (omega zero pair code : M.Carrier) : Prop :=
  ∃ a b : M.Carrier, M.IsKuratowskiPair a b pair ∧
    ∃ s : M.Carrier, IsInternalNaturalAddition M omega zero a b s ∧
      ∃ t : M.Carrier, IsInternalNaturalTriangular M omega zero s t ∧
        IsInternalNaturalAddition M omega zero t a code

@[no_expose] noncomputable def naturalPairCodeAt {α : Type*} (omega zero pair code : α) :
    MembershipLanguage.Formula α :=
  exOne fun i a => exOne fun j b =>
    pairAt (j a) b (j (i pair)) ⊓
      exOne fun k s =>
        internalNaturalAdditionFormula (k (j (i omega))) (k (j (i zero))) (k (j a)) (k b) s ⊓
        exOne fun l t =>
          internalNaturalTriangularFormula (l (k (j (i omega)))) (l (k (j (i zero)))) (l s) t ⊓
          internalNaturalAdditionFormula (l (k (j (i omega)))) (l (k (j (i zero))))
            t (l (k (j a))) (l (k (j (i code))))

theorem naturalPairCodeAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero pair code : α) :
    (naturalPairCodeAt omega zero pair code).Realize v ↔
      IsInternalNaturalPairCode M (v omega) (v zero) (v pair) (v code) := by
  simp only [naturalPairCodeAt, IsInternalNaturalPairCode, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, internalNaturalAdditionFormula_realizes M,
    internalNaturalTriangularFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- Replacement represents the triangular injection on the model's ordered pairs of naturals. -/
theorem zfcModel_internalNaturalPairInjection (Z : ZFCModel)
    {omega zero product : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ i j : Z.1.Carrier, Z.1.mem i omega ∧ Z.1.mem j omega ∧ Z.1.IsKuratowskiPair i j p) :
    ∃ graph : Z.1.Carrier, IsInternalInjection Z.1 product omega graph ∧
      ∀ pair code, InternalFunctionValue Z.1 graph pair code ↔
        Z.1.mem pair product ∧ IsInternalNaturalPairCode Z.1 omega zero pair code := by
  let formula : MembershipLanguage.Formula (Fin 4) := naturalPairCodeAt 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  have hRealizes (p code : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params p) code) ↔
        IsInternalNaturalPairCode Z.1 omega zero p code :=
    naturalPairCodeAt_realizes Z.1 (Fin.snoc (Fin.snoc params p) code) 0 1 2 3
  have hTotal (p : Z.1.Carrier) (hp : Z.1.mem p product) :
      ∃! code, IsInternalNaturalPairCode Z.1 omega zero p code := by
    obtain ⟨a, b, ha, hb, hPair⟩ := (hProduct p).mp hp
    obtain ⟨s, hSum, hSumUnique⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero ha hb
    obtain ⟨t, hTri, hTriUnique⟩ :=
      zfcModel_internalNaturalTriangular_existsUnique Z hOmega hZero hSum.2.2.1
    obtain ⟨code, hCode, hCodeUnique⟩ :=
      zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hTri.2.1 ha
    refine ⟨code, ⟨a, b, hPair, s, hSum, t, hTri, hCode⟩, ?_⟩
    rintro code' ⟨a', b', hPair', s', hSum', t', hTri', hCode'⟩
    obtain ⟨hA, hB⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
    subst a'
    subst b'
    have hs : s' = s := hSumUnique s' hSum'
    subst s'
    have ht : t' = t := hTriUnique t' hTri'
    subst t'
    exact hCodeUnique code' hCode'
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z product formula params
    (IsInternalNaturalPairCode Z.1 omega zero) hRealizes hTotal
  refine ⟨graph, ⟨hGraph, ?_, ?_⟩, hValue⟩
  · intro p code h
    obtain ⟨_, _, _, _, _, _, _, _, hCode⟩ := (hValue p code).mp h
    exact hCode.2.2.1
  · intro p p' code h h'
    obtain ⟨_, a, b, hPair, s, hSum, t, hTri, hCode⟩ := (hValue p code).mp h
    obtain ⟨_, a', b', hPair', s', hSum', t', hTri', hCode'⟩ := (hValue p' code).mp h'
    have hOrd := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hSum.2.2.1).1
    have hOrd' := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hSum'.2.2.1).1
    rcases zfcModel_membershipOrdinal_compare Z hOrd hOrd' with hEq | hLT | hGT
    · subst s'
      obtain ⟨v, _, hUnique⟩ :=
        zfcModel_internalNaturalTriangular_existsUnique Z hOmega hZero hSum.2.2.1
      have ht : t' = t := (hUnique t' hTri').trans (hUnique t hTri).symm
      subst t'
      have ha : a' = a :=
        zfcModel_internalNaturalAddition_right_injective Z hOmega hZero hCode' hCode
      subst a'
      have hb : b' = b :=
        zfcModel_internalNaturalAddition_right_injective Z hOmega hZero hSum' hSum
      subst b'
      exact zfcModel_kuratowskiPair_unique Z hPair hPair'
    · exact (triangularPairing_distinct_sums Z hOmega hZero hSum.2.2.1
        (zfcModel_internalNaturalAddition_left_eq_or_mem Z hOmega hZero hSum)
        hLT hTri hTri' hCode hCode').elim
    · exact (triangularPairing_distinct_sums Z hOmega hZero hSum'.2.2.1
        (zfcModel_internalNaturalAddition_left_eq_or_mem Z hOmega hZero hSum')
        hGT hTri' hTri hCode' hCode).elim

/-- The model contains an enumeration of all its ordered pairs of naturals. -/
theorem zfcModel_internalNaturalPairEnumeration (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) :
    ∃ enumeration : Z.1.Carrier, IsInternalNaturalPairEnumeration Z.1 omega enumeration := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct Z omega
  obtain ⟨injection, hInj, _⟩ := zfcModel_internalNaturalPairInjection Z hOmega hZero hProduct
  exact zfcModel_internalNaturalPairEnumeration_of_injection Z hOmega hProduct hInj

end Papers.DixmierSpectra260926319v2.Certificate
