module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalPairing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalAdditionOrder
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalTriangular
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-! The triangular injection of the represented square of omega into omega in semantic ZF. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective kuratowskiPair_unique)

private noncomputable def zfTriangularSeparationAt {α : Type*} (omega zero upper : α) :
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

private theorem zfTriangularSeparationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero upper : α) :
    (zfTriangularSeparationAt omega zero upper).Realize v ↔
      ∀ lower : M.Carrier, M.mem lower (v upper) →
        ∀ lowerTriangle : M.Carrier,
          IsInternalNaturalTriangular M (v omega) (v zero) lower lowerTriangle →
          ∀ upperTriangle : M.Carrier,
            IsInternalNaturalTriangular M (v omega) (v zero) (v upper) upperTriangle →
            ∀ endpoint : M.Carrier,
              IsInternalNaturalAddition M (v omega) (v zero) lowerTriangle lower endpoint →
              M.mem endpoint upperTriangle := by
  simp only [zfTriangularSeparationAt, realize_allOne M, Formula.realize_imp, realize_memAt M,
    internalNaturalTriangularFormula_realizes M, internalNaturalAdditionFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- The endpoint T(r) + r lies strictly below T(s) for internal naturals r < s. -/
theorem zfModel_internalNaturalTriangular_interval (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero lower upper lowerTriangle upperTriangle endpoint : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hLT : M.mem lower upper)
    (hLower : IsInternalNaturalTriangular M omega zero lower lowerTriangle)
    (hUpper : IsInternalNaturalTriangular M omega zero upper upperTriangle)
    (hEnd : IsInternalNaturalAddition M omega zero lowerTriangle lower endpoint) :
    M.mem endpoint upperTriangle := by
  let formula : MembershipLanguage.Formula (Fin 3) := zfTriangularSeparationAt 0 1 2
  let params : Fin 2 → M.Carrier := ![omega, zero]
  have hAt (s : M.Carrier) : formula.Realize (Fin.snoc params s) ↔
      ∀ r : M.Carrier, M.mem r s →
        ∀ tr : M.Carrier, IsInternalNaturalTriangular M omega zero r tr →
          ∀ ts : M.Carrier, IsInternalNaturalTriangular M omega zero s ts →
            ∀ z : M.Carrier, IsInternalNaturalAddition M omega zero tr r z →
              M.mem z ts :=
    zfTriangularSeparationAt_realizes M (Fin.snoc params s) 0 1 2
  have hBase (e : M.Carrier) (hEmpty : M.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro r hr
    exact (hEmpty r hr).elim
  have hStep (k s : M.Carrier) (hk : M.mem k omega) (hs : M.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro r hr tr hTr ts hTs z hZ
    rcases (hs r).mp hr with hrk | hrk
    · obtain ⟨tk, hTk, _⟩ := zfModel_internalNaturalTriangular_existsUnique M hZF hOmega hZero hk
      have hzTk := (hAt k).mp hPrev r hrk tr hTr tk hTk z hZ
      obtain ⟨cut, hCut, _⟩ :=
        zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero hTk.2.1 hk
      have hTsSucc := zfModel_internalNaturalTriangular_successor M hZF hOmega hZero hs hTk hTs hCut
      have hTkTs : M.mem tk ts := by
        rcases zfModel_internalNaturalAddition_left_eq_or_mem M hZF hOmega hZero hCut with hEq | hMem
        · exact (hTsSucc tk).mpr (Or.inr hEq)
        · exact (hTsSucc tk).mpr (Or.inl hMem)
      have hOrdinal := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hTs.2.1).1
      exact hOrdinal.1 tk hTkTs z hzTk
    · subst r
      have hTsSucc := zfModel_internalNaturalTriangular_successor M hZF hOmega hZero hs hTr hTs hZ
      exact (hTsSucc z).mpr (Or.inr rfl)
  exact (hAt upper).mp
    (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep upper hUpper.1)
    lower hLT lowerTriangle hLower upperTriangle hUpper endpoint hEnd

/-- Two different coordinate sums cannot give the same triangular pairing code. -/
private theorem zfTriangularPairing_distinct_sums (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero a a' s s' t t' code : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hs : M.mem s omega) (ha : a = s ∨ M.mem a s)
    (hLT : M.mem s s')
    (hTri : IsInternalNaturalTriangular M omega zero s t)
    (hTri' : IsInternalNaturalTriangular M omega zero s' t')
    (hCode : IsInternalNaturalAddition M omega zero t a code)
    (hCode' : IsInternalNaturalAddition M omega zero t' a' code) : False := by
  obtain ⟨cut, hCut, hUnique⟩ :=
    zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero hTri.2.1 hs
  have hCodeCut : code = cut ∨ M.mem code cut := by
    rcases ha with hEq | hMem
    · exact Or.inl (hUnique code (hEq ▸ hCode))
    · exact Or.inr (zfModel_internalNaturalAddition_right_strict M hZF hOmega hZero hMem hCode hCut)
  have hCutTri' := zfModel_internalNaturalTriangular_interval M hZF hOmega hZero hLT hTri hTri' hCut
  have hCutCode := zfModel_internalNaturalAddition_left_subset M hZF hOmega hZero hCode' cut hCutTri'
  have hIrrefl := zfModel_internalMem_irrefl M hZF code
  rcases hCodeCut with hEq | hMem
  · exact hIrrefl (hEq.symm ▸ hCutCode)
  · have hOrd := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hCode.2.2.1).1
    exact hIrrefl (hOrd.1 cut hCutCode code hMem)

/-- Replacement represents the triangular injection on the model's ordered pairs of naturals. -/
theorem zfModel_internalNaturalPairInjection (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero product : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hProduct : ∀ p : M.Carrier, M.mem p product ↔
      ∃ i j : M.Carrier, M.mem i omega ∧ M.mem j omega ∧ M.IsKuratowskiPair i j p) :
    ∃ graph : M.Carrier, IsInternalInjection M product omega graph ∧
      ∀ pair code, InternalFunctionValue M graph pair code ↔
        M.mem pair product ∧ IsInternalNaturalPairCode M omega zero pair code := by
  let formula : MembershipLanguage.Formula (Fin 4) := naturalPairCodeAt 0 1 2 3
  let params : Fin 2 → M.Carrier := ![omega, zero]
  have hRealizes (p code : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params p) code) ↔
        IsInternalNaturalPairCode M omega zero p code :=
    naturalPairCodeAt_realizes M (Fin.snoc (Fin.snoc params p) code) 0 1 2 3
  have hTotal (p : M.Carrier) (hp : M.mem p product) :
      ∃! code, IsInternalNaturalPairCode M omega zero p code := by
    obtain ⟨a, b, ha, hb, hPair⟩ := (hProduct p).mp hp
    obtain ⟨s, hSum, hSumUnique⟩ := zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero ha hb
    obtain ⟨t, hTri, hTriUnique⟩ :=
      zfModel_internalNaturalTriangular_existsUnique M hZF hOmega hZero hSum.2.2.1
    obtain ⟨code, hCode, hCodeUnique⟩ :=
      zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero hTri.2.1 ha
    refine ⟨code, ⟨a, b, hPair, s, hSum, t, hTri, hCode⟩, ?_⟩
    rintro code' ⟨a', b', hPair', s', hSum', t', hTri', hCode'⟩
    obtain ⟨hA, hB⟩ := kuratowskiPair_injective M hZF hPair' hPair
    subst a'
    subst b'
    have hs : s' = s := hSumUnique s' hSum'
    subst s'
    have ht : t' = t := hTriUnique t' hTri'
    subst t'
    exact hCodeUnique code' hCode'
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_graphOfRealizedFunction M hZF product formula params
    (IsInternalNaturalPairCode M omega zero) hRealizes hTotal
  refine ⟨graph, ⟨hGraph, ?_, ?_⟩, hValue⟩
  · intro p code h
    obtain ⟨_, _, _, _, _, _, _, _, hCode⟩ := (hValue p code).mp h
    exact hCode.2.2.1
  · intro p p' code h h'
    obtain ⟨_, a, b, hPair, s, hSum, t, hTri, hCode⟩ := (hValue p code).mp h
    obtain ⟨_, a', b', hPair', s', hSum', t', hTri', hCode'⟩ := (hValue p' code).mp h'
    have hOrd := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hSum.2.2.1).1
    have hOrd' := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hSum'.2.2.1).1
    rcases zfModel_membershipOrdinal_compare M hZF hOrd hOrd' with hEq | hLT | hGT
    · subst s'
      obtain ⟨v, _, hUnique⟩ :=
        zfModel_internalNaturalTriangular_existsUnique M hZF hOmega hZero hSum.2.2.1
      have ht : t' = t := (hUnique t' hTri').trans (hUnique t hTri).symm
      subst t'
      have ha : a' = a :=
        zfModel_internalNaturalAddition_right_injective M hZF hOmega hZero hCode' hCode
      subst a'
      have hb : b' = b :=
        zfModel_internalNaturalAddition_right_injective M hZF hOmega hZero hSum' hSum
      subst b'
      exact kuratowskiPair_unique M hZF hPair hPair'
    · exact (zfTriangularPairing_distinct_sums M hZF hOmega hZero hSum.2.2.1
        (zfModel_internalNaturalAddition_left_eq_or_mem M hZF hOmega hZero hSum)
        hLT hTri hTri' hCode hCode').elim
    · exact (zfTriangularPairing_distinct_sums M hZF hOmega hZero hSum'.2.2.1
        (zfModel_internalNaturalAddition_left_eq_or_mem M hZF hOmega hZero hSum')
        hGT hTri' hTri hCode' hCode).elim



end Papers.DixmierSpectra260926319v2.Certificate
