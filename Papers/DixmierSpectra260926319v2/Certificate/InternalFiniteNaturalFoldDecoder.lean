module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteNaturalFoldInversion

/-!
# Decoding finite natural folds

Two represented sequences of a common length agree through any index
at which their folds agree, provided the index is at most their length.
The induction keeps both whole fold graphs as parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_unique)

private noncomputable def agreeThroughAt {α : Type*}
    (length source other left right index : α) : MembershipLanguage.Formula α :=
  (((Term.var index).equal (Term.var length)) ⊔ memAt index length).imp
    (allOne fun liftCode code =>
      (valueAt (liftCode left) (liftCode index) code ⊓
        valueAt (liftCode right) (liftCode index) code).imp
        (allOne fun liftPosition position =>
          (memAt position (liftPosition (liftCode index))).imp
            (allOne fun liftValue value =>
              (valueAt (liftValue (liftPosition (liftCode source))) (liftValue position) value).imp
                (valueAt (liftValue (liftPosition (liftCode other))) (liftValue position) value))))

private theorem realize_agreeThroughAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (length source other left right index : α) :
    (agreeThroughAt length source other left right index).Realize v ↔
      (v index = v length ∨ M.mem (v index) (v length)) →
        ∀ code : M.Carrier,
          InternalFunctionValue M (v left) (v index) code ∧
            InternalFunctionValue M (v right) (v index) code →
          ∀ position : M.Carrier, M.mem position (v index) →
            ∀ value : M.Carrier, InternalFunctionValue M (v source) position value →
              InternalFunctionValue M (v other) position value := by
  simp only [agreeThroughAt, Formula.realize_imp, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_equal, Term.realize_var, realize_memAt M, realize_allOne M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- Equal final fold values determine internal sequences of the same length. -/
theorem zfcModel_internalFiniteNaturalFold_decode (Z : ZFCModel)
    {omega zero n source other left right code : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hn : Z.1.mem n omega)
    (hSource : IsInternalSequenceIn Z.1 n omega source)
    (hOther : IsInternalSequenceIn Z.1 n omega other)
    (hLeft : IsInternalOmegaRecursionGraph Z.1 internalFiniteNaturalFoldStepFormula
      ![omega, zero, source] omega omega zero zero left)
    (hRight : IsInternalOmegaRecursionGraph Z.1 internalFiniteNaturalFoldStepFormula
      ![omega, zero, other] omega omega zero zero right)
    (hLeftCode : InternalFunctionValue Z.1 left n code)
    (hRightCode : InternalFunctionValue Z.1 right n code) : source = other := by
  let formula : MembershipLanguage.Formula (Fin 6) := agreeThroughAt 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![n, source, other, left, right]
  have hAt (i : Z.1.Carrier) : formula.Realize (Fin.snoc params i) ↔
      (i = n ∨ Z.1.mem i n) →
        ∀ c : Z.1.Carrier, InternalFunctionValue Z.1 left i c ∧
          InternalFunctionValue Z.1 right i c →
          ∀ k : Z.1.Carrier, Z.1.mem k i →
            ∀ a : Z.1.Carrier, InternalFunctionValue Z.1 source k a →
              InternalFunctionValue Z.1 other k a :=
    realize_agreeThroughAt Z.1 (Fin.snoc params i) 0 1 2 3 4 5
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro _ _ _ k hk
    exact (he k hk).elim
  have hStep (i j : Z.1.Carrier) (hi : Z.1.mem i omega) (hij : Z.1.IsSuccessor i j)
      (hPrev : formula.Realize (Fin.snoc params i)) : formula.Realize (Fin.snoc params j) := by
    apply (hAt j).mpr
    intro hBound c hc k hk a ha
    have hiJ : Z.1.mem i j := (hij i).mpr (Or.inr rfl)
    have hin : Z.1.mem i n := by
      rcases hBound with hEq | hjn
      · exact hEq ▸ hiJ
      · exact (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).1.1 j hjn i hiJ
    obtain ⟨l, lp, hlp, hlPair⟩ := hLeft.1.1.2.1 i hi
    obtain ⟨r, rp, hrp, hrPair⟩ := hRight.1.1.2.1 i hi
    have hl : InternalFunctionValue Z.1 left i l := ⟨lp, hlp, hlPair⟩
    have hr : InternalFunctionValue Z.1 right i r := ⟨rp, hrp, hrPair⟩
    have hLeftStep := (internalFiniteNaturalFoldStepFormula_realizes Z.1 omega zero source i l c).mp
      (hLeft.2.2 i j l c hi hij hl hc.1)
    have hRightStep := (internalFiniteNaturalFoldStepFormula_realizes Z.1 omega zero other i r c).mp
      (hRight.2.2 i j r c hi hij hr hc.2)
    obtain ⟨x, xp, hxp, hxPair⟩ := hSource.1.2.1 i hin
    obtain ⟨y, yp, hyp, hyPair⟩ := hOther.1.2.1 i hin
    have hx : InternalFunctionValue Z.1 source i x := ⟨xp, hxp, hxPair⟩
    have hy : InternalFunctionValue Z.1 other i y := ⟨yp, hyp, hyPair⟩
    obtain ⟨hState, hRead⟩ := zfcModel_internalFiniteNaturalFoldStep_injective_of_reads Z
      hOmega hZero hSource hOther (hLeft.1.2 i l hl) (hRight.1.2 i r hr) hx hy
      hLeftStep hRightStep
    rcases (hij k).mp hk with hki | hki
    · exact (hAt i).mp hPrev (Or.inr hin) l ⟨hl, hState.symm ▸ hr⟩ k hki a ha
    · subst k
      have hValue : a = x := graphValue_unique Z.1 hSource.1 ha hx
      exact (hValue.trans hRead).symm ▸ hy
  have hAgreement := (hAt n).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep n hn)
    (Or.inl rfl) code ⟨hLeftCode, hRightCode⟩
  apply Z.2.extensionality source other
  intro p
  constructor
  · intro hp
    obtain ⟨i, a, hi, hPair⟩ := hSource.1.1 p hp
    obtain ⟨q, hq, hqPair⟩ := hAgreement i hi a ⟨p, hp, hPair⟩
    exact (zfcModel_kuratowskiPair_unique Z hPair hqPair).symm ▸ hq
  · intro hp
    obtain ⟨i, a, hi, hPair⟩ := hOther.1.1 p hp
    obtain ⟨b, q, hq, hqPair⟩ := hSource.1.2.1 i hi
    have ha : InternalFunctionValue Z.1 other i a := ⟨p, hp, hPair⟩
    have hb := hAgreement i hi b ⟨q, hq, hqPair⟩
    have hEq : a = b := graphValue_unique Z.1 hOther.1 ha hb
    subst b
    exact (zfcModel_kuratowskiPair_unique Z hPair hqPair).symm ▸ hq

end Papers.DixmierSpectra260926319v2.Certificate
