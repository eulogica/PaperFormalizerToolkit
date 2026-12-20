module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplication
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAdditionOrder

/-!
# Order and cancellation of internal natural multiplication

For a fixed nonzero left factor, multiplication preserves and reflects
membership of right factors. The induction is over the represented naturals
and uses a formula with the fixed left factor as a parameter.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private theorem mulCancel_zero_mem_of_ne_zero (Z : ZFCModel)
    {omega zero n : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hn : Z.1.mem n omega) (hNe : n ≠ zero) : Z.1.mem zero n := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heEq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hZeroOmega : Z.1.mem zero omega := heEq ▸ heOmega
  rcases zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hZeroOmega).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).1 with hEq | hMem | hImpossible
  · exact (hNe hEq.symm).elim
  · exact hMem
  · exact (hZero n hImpossible).elim

private noncomputable def multiplicationRightStrictAt {α : Type*}
    (omega zero left later : α) : MembershipLanguage.Formula α :=
  allOne fun i earlier => (memAt earlier (i later)).imp
    (allOne fun j earlierProduct =>
      (internalNaturalMultiplicationFormula (j (i omega)) (j (i zero)) (j (i left))
        (j earlier) earlierProduct).imp
        (allOne fun k laterProduct =>
          (internalNaturalMultiplicationFormula (k (j (i omega))) (k (j (i zero)))
            (k (j (i left))) (k (j (i later))) laterProduct).imp
            (memAt (k earlierProduct) laterProduct)))

private theorem realize_multiplicationRightStrictAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left later : α) :
    (multiplicationRightStrictAt omega zero left later).Realize v ↔
      ∀ b : M.Carrier, M.mem b (v later) →
        ∀ x : M.Carrier, IsInternalNaturalMultiplication M (v omega) (v zero) (v left) b x →
          ∀ y : M.Carrier,
            IsInternalNaturalMultiplication M (v omega) (v zero) (v left) (v later) y →
              M.mem x y := by
  simp only [multiplicationRightStrictAt, realize_allOne M, Formula.realize_imp,
    internalNaturalMultiplicationFormula_realizes M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

/-- Multiplication with a fixed nonzero left factor strictly preserves membership. -/
theorem zfcModel_internalNaturalMultiplication_right_strict (Z : ZFCModel)
    {omega zero left b c x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeftNe : left ≠ zero) (hBC : Z.1.mem b c)
    (hB : IsInternalNaturalMultiplication Z.1 omega zero left b x)
    (hC : IsInternalNaturalMultiplication Z.1 omega zero left c y) :
    Z.1.mem x y := by
  let formula : MembershipLanguage.Formula (Fin 4) := multiplicationRightStrictAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, left]
  have hPositive : Z.1.mem zero left :=
    mulCancel_zero_mem_of_ne_zero Z hOmega hZero hB.1 hLeftNe
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ i : Z.1.Carrier, Z.1.mem i k →
        ∀ p : Z.1.Carrier, IsInternalNaturalMultiplication Z.1 omega zero left i p →
          ∀ q : Z.1.Carrier, IsInternalNaturalMultiplication Z.1 omega zero left k q →
            Z.1.mem p q :=
    realize_multiplicationRightStrictAt Z.1 (Fin.snoc params k) 0 1 2 3
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro i hi
    exact (hEmpty i hi).elim
  have hStep (k s : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro i hi p hP q hQ
    obtain ⟨prev, hPrevMul, hUnique⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hQ.1 hk
    have hNextSum :=
      (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPrevMul hs).mp hQ
    have hZeroSum : IsInternalNaturalAddition Z.1 omega zero prev zero prev :=
      (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hPrevMul.2.2.1).mpr rfl
    have hPrevMem : Z.1.mem prev q :=
      zfcModel_internalNaturalAddition_right_strict Z hOmega hZero hPositive hZeroSum hNextSum
    rcases (hs i).mp hi with hiK | hEq
    · have hPMem : Z.1.mem p prev := (hAt k).mp hPrev i hiK p hP prev hPrevMul
      have hTrans := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hQ.2.2.1).1.1
      exact hTrans prev hPrevMem p hPMem
    · subst i
      exact (hUnique p hP).symm ▸ hPrevMem
  exact (hAt c).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hC.2.1) b hBC x hB y hC

/-- With a fixed nonzero left factor, equal products have equal right factors. -/
theorem zfcModel_internalNaturalMultiplication_right_injective (Z : ZFCModel)
    {omega zero left b c result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeftNe : left ≠ zero)
    (hB : IsInternalNaturalMultiplication Z.1 omega zero left b result)
    (hC : IsInternalNaturalMultiplication Z.1 omega zero left c result) :
    b = c := by
  rcases zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hB.2.1).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hC.2.1).1 with hEq | hBC | hCB
  · exact hEq
  · exact (zfcModel_internalMem_irrefl Z result
      (zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hLeftNe hBC hB hC)).elim
  · exact (zfcModel_internalMem_irrefl Z result
      (zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hLeftNe hCB hC hB)).elim

/-- A nonzero fixed left factor also reflects membership between represented products. -/
theorem zfcModel_internalNaturalMultiplication_right_strict_iff (Z : ZFCModel)
    {omega zero left b c x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeftNe : left ≠ zero)
    (hB : IsInternalNaturalMultiplication Z.1 omega zero left b x)
    (hC : IsInternalNaturalMultiplication Z.1 omega zero left c y) :
    Z.1.mem x y ↔ Z.1.mem b c := by
  refine ⟨?_, fun hBC =>
    zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hLeftNe hBC hB hC⟩
  intro hXY
  rcases zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hB.2.1).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hC.2.1).1 with hEq | hBC | hCB
  · subst c
    obtain ⟨value, _, hUnique⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hB.1 hB.2.1
    have hResultEq : x = y := (hUnique x hB).trans (hUnique y hC).symm
    subst x
    exact (zfcModel_internalMem_irrefl Z y hXY).elim
  · exact hBC
  · have hYX : Z.1.mem y x :=
      zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hLeftNe hCB hC hB
    have hTrans := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hB.2.2.1).1.1
    exact (zfcModel_internalMem_irrefl Z x (hTrans y hYX x hXY)).elim

/-- The product of two nonzero represented naturals is nonzero. -/
theorem zfcModel_internalNaturalMultiplication_ne_zero (Z : ZFCModel)
    {omega zero left right result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeftNe : left ≠ zero) (hRightNe : right ≠ zero)
    (hMul : IsInternalNaturalMultiplication Z.1 omega zero left right result) :
    result ≠ zero := by
  have hPositiveRight : Z.1.mem zero right :=
    mulCancel_zero_mem_of_ne_zero Z hOmega hZero hMul.2.1 hRightNe
  have hZeroMul : IsInternalNaturalMultiplication Z.1 omega zero left zero zero :=
    (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hMul.1).mpr rfl
  have hPositiveResult : Z.1.mem zero result :=
    zfcModel_internalNaturalMultiplication_right_strict Z hOmega hZero hLeftNe hPositiveRight
      hZeroMul hMul
  intro hEq
  exact hZero zero (hEq ▸ hPositiveResult)

end Papers.DixmierSpectra260926319v2.Certificate
