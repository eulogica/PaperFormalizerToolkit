module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAddition
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaOrdinal

/-!
# Order of addition on internal natural numbers

Induction on the right summand compares the represented values of addition.
The predecessor of a successor sum belongs to that sum. Its members also
belong to the sum by the transitivity of represented natural numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private noncomputable def leftBelowSumAt {α : Type*} (omega zero left right : α) :
    MembershipLanguage.Formula α :=
  allOne fun i result =>
    (internalNaturalAdditionFormula (i omega) (i zero) (i left) (i right) result).imp
      ((Term.var (i left)).equal (Term.var result) ⊔ memAt (i left) result)

private theorem realize_leftBelowSumAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left right : α) :
    (leftBelowSumAt omega zero left right).Realize v ↔
      ∀ result : M.Carrier, IsInternalNaturalAddition M (v omega) (v zero) (v left)
        (v right) result → v left = result ∨ M.mem (v left) result := by
  simp only [leftBelowSumAt, realize_allOne M, Formula.realize_imp,
    internalNaturalAdditionFormula_realizes M, Formula.realize_sup, Formula.realize_equal,
    Term.realize_var, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

/-- The left summand equals or belongs to the sum. -/
theorem zfcModel_internalNaturalAddition_left_eq_or_mem (Z : ZFCModel)
    {omega zero left right result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition Z.1 omega zero left right result) :
    left = result ∨ Z.1.mem left result := by
  let formula : MembershipLanguage.Formula (Fin 4) := leftBelowSumAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, left]
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ r : Z.1.Carrier, IsInternalNaturalAddition Z.1 omega zero left k r →
        left = r ∨ Z.1.mem left r :=
    realize_leftBelowSumAt Z.1 (Fin.snoc params k) 0 1 2 3
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (hEmpty x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    apply (hAt zero).mpr
    intro r hSum
    have hr := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hSum.1).mp hSum
    exact Or.inl hr.symm
  have hStep (k s : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro r hSum
    obtain ⟨prev, hPrevSum, _⟩ :=
      zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hSum.1 hk
    have hNext := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPrevSum hs).mp hSum
    rcases (hAt k).mp hPrev prev hPrevSum with hEq | hMem
    · exact Or.inr ((hNext left).mpr (Or.inr hEq))
    · exact Or.inr ((hNext left).mpr (Or.inl hMem))
  exact (hAt right).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hAdd.2.1)
    result hAdd

/-- Every member of the left summand belongs to the sum. -/
theorem zfcModel_internalNaturalAddition_left_subset (Z : ZFCModel)
    {omega zero left right result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition Z.1 omega zero left right result) :
    InternalSubset Z.1 left result := by
  intro x hx
  rcases zfcModel_internalNaturalAddition_left_eq_or_mem Z hOmega hZero hAdd with hEq | hMem
  · exact hEq ▸ hx
  · exact (zfcModel_internalOmega_member_ordinal_subset Z hOmega hAdd.2.2.1).1.1 left hMem x hx

private noncomputable def additionRightStrictAt {α : Type*} (omega zero left later : α) :
    MembershipLanguage.Formula α :=
  allOne fun i earlier => (memAt earlier (i later)).imp
    (allOne fun j earlierSum =>
      (internalNaturalAdditionFormula (j (i omega)) (j (i zero)) (j (i left))
        (j earlier) earlierSum).imp
        (allOne fun k laterSum =>
          (internalNaturalAdditionFormula (k (j (i omega))) (k (j (i zero)))
            (k (j (i left))) (k (j (i later))) laterSum).imp (memAt (k earlierSum) laterSum)))

private theorem realize_additionRightStrictAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left later : α) :
    (additionRightStrictAt omega zero left later).Realize v ↔
      ∀ b : M.Carrier, M.mem b (v later) →
        ∀ x : M.Carrier, IsInternalNaturalAddition M (v omega) (v zero) (v left) b x →
          ∀ y : M.Carrier, IsInternalNaturalAddition M (v omega) (v zero) (v left) (v later) y →
            M.mem x y := by
  simp only [additionRightStrictAt, realize_allOne M, Formula.realize_imp,
    internalNaturalAdditionFormula_realizes M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

/-- With the left summand fixed, addition strictly preserves internal membership. -/
theorem zfcModel_internalNaturalAddition_right_strict (Z : ZFCModel)
    {omega zero left b c x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hBC : Z.1.mem b c)
    (hB : IsInternalNaturalAddition Z.1 omega zero left b x)
    (hC : IsInternalNaturalAddition Z.1 omega zero left c y) :
    Z.1.mem x y := by
  let formula : MembershipLanguage.Formula (Fin 4) := additionRightStrictAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, left]
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ i : Z.1.Carrier, Z.1.mem i k →
        ∀ p : Z.1.Carrier, IsInternalNaturalAddition Z.1 omega zero left i p →
          ∀ q : Z.1.Carrier, IsInternalNaturalAddition Z.1 omega zero left k q →
            Z.1.mem p q :=
    realize_additionRightStrictAt Z.1 (Fin.snoc params k) 0 1 2 3
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro i hi
    exact (hEmpty i hi).elim
  have hStep (k s : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro i hi p hP q hQ
    obtain ⟨prev, hPrevSum, hUnique⟩ :=
      zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hQ.1 hk
    have hNext := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPrevSum hs).mp hQ
    have hPrevMem : Z.1.mem prev q := (hNext prev).mpr (Or.inr rfl)
    rcases (hs i).mp hi with hiK | hEq
    · have hPMem : Z.1.mem p prev := (hAt k).mp hPrev i hiK p hP prev hPrevSum
      have hTrans := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hQ.2.2.1).1.1
      exact hTrans prev hPrevMem p hPMem
    · subst i
      exact (hUnique p hP).symm ▸ hPrevMem
  exact (hAt c).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hC.2.1) b hBC x hB y hC

/-- With the left summand fixed, equal sums have equal right summands. -/
theorem zfcModel_internalNaturalAddition_right_injective (Z : ZFCModel)
    {omega zero left b c result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hB : IsInternalNaturalAddition Z.1 omega zero left b result)
    (hC : IsInternalNaturalAddition Z.1 omega zero left c result) :
    b = c := by
  rcases zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hB.2.1).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hC.2.1).1 with hEq | hBC | hCB
  · exact hEq
  · exact (zfcModel_internalMem_irrefl Z result
      (zfcModel_internalNaturalAddition_right_strict Z hOmega hZero hBC hB hC)).elim
  · exact (zfcModel_internalMem_irrefl Z result
      (zfcModel_internalNaturalAddition_right_strict Z hOmega hZero hCB hC hB)).elim

end Papers.DixmierSpectra260926319v2.Certificate
