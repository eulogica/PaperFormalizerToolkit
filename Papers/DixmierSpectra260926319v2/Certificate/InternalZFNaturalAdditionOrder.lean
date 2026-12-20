module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalAddition
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaOrdinal

/-!
# Order of addition on internal natural numbers in semantic ZF

Induction on the right summand compares the represented values of addition.
The predecessor of a successor sum belongs to that sum. Its members also
belong to the sum by the transitivity of represented natural numbers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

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
theorem zfModel_internalNaturalAddition_left_eq_or_mem (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left right result : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition M omega zero left right result) :
    left = result ∨ M.mem left result := by
  let formula : MembershipLanguage.Formula (Fin 4) := leftBelowSumAt 0 1 2 3
  let params : Fin 3 → M.Carrier := ![omega, zero, left]
  have hAt (k : M.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ r : M.Carrier, IsInternalNaturalAddition M omega zero left k r →
        left = r ∨ M.mem left r :=
    realize_leftBelowSumAt M (Fin.snoc params k) 0 1 2 3
  have hBase (e : M.Carrier) (hEmpty : M.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := hZF.extensionality e zero fun x =>
      ⟨fun hx => (hEmpty x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    apply (hAt zero).mpr
    intro r hSum
    have hr := (zfModel_internalNaturalAddition_zero_iff M hZF hOmega hZero hSum.1).mp hSum
    exact Or.inl hr.symm
  have hStep (k s : M.Carrier) (hk : M.mem k omega) (hs : M.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro r hSum
    obtain ⟨prev, hPrevSum, _⟩ :=
      zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero hSum.1 hk
    have hNext := (zfModel_internalNaturalAddition_successor_iff M hZF hOmega hZero hPrevSum hs).mp hSum
    rcases (hAt k).mp hPrev prev hPrevSum with hEq | hMem
    · exact Or.inr ((hNext left).mpr (Or.inr hEq))
    · exact Or.inr ((hNext left).mpr (Or.inl hMem))
  exact (hAt right).mp
    (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep right hAdd.2.1)
    result hAdd

/-- Every member of the left summand belongs to the sum. -/
theorem zfModel_internalNaturalAddition_left_subset (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left right result : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition M omega zero left right result) :
    InternalSubset M left result := by
  intro x hx
  rcases zfModel_internalNaturalAddition_left_eq_or_mem M hZF hOmega hZero hAdd with hEq | hMem
  · exact hEq ▸ hx
  · exact (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hAdd.2.2.1).1.1 left hMem x hx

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
theorem zfModel_internalNaturalAddition_right_strict (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left b c x y : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hBC : M.mem b c)
    (hB : IsInternalNaturalAddition M omega zero left b x)
    (hC : IsInternalNaturalAddition M omega zero left c y) :
    M.mem x y := by
  let formula : MembershipLanguage.Formula (Fin 4) := additionRightStrictAt 0 1 2 3
  let params : Fin 3 → M.Carrier := ![omega, zero, left]
  have hAt (k : M.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ i : M.Carrier, M.mem i k →
        ∀ p : M.Carrier, IsInternalNaturalAddition M omega zero left i p →
          ∀ q : M.Carrier, IsInternalNaturalAddition M omega zero left k q →
            M.mem p q :=
    realize_additionRightStrictAt M (Fin.snoc params k) 0 1 2 3
  have hBase (e : M.Carrier) (hEmpty : M.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    intro i hi
    exact (hEmpty i hi).elim
  have hStep (k s : M.Carrier) (hk : M.mem k omega) (hs : M.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    apply (hAt s).mpr
    intro i hi p hP q hQ
    obtain ⟨prev, hPrevSum, hUnique⟩ :=
      zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero hQ.1 hk
    have hNext := (zfModel_internalNaturalAddition_successor_iff M hZF hOmega hZero hPrevSum hs).mp hQ
    have hPrevMem : M.mem prev q := (hNext prev).mpr (Or.inr rfl)
    rcases (hs i).mp hi with hiK | hEq
    · have hPMem : M.mem p prev := (hAt k).mp hPrev i hiK p hP prev hPrevSum
      have hTrans := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hQ.2.2.1).1.1
      exact hTrans prev hPrevMem p hPMem
    · subst i
      exact (hUnique p hP).symm ▸ hPrevMem
  exact (hAt c).mp
    (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep c hC.2.1) b hBC x hB y hC

/-- With the left summand fixed, equal sums have equal right summands. -/
theorem zfModel_internalNaturalAddition_right_injective (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left b c result : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hB : IsInternalNaturalAddition M omega zero left b result)
    (hC : IsInternalNaturalAddition M omega zero left c result) :
    b = c := by
  rcases zfModel_membershipOrdinal_compare M hZF
      (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hB.2.1).1
      (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hC.2.1).1 with hEq | hBC | hCB
  · exact hEq
  · exact (zfModel_internalMem_irrefl M hZF result
      (zfModel_internalNaturalAddition_right_strict M hZF hOmega hZero hBC hB hC)).elim
  · exact (zfModel_internalMem_irrefl M hZF result
      (zfModel_internalNaturalAddition_right_strict M hZF hOmega hZero hCB hC hB)).elim

end Papers.DixmierSpectra260926319v2.Certificate
