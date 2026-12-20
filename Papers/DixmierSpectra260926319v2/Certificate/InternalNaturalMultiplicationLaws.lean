module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplication
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAdditionLeftLaws

/-!
# Distributivity of represented natural multiplication

The induction formulas compare represented addition and multiplication
values. The proofs use the model's own omega, the recursion equations at
zero and at successors, and uniqueness of represented operation values.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private theorem internalMulLaw_empty_eq (Z : ZFCModel) {e zero : Z.1.Carrier}
    (he : Z.1.IsEmptySet e) (hZero : Z.1.IsEmptySet zero) : e = zero :=
  Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩

private theorem internalMulLaw_add_value_unique (Z : ZFCModel)
    {omega zero left right x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hx : IsInternalNaturalAddition Z.1 omega zero left right x)
    (hy : IsInternalNaturalAddition Z.1 omega zero left right y) : x = y := by
  obtain ⟨_, _, hUnique⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hx.1 hx.2.1
  exact (hUnique x hx).trans (hUnique y hy).symm

private theorem internalMulLaw_mul_value_unique (Z : ZFCModel)
    {omega zero left right x y : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hx : IsInternalNaturalMultiplication Z.1 omega zero left right x)
    (hy : IsInternalNaturalMultiplication Z.1 omega zero left right y) : x = y := by
  obtain ⟨_, _, hUnique⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hx.1 hx.2.1
  exact (hUnique x hx).trans (hUnique y hy).symm

private theorem internalMulLaw_add_interchange (Z : ZFCModel)
    {omega zero a b c d ab cd ac bd result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAB : IsInternalNaturalAddition Z.1 omega zero a b ab)
    (hCD : IsInternalNaturalAddition Z.1 omega zero c d cd)
    (hAC : IsInternalNaturalAddition Z.1 omega zero a c ac)
    (hBD : IsInternalNaturalAddition Z.1 omega zero b d bd)
    (hResult : IsInternalNaturalAddition Z.1 omega zero ab cd result) :
    IsInternalNaturalAddition Z.1 omega zero ac bd result := by
  obtain ⟨cb, hCB, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero
    hAC.2.1 hAB.2.1
  obtain ⟨acb, hACB, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero
    hAC.2.2.1 hAB.2.1
  obtain ⟨abc, hABC, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero
    hAB.2.2.1 hAC.2.1
  have hA_CB := zfcModel_internalNaturalAddition_assoc Z hOmega hZero hAC hCB hACB
  have hBC := zfcModel_internalNaturalAddition_comm Z hOmega hZero hCB
  have hA_BC := zfcModel_internalNaturalAddition_assoc Z hOmega hZero hAB hBC hABC
  have hEq := internalMulLaw_add_value_unique Z hOmega hZero hA_BC hA_CB
  have hAB_C : IsInternalNaturalAddition Z.1 omega zero ab c acb := hEq ▸ hABC
  obtain ⟨s, hs, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero
    hACB.2.2.1 hCD.2.1
  have hS_AB := zfcModel_internalNaturalAddition_assoc Z hOmega hZero hAB_C hCD hs
  have hS_AC := zfcModel_internalNaturalAddition_assoc Z hOmega hZero hACB hBD hs
  exact (internalMulLaw_add_value_unique Z hOmega hZero hS_AB hResult) ▸ hS_AC

/-- The relational formula comparing the three products with a common right factor. -/
@[no_expose] noncomputable def internalNaturalAddMulFormula {α : Type*}
    (omega zero a b ab c : α) : MembershipLanguage.Formula α :=
  allOne fun i x => allOne fun j y => allOne fun k r =>
    let old := k ∘ j ∘ i
    (internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (old c) (k (j x)) ⊓
      (internalNaturalMultiplicationFormula (old omega) (old zero) (old b) (old c) (k y) ⊓
        internalNaturalMultiplicationFormula (old omega) (old zero) (old ab) (old c) r)).imp
      (internalNaturalAdditionFormula (old omega) (old zero) (k (j x)) (k y) r)

theorem internalNaturalAddMulFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero a b ab c : α) :
    (internalNaturalAddMulFormula omega zero a b ab c).Realize v ↔
      ∀ x y r : M.Carrier,
        IsInternalNaturalMultiplication M (v omega) (v zero) (v a) (v c) x ∧
          IsInternalNaturalMultiplication M (v omega) (v zero) (v b) (v c) y ∧
          IsInternalNaturalMultiplication M (v omega) (v zero) (v ab) (v c) r →
        IsInternalNaturalAddition M (v omega) (v zero) x y r := by
  simp only [internalNaturalAddMulFormula, realize_allOne M, Formula.realize_imp,
    Formula.realize_inf, internalNaturalMultiplicationFormula_realizes M,
    internalNaturalAdditionFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- A product of a represented sum equals the sum of the products with the same right factor. -/
theorem zfcModel_internalNaturalMultiplication_add_mul_iff (Z : ZFCModel)
    {omega zero a b ab c x y result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAB : IsInternalNaturalAddition Z.1 omega zero a b ab)
    (hAC : IsInternalNaturalMultiplication Z.1 omega zero a c x)
    (hBC : IsInternalNaturalMultiplication Z.1 omega zero b c y) :
    IsInternalNaturalMultiplication Z.1 omega zero ab c result ↔
      IsInternalNaturalAddition Z.1 omega zero x y result := by
  let formula : MembershipLanguage.Formula (Fin 6) := internalNaturalAddMulFormula 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![omega, zero, a, b, ab]
  have hAt (t : Z.1.Carrier) : formula.Realize (Fin.snoc params t) ↔
      ∀ u v r : Z.1.Carrier,
        IsInternalNaturalMultiplication Z.1 omega zero a t u ∧
          IsInternalNaturalMultiplication Z.1 omega zero b t v ∧
          IsInternalNaturalMultiplication Z.1 omega zero ab t r →
        IsInternalNaturalAddition Z.1 omega zero u v r :=
    internalNaturalAddMulFormula_realizes Z.1 (Fin.snoc params t) 0 1 2 3 4 5
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    have hEq := internalMulLaw_empty_eq Z he hZero
    subst e
    apply (hAt zero).mpr
    rintro u v r ⟨hu, hv, hr⟩
    have hU := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hu.1).mp hu
    have hV := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hv.1).mp hv
    have hR := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hr.1).mp hr
    subst u
    subst v
    subst r
    exact (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hu.2.1).mpr rfl
  have hStep (t ts : Z.1.Carrier) (ht : Z.1.mem t omega) (hs : Z.1.IsSuccessor t ts)
      (hPrev : formula.Realize (Fin.snoc params t)) : formula.Realize (Fin.snoc params ts) := by
    apply (hAt ts).mpr
    rintro u v r ⟨hu, hv, hr⟩
    obtain ⟨pu, hPu, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hu.1 ht
    obtain ⟨pv, hPv, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hv.1 ht
    obtain ⟨pr, hPr, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hr.1 ht
    have hSum := (hAt t).mp hPrev pu pv pr ⟨hPu, hPv, hPr⟩
    have hU := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPu hs).mp hu
    have hV := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPv hs).mp hv
    have hR := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPr hs).mp hr
    exact internalMulLaw_add_interchange Z hOmega hZero hSum hAB hU hV hR
  have hLaw (r : Z.1.Carrier) (hr : IsInternalNaturalMultiplication Z.1 omega zero ab c r) :
      IsInternalNaturalAddition Z.1 omega zero x y r :=
    (hAt c).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hAC.2.1)
      x y r ⟨hAC, hBC, hr⟩
  refine ⟨hLaw result, ?_⟩
  intro hSum
  obtain ⟨r, hr, _⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAB.2.2.1 hAC.2.1
  exact (internalMulLaw_add_value_unique Z hOmega hZero (hLaw r hr) hSum) ▸ hr

/-- The relational formula comparing products over a represented sum in the right factor. -/
@[no_expose] noncomputable def internalNaturalMulAddFormula {α : Type*}
    (omega zero a b x c : α) : MembershipLanguage.Formula α :=
  allOne fun i bc => allOne fun j y => allOne fun k r =>
    let old := k ∘ j ∘ i
    (internalNaturalAdditionFormula (old omega) (old zero) (old b) (old c) (k (j bc)) ⊓
      (internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (old c) (k y) ⊓
        internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (k (j bc)) r)).imp
      (internalNaturalAdditionFormula (old omega) (old zero) (old x) (k y) r)

theorem internalNaturalMulAddFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero a b x c : α) :
    (internalNaturalMulAddFormula omega zero a b x c).Realize v ↔
      ∀ bc y r : M.Carrier,
        IsInternalNaturalAddition M (v omega) (v zero) (v b) (v c) bc ∧
          IsInternalNaturalMultiplication M (v omega) (v zero) (v a) (v c) y ∧
          IsInternalNaturalMultiplication M (v omega) (v zero) (v a) bc r →
        IsInternalNaturalAddition M (v omega) (v zero) (v x) y r := by
  simp only [internalNaturalMulAddFormula, realize_allOne M, Formula.realize_imp,
    Formula.realize_inf, internalNaturalMultiplicationFormula_realizes M,
    internalNaturalAdditionFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- A product with a represented sum as right factor equals the sum of the two products. -/
theorem zfcModel_internalNaturalMultiplication_mul_add_iff (Z : ZFCModel)
    {omega zero a b c bc x y result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hBC : IsInternalNaturalAddition Z.1 omega zero b c bc)
    (hAB : IsInternalNaturalMultiplication Z.1 omega zero a b x)
    (hAC : IsInternalNaturalMultiplication Z.1 omega zero a c y) :
    IsInternalNaturalMultiplication Z.1 omega zero a bc result ↔
      IsInternalNaturalAddition Z.1 omega zero x y result := by
  let formula : MembershipLanguage.Formula (Fin 6) := internalNaturalMulAddFormula 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![omega, zero, a, b, x]
  have hAt (t : Z.1.Carrier) : formula.Realize (Fin.snoc params t) ↔
      ∀ d v r : Z.1.Carrier,
        IsInternalNaturalAddition Z.1 omega zero b t d ∧
          IsInternalNaturalMultiplication Z.1 omega zero a t v ∧
          IsInternalNaturalMultiplication Z.1 omega zero a d r →
        IsInternalNaturalAddition Z.1 omega zero x v r :=
    internalNaturalMulAddFormula_realizes Z.1 (Fin.snoc params t) 0 1 2 3 4 5
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    have hEq := internalMulLaw_empty_eq Z he hZero
    subst e
    apply (hAt zero).mpr
    rintro d v r ⟨hd, hv, hr⟩
    have hD := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hd.1).mp hd
    have hV := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hv.1).mp hv
    subst d
    subst v
    have hR := internalMulLaw_mul_value_unique Z hOmega hZero hr hAB
    subst r
    exact (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hAB.2.2.1).mpr rfl
  have hStep (t ts : Z.1.Carrier) (ht : Z.1.mem t omega) (hs : Z.1.IsSuccessor t ts)
      (hPrev : formula.Realize (Fin.snoc params t)) : formula.Realize (Fin.snoc params ts) := by
    apply (hAt ts).mpr
    rintro d v r ⟨hd, hv, hr⟩
    obtain ⟨pd, hPd, _⟩ :=
      zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hd.1 ht
    obtain ⟨pv, hPv, _⟩ :=
      zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hv.1 ht
    obtain ⟨pr, hPr, _⟩ := zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero
      hr.1 hPd.2.2.1
    have hSum := (hAt t).mp hPrev pd pv pr ⟨hPd, hPv, hPr⟩
    have hD := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPd hs).mp hd
    have hV := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPv hs).mp hv
    have hR := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPr hD).mp hr
    exact zfcModel_internalNaturalAddition_assoc Z hOmega hZero hSum hV hR
  have hLaw (r : Z.1.Carrier) (hr : IsInternalNaturalMultiplication Z.1 omega zero a bc r) :
      IsInternalNaturalAddition Z.1 omega zero x y r :=
    (hAt c).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hBC.2.1)
      bc y r ⟨hBC, hAC, hr⟩
  refine ⟨hLaw result, ?_⟩
  intro hSum
  obtain ⟨r, hr, _⟩ :=
    zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hAB.1 hBC.2.2.1
  exact (internalMulLaw_add_value_unique Z hOmega hZero (hLaw r hr) hSum) ▸ hr

end Papers.DixmierSpectra260926319v2.Certificate
