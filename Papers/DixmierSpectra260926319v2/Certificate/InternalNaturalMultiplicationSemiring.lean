module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalMultiplicationLaws

/-!
# Unit laws, commutativity and associativity of represented natural multiplication

The right-zero equation comes from the represented recursion. The unit
laws and the interchange of the factors are derived with induction on
the model's omega. Associativity uses the right-factor distributivity
equation, without any external standardness assumption.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private theorem mulSemiring_empty_eq (Z : ZFCModel) {e zero : Z.1.Carrier}
    (he : Z.1.IsEmptySet e) (hZero : Z.1.IsEmptySet zero) : e = zero :=
  Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩

private theorem mulSemiring_zero_mem (Z : ZFCModel) {omega zero : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) : Z.1.mem zero omega := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  exact (mulSemiring_empty_eq Z he hZero) ▸ heOmega

private theorem mulSemiring_successor_mem (Z : ZFCModel) {omega x s : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hx : Z.1.mem x omega)
    (hs : Z.1.IsSuccessor x s) : Z.1.mem s omega := by
  obtain ⟨t, ht, htOmega⟩ := hOmega.1.2 x hx
  have hEq : t = s := Z.2.extensionality t s fun y => (ht y).trans (hs y).symm
  exact hEq ▸ htOmega

private theorem mulSemiring_add_right_one_iff (Z : ZFCModel)
    {omega zero one a result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hOne : Z.1.IsSuccessor zero one)
    (ha : Z.1.mem a omega) :
    IsInternalNaturalAddition Z.1 omega zero a one result ↔ Z.1.IsSuccessor a result :=
  zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero
    ((zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero ha).mpr rfl) hOne

/-- A product with left factor zero has represented value zero. -/
theorem zfcModel_internalNaturalMultiplication_left_zero (Z : ZFCModel)
    {omega zero right : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hRight : Z.1.mem right omega) :
    IsInternalNaturalMultiplication Z.1 omega zero zero right zero := by
  let formula : MembershipLanguage.Formula (Fin 3) := internalNaturalMultiplicationFormula 0 1 1 2 1
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      IsInternalNaturalMultiplication Z.1 omega zero zero b zero :=
    internalNaturalMultiplicationFormula_realizes Z.1 (Fin.snoc params b) 0 1 1 2 1
  have hZeroOmega := mulSemiring_zero_mem Z hOmega hZero
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq := mulSemiring_empty_eq Z he hZero
    subst e
    exact (hAt zero).mpr
      ((zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hZeroOmega).mpr rfl)
  have hStep (b bs : Z.1.Carrier) (_hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) :=
    (hAt bs).mpr
      ((zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero
        ((hAt b).mp hPrev) hs).mpr
        ((zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hZeroOmega).mpr rfl))
  exact (hAt right).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hRight)

/-- Multiplying by the successor of zero on the right returns the left factor. -/
theorem zfcModel_internalNaturalMultiplication_right_one_iff (Z : ZFCModel)
    {omega zero one left result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hOne : Z.1.IsSuccessor zero one)
    (hLeft : Z.1.mem left omega) :
    IsInternalNaturalMultiplication Z.1 omega zero left one result ↔ result = left := by
  have hAtZero : IsInternalNaturalMultiplication Z.1 omega zero left zero zero :=
    (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hLeft).mpr rfl
  rw [zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hAtZero hOne]
  have hAtLeft := zfcModel_internalNaturalAddition_left_zero Z hOmega hZero hLeft
  refine ⟨?_, fun hEq => hEq.symm ▸ hAtLeft⟩
  intro hResult
  obtain ⟨_, _, hUnique⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero
    (mulSemiring_zero_mem Z hOmega hZero) hLeft
  exact (hUnique result hResult).trans (hUnique left hAtLeft).symm

/-- The successor of zero is a left identity for multiplication. -/
theorem zfcModel_internalNaturalMultiplication_left_one (Z : ZFCModel)
    {omega zero one right : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hOne : Z.1.IsSuccessor zero one)
    (hRight : Z.1.mem right omega) :
    IsInternalNaturalMultiplication Z.1 omega zero one right right := by
  let formula : MembershipLanguage.Formula (Fin 4) := internalNaturalMultiplicationFormula 0 1 2 3 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, one]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      IsInternalNaturalMultiplication Z.1 omega zero one b b :=
    internalNaturalMultiplicationFormula_realizes Z.1 (Fin.snoc params b) 0 1 2 3 3
  have hOneOmega := mulSemiring_successor_mem Z hOmega (mulSemiring_zero_mem Z hOmega hZero) hOne
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq := mulSemiring_empty_eq Z he hZero
    subst e
    exact (hAt zero).mpr
      ((zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hOneOmega).mpr rfl)
  have hStep (b bs : Z.1.Carrier) (hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) :=
    (hAt bs).mpr
      ((zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero
        ((hAt b).mp hPrev) hs).mpr
        ((mulSemiring_add_right_one_iff Z hOmega hZero hOne hb).mpr hs))
  exact (hAt right).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hRight)

/-- Increasing the left factor by one adds the right factor to the prior product. -/
theorem zfcModel_internalNaturalMultiplication_left_successor_iff (Z : ZFCModel)
    {omega zero left nextLeft right result next : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hMul : IsInternalNaturalMultiplication Z.1 omega zero left right result)
    (hLeftSucc : Z.1.IsSuccessor left nextLeft) :
    IsInternalNaturalMultiplication Z.1 omega zero nextLeft right next ↔
      IsInternalNaturalAddition Z.1 omega zero result right next := by
  obtain ⟨one, hOne, _⟩ := hOmega.1.2 zero (mulSemiring_zero_mem Z hOmega hZero)
  have hSum := (mulSemiring_add_right_one_iff Z hOmega hZero hOne hMul.1).mpr hLeftSucc
  have hUnit := zfcModel_internalNaturalMultiplication_left_one Z hOmega hZero hOne hMul.2.1
  exact zfcModel_internalNaturalMultiplication_add_mul_iff Z hOmega hZero hSum hMul hUnit

private noncomputable def mulCommAt {α : Type*} (omega zero left right : α) :
    MembershipLanguage.Formula α :=
  allOne fun lift result =>
    (internalNaturalMultiplicationFormula (lift omega) (lift zero) (lift left) (lift right)
      result).imp
      (internalNaturalMultiplicationFormula (lift omega) (lift zero) (lift right) (lift left) result)

private theorem realize_mulCommAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero left right : α) :
    (mulCommAt omega zero left right).Realize v ↔
      ∀ r, IsInternalNaturalMultiplication M (v omega) (v zero) (v left) (v right) r →
        IsInternalNaturalMultiplication M (v omega) (v zero) (v right) (v left) r := by
  simp only [mulCommAt, realize_allOne M, Formula.realize_imp,
    internalNaturalMultiplicationFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The represented multiplication is commutative on the model's own omega. -/
theorem zfcModel_internalNaturalMultiplication_comm (Z : ZFCModel)
    {omega zero left right result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hMul : IsInternalNaturalMultiplication Z.1 omega zero left right result) :
    IsInternalNaturalMultiplication Z.1 omega zero right left result := by
  let formula : MembershipLanguage.Formula (Fin 4) := mulCommAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, left]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      ∀ r, IsInternalNaturalMultiplication Z.1 omega zero left b r →
        IsInternalNaturalMultiplication Z.1 omega zero b left r :=
    realize_mulCommAt Z.1 (Fin.snoc params b) 0 1 2 3
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq := mulSemiring_empty_eq Z he hZero
    subst e
    apply (hAt zero).mpr
    intro r hr
    have hrEq := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hr.1).mp hr
    exact hrEq.symm ▸ zfcModel_internalNaturalMultiplication_left_zero Z hOmega hZero hr.1
  have hStep (b bs : Z.1.Carrier) (hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) := by
    apply (hAt bs).mpr
    intro r hr
    obtain ⟨p, hp, _⟩ := zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hr.1 hb
    have hpComm := (hAt b).mp hPrev p hp
    have hSum := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hp hs).mp hr
    exact (zfcModel_internalNaturalMultiplication_left_successor_iff Z hOmega hZero hpComm hs).mpr hSum
  exact (hAt right).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hMul.2.1) result hMul

private noncomputable def mulAssocAt {α : Type*} (omega zero a b ab c : α) :
    MembershipLanguage.Formula α :=
  allOne fun i bc => allOne fun j r =>
    let old := j ∘ i
    (internalNaturalMultiplicationFormula (old omega) (old zero) (old b) (old c) (j bc) ⊓
      internalNaturalMultiplicationFormula (old omega) (old zero) (old ab) (old c) r).imp
      (internalNaturalMultiplicationFormula (old omega) (old zero) (old a) (j bc) r)

private theorem realize_mulAssocAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero a b ab c : α) :
    (mulAssocAt omega zero a b ab c).Realize v ↔
      ∀ bc r : M.Carrier,
        IsInternalNaturalMultiplication M (v omega) (v zero) (v b) (v c) bc ∧
          IsInternalNaturalMultiplication M (v omega) (v zero) (v ab) (v c) r →
        IsInternalNaturalMultiplication M (v omega) (v zero) (v a) bc r := by
  simp only [mulAssocAt, realize_allOne M, Formula.realize_imp, Formula.realize_inf,
    internalNaturalMultiplicationFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- The represented multiplication is associative. -/
theorem zfcModel_internalNaturalMultiplication_assoc (Z : ZFCModel)
    {omega zero a b c ab bc result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hAB : IsInternalNaturalMultiplication Z.1 omega zero a b ab)
    (hBC : IsInternalNaturalMultiplication Z.1 omega zero b c bc)
    (hResult : IsInternalNaturalMultiplication Z.1 omega zero ab c result) :
    IsInternalNaturalMultiplication Z.1 omega zero a bc result := by
  let formula : MembershipLanguage.Formula (Fin 6) := mulAssocAt 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![omega, zero, a, b, ab]
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ y r : Z.1.Carrier,
        IsInternalNaturalMultiplication Z.1 omega zero b k y ∧
          IsInternalNaturalMultiplication Z.1 omega zero ab k r →
        IsInternalNaturalMultiplication Z.1 omega zero a y r :=
    realize_mulAssocAt Z.1 (Fin.snoc params k) 0 1 2 3 4 5
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq := mulSemiring_empty_eq Z he hZero
    subst e
    apply (hAt zero).mpr
    rintro y r ⟨hy, hr⟩
    have hY := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hy.1).mp hy
    have hR := (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hr.1).mp hr
    subst y
    subst r
    exact (zfcModel_internalNaturalMultiplication_zero_iff Z hOmega hZero hAB.1).mpr rfl
  have hStep (k ks : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k ks)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params ks) := by
    apply (hAt ks).mpr
    rintro y r ⟨hy, hr⟩
    obtain ⟨py, hPy, _⟩ := zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hy.1 hk
    obtain ⟨pr, hPr, _⟩ := zfcModel_internalNaturalMultiplication_existsUnique Z hOmega hZero hr.1 hk
    have hAPy := (hAt k).mp hPrev py pr ⟨hPy, hPr⟩
    have hY := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPy hs).mp hy
    have hR := (zfcModel_internalNaturalMultiplication_successor_iff Z hOmega hZero hPr hs).mp hr
    exact (zfcModel_internalNaturalMultiplication_mul_add_iff Z hOmega hZero hY hAPy hAB).mpr hR
  exact (hAt c).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hBC.2.1)
    bc result ⟨hBC, hResult⟩

end Papers.DixmierSpectra260926319v2.Certificate
