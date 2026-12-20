module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAddition
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaInduction

/-!
# Left recursion and commutativity of model natural addition

Use first-order induction over the right summand to derive the left
zero and successor formulas. A final induction interchanges the two
arguments of the represented addition relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

private theorem internalAddLaw_zero_mem (Z : ZFCModel) {omega zero : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero) : Z.1.mem zero omega := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have hEq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  exact hEq ▸ heOmega

/-- The model's zero is also a left identity for its represented addition. -/
theorem zfcModel_internalNaturalAddition_left_zero (Z : ZFCModel)
    {omega zero right : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hRight : Z.1.mem right omega) :
    IsInternalNaturalAddition Z.1 omega zero zero right right := by
  let formula : MembershipLanguage.Formula (Fin 3) := internalNaturalAdditionFormula 0 1 1 2 2
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      IsInternalNaturalAddition Z.1 omega zero zero b b :=
    internalNaturalAdditionFormula_realizes Z.1 (Fin.snoc params b) 0 1 1 2 2
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    exact (hAt zero).mpr
      ((zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero
        (internalAddLaw_zero_mem Z hOmega hZero)).mpr rfl)
  have hStep (b bs : Z.1.Carrier) (_hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) :=
    (hAt bs).mpr
      ((zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero ((hAt b).mp hPrev) hs).mpr hs)
  exact (hAt right).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hRight)

private noncomputable def addLeftSuccessorAt {α : Type*}
    (omega zero left nextLeft right : α) : MembershipLanguage.Formula α :=
  allOne fun liftFirst first => allOne fun liftSecond second =>
    let liftOld := liftSecond ∘ liftFirst
    (internalNaturalAdditionFormula (liftOld omega) (liftOld zero) (liftOld left)
      (liftOld right) (liftSecond first) ⊓
      internalNaturalAdditionFormula (liftOld omega) (liftOld zero) (liftOld nextLeft)
        (liftOld right) second).imp (recursionPrefixSuccessorAt (liftSecond first) second)

private theorem realize_addLeftSuccessorAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left nextLeft right : α) :
    (addLeftSuccessorAt omega zero left nextLeft right).Realize v ↔
      ∀ first second : M.Carrier,
        IsInternalNaturalAddition M (v omega) (v zero) (v left) (v right) first ∧
          IsInternalNaturalAddition M (v omega) (v zero) (v nextLeft) (v right) second →
        M.IsSuccessor first second := by
  simp only [addLeftSuccessorAt, realize_allOne M, Formula.realize_imp, Formula.realize_inf,
    internalNaturalAdditionFormula_realizes M, recursionPrefixSuccessorAt_realizes M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

private theorem internalAddLaw_successor_right_unique (Z : ZFCModel)
    {a x y : Z.1.Carrier} (hx : Z.1.IsSuccessor a x) (hy : Z.1.IsSuccessor a y) : x = y :=
  Z.2.extensionality x y fun z => (hx z).trans (hy z).symm

/-- Incrementing the left summand increments the result. -/
theorem zfcModel_internalNaturalAddition_left_successor_iff (Z : ZFCModel)
    {omega zero left nextLeft right result next : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition Z.1 omega zero left right result)
    (hLeftSucc : Z.1.IsSuccessor left nextLeft) :
    IsInternalNaturalAddition Z.1 omega zero nextLeft right next ↔ Z.1.IsSuccessor result next := by
  let formula : MembershipLanguage.Formula (Fin 5) := addLeftSuccessorAt 0 1 2 3 4
  let params : Fin 4 → Z.1.Carrier := ![omega, zero, left, nextLeft]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      ∀ x y : Z.1.Carrier,
        IsInternalNaturalAddition Z.1 omega zero left b x ∧
          IsInternalNaturalAddition Z.1 omega zero nextLeft b y → Z.1.IsSuccessor x y :=
    realize_addLeftSuccessorAt Z.1 (Fin.snoc params b) 0 1 2 3 4
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    apply (hAt zero).mpr
    rintro x y ⟨hx, hy⟩
    have hxEq := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hx.1).mp hx
    have hyEq := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hy.1).mp hy
    simpa only [hxEq, hyEq] using hLeftSucc
  have hStep (b bs : Z.1.Carrier) (hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) := by
    apply (hAt bs).mpr
    rintro x y ⟨hx, hy⟩
    obtain ⟨px, hPx, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hx.1 hb
    obtain ⟨py, hPy, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hy.1 hb
    have hFirst := (hAt b).mp hPrev px py ⟨hPx, hPy⟩
    have hX := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPx hs).mp hx
    have hY := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPy hs).mp hy
    exact (internalAddLaw_successor_right_unique Z hX hFirst).symm ▸ hY
  have hRelated := (hAt right).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hAdd.2.1)
  refine ⟨fun hNext => hRelated result next ⟨hAdd, hNext⟩, ?_⟩
  intro hNext
  obtain ⟨s, hs, hsOmega⟩ := hOmega.1.2 left hAdd.1
  have hLeftOmega : Z.1.mem nextLeft omega :=
    (internalAddLaw_successor_right_unique Z hs hLeftSucc) ▸ hsOmega
  obtain ⟨r, hr, _⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hLeftOmega hAdd.2.1
  exact (internalAddLaw_successor_right_unique Z (hRelated result r ⟨hAdd, hr⟩) hNext) ▸ hr

private noncomputable def addCommAt {α : Type*} (omega zero left right : α) :
    MembershipLanguage.Formula α :=
  allOne fun lift result =>
    (internalNaturalAdditionFormula (lift omega) (lift zero) (lift left) (lift right) result).imp
      (internalNaturalAdditionFormula (lift omega) (lift zero) (lift right) (lift left) result)

private theorem realize_addCommAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero left right : α) :
    (addCommAt omega zero left right).Realize v ↔
      ∀ r, IsInternalNaturalAddition M (v omega) (v zero) (v left) (v right) r →
        IsInternalNaturalAddition M (v omega) (v zero) (v right) (v left) r := by
  simp only [addCommAt, realize_allOne M, Formula.realize_imp,
    internalNaturalAdditionFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- The represented addition is commutative on the model's omega. -/
theorem zfcModel_internalNaturalAddition_comm (Z : ZFCModel)
    {omega zero left right result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hAdd : IsInternalNaturalAddition Z.1 omega zero left right result) :
    IsInternalNaturalAddition Z.1 omega zero right left result := by
  let formula : MembershipLanguage.Formula (Fin 4) := addCommAt 0 1 2 3
  let params : Fin 3 → Z.1.Carrier := ![omega, zero, left]
  have hAt (b : Z.1.Carrier) : formula.Realize (Fin.snoc params b) ↔
      ∀ r, IsInternalNaturalAddition Z.1 omega zero left b r →
        IsInternalNaturalAddition Z.1 omega zero b left r :=
    realize_addCommAt Z.1 (Fin.snoc params b) 0 1 2 3
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    apply (hAt zero).mpr
    intro r hr
    have hrEq := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hr.1).mp hr
    exact hrEq.symm ▸ zfcModel_internalNaturalAddition_left_zero Z hOmega hZero hr.1
  have hStep (b bs : Z.1.Carrier) (hb : Z.1.mem b omega) (hs : Z.1.IsSuccessor b bs)
      (hPrev : formula.Realize (Fin.snoc params b)) : formula.Realize (Fin.snoc params bs) := by
    apply (hAt bs).mpr
    intro r hr
    obtain ⟨p, hp, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hr.1 hb
    have hpComm := (hAt b).mp hPrev p hp
    have hSucc := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hp hs).mp hr
    exact (zfcModel_internalNaturalAddition_left_successor_iff Z hOmega hZero hpComm hs).mpr hSucc
  exact (hAt right).mp
    (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep right hAdd.2.1) result hAdd

private noncomputable def addAssocAt {α : Type*} (omega zero a b c : α) :
    MembershipLanguage.Formula α :=
  allOne fun i ab => allOne fun j bc => allOne fun k r =>
    let old := k ∘ j ∘ i
    (internalNaturalAdditionFormula (old omega) (old zero) (old a) (old b) (k (j ab)) ⊓
      (internalNaturalAdditionFormula (old omega) (old zero) (old b) (old c) (k bc) ⊓
        internalNaturalAdditionFormula (old omega) (old zero) (k (j ab)) (old c) r)).imp
      (internalNaturalAdditionFormula (old omega) (old zero) (old a) (k bc) r)

private theorem realize_addAssocAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (omega zero a b c : α) :
    (addAssocAt omega zero a b c).Realize v ↔
      ∀ ab bc r : M.Carrier,
        IsInternalNaturalAddition M (v omega) (v zero) (v a) (v b) ab ∧
          IsInternalNaturalAddition M (v omega) (v zero) (v b) (v c) bc ∧
          IsInternalNaturalAddition M (v omega) (v zero) ab (v c) r →
        IsInternalNaturalAddition M (v omega) (v zero) (v a) bc r := by
  simp only [addAssocAt, realize_allOne M, Formula.realize_imp, Formula.realize_inf,
    internalNaturalAdditionFormula_realizes M, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- The represented addition relation is associative. -/
theorem zfcModel_internalNaturalAddition_assoc (Z : ZFCModel)
    {omega zero a b c ab bc result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero)
    (hAB : IsInternalNaturalAddition Z.1 omega zero a b ab)
    (hBC : IsInternalNaturalAddition Z.1 omega zero b c bc)
    (hResult : IsInternalNaturalAddition Z.1 omega zero ab c result) :
    IsInternalNaturalAddition Z.1 omega zero a bc result := by
  let formula : MembershipLanguage.Formula (Fin 5) := addAssocAt 0 1 2 3 4
  let params : Fin 4 → Z.1.Carrier := ![omega, zero, a, b]
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ x y r : Z.1.Carrier,
        IsInternalNaturalAddition Z.1 omega zero a b x ∧
          IsInternalNaturalAddition Z.1 omega zero b k y ∧
          IsInternalNaturalAddition Z.1 omega zero x k r →
        IsInternalNaturalAddition Z.1 omega zero a y r :=
    realize_addAssocAt Z.1 (Fin.snoc params k) 0 1 2 3 4
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : formula.Realize (Fin.snoc params e) := by
    have hEq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    apply (hAt zero).mpr
    rintro x y r ⟨hx, hy, hr⟩
    have hY := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hy.1).mp hy
    have hR := (zfcModel_internalNaturalAddition_zero_iff Z hOmega hZero hr.1).mp hr
    simpa only [hY, hR] using hx
  have hStep (k ks : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k ks)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params ks) := by
    apply (hAt ks).mpr
    rintro x y r ⟨hx, hy, hr⟩
    obtain ⟨py, hPy, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hy.1 hk
    obtain ⟨pr, hPr, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hr.1 hk
    have hRel := (hAt k).mp hPrev x py pr ⟨hx, hPy, hPr⟩
    have hY := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPy hs).mp hy
    have hR := (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hPr hs).mp hr
    exact (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hRel hY).mpr hR
  exact (hAt c).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep c hBC.2.1)
    ab bc result ⟨hAB, hBC, hResult⟩

end Papers.DixmierSpectra260926319v2.Certificate
