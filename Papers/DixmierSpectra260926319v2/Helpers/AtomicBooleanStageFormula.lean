module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotientExtensionality
import Mathlib.Tactic.FinCases

/-!
# Definability of the atomic Boolean valuation

An atomic value is read from a recursion graph on a set-sized closed domain. All
stage witnesses are quantified in the membership language, so this definition works
over an arbitrary model of ZFC. The same language defines the range of a quantified
body and its infimum, which supplies the universal quantifier step.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

private abbrev F (α : Type*) := NameRankFormula.Formula α

private noncomputable def allOne (body : (α → α ⊕ Unit) → (α ⊕ Unit) → F (α ⊕ Unit)) : F α :=
  Formula.iAlls Unit (body Sum.inl (Sum.inr ()))

private noncomputable def exOne (body : (α → α ⊕ Unit) → (α ⊕ Unit) → F (α ⊕ Unit)) : F α :=
  Formula.iExs Unit (body Sum.inl (Sum.inr ()))

private theorem realize_allOne (S : MembershipModel) (xs : α → S.Carrier)
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → F (α ⊕ Unit)) :
    (allOne body).Realize xs ↔
      ∀ x : S.Carrier, (body Sum.inl (Sum.inr ())).Realize (Sum.elim xs (fun _ ↦ x)) := by
  rw [allOne, Formula.realize_iAlls]
  refine ⟨fun h x ↦ h (fun _ ↦ x), fun h w ↦ ?_⟩
  have hw : (fun _ : Unit ↦ w ()) = w := funext (fun i ↦ by cases i; rfl)
  simpa only [hw] using h (w ())

private theorem realize_exOne (S : MembershipModel) (xs : α → S.Carrier)
    (body : (α → α ⊕ Unit) → (α ⊕ Unit) → F (α ⊕ Unit)) :
    (exOne body).Realize xs ↔
      ∃ x : S.Carrier, (body Sum.inl (Sum.inr ())).Realize (Sum.elim xs (fun _ ↦ x)) := by
  rw [exOne, Formula.realize_iExs]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩
  rintro ⟨w, hw⟩
  have hEq : (fun _ : Unit ↦ w ()) = w := funext (fun i ↦ by cases i; rfl)
  exact ⟨w (), by simpa only [hEq] using hw⟩

private def memAt (x y : α) : F α := membershipSymbol.formula₂ (Term.var x) (Term.var y)

private def eqAt (x y : α) : F α := (Term.var x).equal (Term.var y)

private noncomputable def pairAt (x y e : α) : F α :=
  NameFormula.kuratowskiPair.relabel ![x, y, e]

private noncomputable def edgeAt (r x y : α) : F α :=
  relationFormula.relabel ![r, x, y]

private noncomputable def depAt (x y : α) : F α :=
  atomicChildDependencyFormula.relabel ![x, y]

private noncomputable def wfAt (d r : α) : F α :=
  internallyWellFoundedFormula.relabel ![d, r]

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private theorem realize_memAt (S : MembershipModel) (xs : α → S.Carrier) (x y : α) :
    (memAt x y).Realize xs ↔ S.mem (xs x) (xs y) := by
  simp only [memAt, Formula.realize_rel₂, Term.realize_var, MembershipModel.relMap_membership]

private theorem realize_eqAt (S : MembershipModel) (xs : α → S.Carrier) (x y : α) :
    (eqAt x y).Realize xs ↔ xs x = xs y := by
  simp only [eqAt, Formula.realize_equal, Term.realize_var]

private theorem realize_pairAt (S : MembershipModel) (xs : α → S.Carrier) (x y e : α) :
    (pairAt x y e).Realize xs ↔ IsKuratowskiPair S (xs x) (xs y) (xs e) := by
  simp only [pairAt, Formula.realize_relabel, comp_cons, comp_nil,
    NameFormula.kuratowskiPair_realizes]

private theorem realize_edgeAt (S : MembershipModel) (xs : α → S.Carrier) (r x y : α) :
    (edgeAt r x y).Realize xs ↔ InternalRelation S (xs r) (xs x) (xs y) := by
  simp only [edgeAt, Formula.realize_relabel, comp_cons, comp_nil, relationFormula_realizes]

private theorem realize_depAt (S : MembershipModel) (xs : α → S.Carrier) (x y : α) :
    (depAt x y).Realize xs ↔ IsAtomicChildDependency S (xs x) (xs y) := by
  simp only [depAt, Formula.realize_relabel, comp_cons, comp_nil,
    atomicChildDependencyFormula_realizes]

private theorem realize_wfAt (S : MembershipModel) (xs : α → S.Carrier) (d r : α) :
    (wfAt d r).Realize xs ↔ IsInternallyWellFounded S (xs d) (xs r) := by
  simp only [wfAt, Formula.realize_relabel, comp_cons, comp_nil,
    internallyWellFoundedFormula_realizes]

private noncomputable def closureAt (p d : α) : F α :=
  allOne fun i x ↦ (memAt x (i d)).imp
    (allOne fun j e ↦ (memAt e (j x)).imp
      (exOne fun k y ↦ exOne fun l c ↦
        pairAt (l y) c (l (k e)) ⊓ memAt (l y) (l (k (j (i d)))) ⊓
          memAt c (l (k (j (i p))))))

private noncomputable def pairDomainAt (d q : α) : F α :=
  allOne fun i e ↦ (memAt e (i q)).iff
    (exOne fun j x ↦ exOne fun k y ↦
      memAt (k x) (k (j (i d))) ⊓ memAt y (k (j (i d))) ⊓ pairAt (k x) y (k (j e)))

private noncomputable def dependencyAt (q r : α) : F α :=
  allOne fun i x ↦ allOne fun j y ↦ (memAt (j x) (j (i q)) ⊓ memAt y (j (i q))).imp
    ((edgeAt (j (i r)) (j x) y).iff (depAt (j x) y))

private noncomputable def relationOnAt (q r : α) : F α :=
  allOne fun i e ↦ (memAt e (i r)).imp
    (exOne fun j x ↦ exOne fun k y ↦
      memAt (k x) (k (j (i q))) ⊓ memAt y (k (j (i q))) ⊓ pairAt (k x) y (k (j e)))

private theorem realize_closureAt (S : MembershipModel) (P : InternalPreorder S)
    (xs : α → S.Carrier) (p d : α) (hp : xs p = P.conditions) :
    (closureAt p d).Realize xs ↔ IsForcingNameClosure P (xs d) := by
  simp only [closureAt, realize_allOne S, realize_exOne S, Formula.realize_imp,
    Formula.realize_inf, realize_memAt S, realize_pairAt S, Sum.elim_inl, Sum.elim_inr,
    hp, IsForcingNameClosure, and_assoc]

private theorem realize_pairDomainAt (S : MembershipModel) (xs : α → S.Carrier) (d q : α) :
    (pairDomainAt d q).Realize xs ↔ ∀ e, S.mem e (xs q) ↔
      ∃ x y, S.mem x (xs d) ∧ S.mem y (xs d) ∧ IsKuratowskiPair S x y e := by
  simp only [pairDomainAt, realize_allOne S, realize_exOne S, Formula.realize_iff,
    Formula.realize_inf, realize_memAt S, realize_pairAt S, Sum.elim_inl, Sum.elim_inr, and_assoc]

private theorem realize_dependencyAt (S : MembershipModel) (xs : α → S.Carrier) (q r : α) :
    (dependencyAt q r).Realize xs ↔ IsAtomicChildDependencyRelationCode S (xs q) (xs r) := by
  simp only [dependencyAt, realize_allOne S, Formula.realize_imp, Formula.realize_iff,
    Formula.realize_inf, realize_memAt S, realize_edgeAt S, realize_depAt S, Sum.elim_inl,
    Sum.elim_inr, IsAtomicChildDependencyRelationCode, and_imp]

private theorem realize_relationOnAt (S : MembershipModel) (xs : α → S.Carrier) (q r : α) :
    (relationOnAt q r).Realize xs ↔ IsRelationCodeOn S (xs q) (xs r) := by
  simp only [relationOnAt, realize_allOne S, realize_exOne S, Formula.realize_imp,
    Formula.realize_inf, realize_memAt S, realize_pairAt S, Sum.elim_inl, Sum.elim_inr,
    IsRelationCodeOn, and_assoc]

private noncomputable def functionGraphAt (d g : α) : F α :=
  (allOne fun i e ↦ (memAt e (i g)).imp
    (Formula.iExs (Fin 2)
      (memAt (Sum.inr 0) (Sum.inl (i d)) ⊓ pairAt (Sum.inr 0) (Sum.inr 1) (Sum.inl e)))) ⊓
  (allOne fun i x ↦ (memAt x (i d)).imp
    (Formula.iExs (Fin 2)
      (memAt (Sum.inr 1) (Sum.inl (i g)) ⊓ pairAt (Sum.inl x) (Sum.inr 0) (Sum.inr 1)))) ⊓
  Formula.iAlls (Fin 5)
    ((memAt (Sum.inr 3) (Sum.inl g) ⊓ memAt (Sum.inr 4) (Sum.inl g) ⊓
      pairAt (Sum.inr 0) (Sum.inr 1) (Sum.inr 3) ⊓ pairAt (Sum.inr 0) (Sum.inr 2) (Sum.inr 4)).imp
      (eqAt (Sum.inr 1) (Sum.inr 2)))

private theorem realize_functionGraphAt (S : MembershipModel) (xs : α → S.Carrier) (d g : α) :
    (functionGraphAt d g).Realize xs ↔ IsFunctionGraphOn S (xs d) (xs g) := by
  simp only [functionGraphAt, realize_allOne S, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_memAt S, realize_pairAt S, realize_eqAt S,
    Sum.elim_inl, Sum.elim_inr, IsFunctionGraphOn, and_imp, and_assoc]
  constructor
  · rintro ⟨hOn, hTotal, hUnique⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨w, hw⟩ := hOn e he
      exact ⟨w 0, w 1, hw⟩
    · intro x hx
      obtain ⟨w, hw⟩ := hTotal x hx
      exact ⟨w 0, w 1, hw⟩
    · intro x y z e f he hf hye hzf
      exact hUnique ![x, y, z, e, f] he hf hye hzf
  · rintro ⟨hOn, hTotal, hUnique⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨x, y, hxy⟩ := hOn e he
      exact ⟨![x, y], hxy⟩
    · intro x hx
      obtain ⟨y, e, hye⟩ := hTotal x hx
      exact ⟨![y, e], hye⟩
    · intro w he hf hye hzf
      exact hUnique (w 0) (w 1) (w 2) (w 3) (w 4) he hf hye hzf

private noncomputable def predecessorSetAt (d r x preds : α) : F α :=
  allOne fun i y ↦ (memAt y (i preds)).iff (memAt y (i d) ⊓ edgeAt (i r) y (i x))

private noncomputable def restrictionAt (g d h : α) : F α :=
  allOne fun i e ↦ (memAt e (i h)).iff
    (memAt e (i g) ⊓ Formula.iExs (Fin 2)
      (pairAt (Sum.inr 0) (Sum.inr 1) (Sum.inl e) ⊓ memAt (Sum.inr 0) (Sum.inl (i d))))

private theorem realize_predecessorSetAt (S : MembershipModel) (xs : α → S.Carrier)
    (d r x preds : α) : (predecessorSetAt d r x preds).Realize xs ↔
      ∀ y, S.mem y (xs preds) ↔ S.mem y (xs d) ∧ InternalRelation S (xs r) y (xs x) := by
  simp only [predecessorSetAt, realize_allOne S, Formula.realize_iff, Formula.realize_inf,
    realize_memAt S, realize_edgeAt S, Sum.elim_inl, Sum.elim_inr]

private theorem realize_restrictionAt (S : MembershipModel) (xs : α → S.Carrier) (g d h : α) :
    (restrictionAt g d h).Realize xs ↔ IsGraphRestriction S (xs g) (xs d) (xs h) := by
  simp only [restrictionAt, realize_allOne S, Formula.realize_iff, Formula.realize_inf,
    Formula.realize_iExs, realize_memAt S, realize_pairAt S, Sum.elim_inl, Sum.elim_inr,
    IsGraphRestriction]
  constructor
  · intro hr e
    exact (hr e).trans (and_congr Iff.rfl
      ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, hw⟩, fun ⟨x, y, hxy⟩ ↦ ⟨![x, y], hxy⟩⟩)
  · intro hr e
    exact (hr e).trans (and_congr Iff.rfl
      ⟨fun ⟨x, y, hxy⟩ ↦ ⟨![x, y], hxy⟩, fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, hw⟩⟩)

private noncomputable def stepAt (order : MembershipLanguage.BoundedFormula Empty 2)
    (b inf sup comp fallback x prev val : α) : F α :=
  (atomicBooleanStepFormula order).relabel ![b, inf, sup, comp, fallback, x, prev, val]

private theorem realize_stepAt (S : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (xs : α → S.Carrier)
    (b inf sup comp fallback x prev val : α) :
    (stepAt order b inf sup comp fallback x prev val).Realize xs ↔
      OperationFormulaRealizes S ![xs b, xs inf, xs sup, xs comp, xs fallback]
        (atomicBooleanStepOperationFormula order) (xs x) (xs prev) (xs val) := by
  have hIndex : Fin.snoc (Fin.snoc (Fin.snoc ![xs b, xs inf, xs sup, xs comp, xs fallback]
      (xs x)) (xs prev)) (xs val) = ![xs b, xs inf, xs sup, xs comp, xs fallback,
        xs x, xs prev, xs val] := by
    funext i
    fin_cases i <;> rfl
  rw [atomicBooleanStepOperationFormula, ← asOperationFormula,
    OperationFormulaRealizes_asOperationFormula, hIndex]
  simp only [stepAt, Formula.realize_relabel, comp_cons, comp_nil]

private noncomputable def recursionAt (order : MembershipLanguage.BoundedFormula Empty 2)
    (b inf sup comp fallback d r g : α) : F α :=
  functionGraphAt d g ⊓ allOne fun i x ↦ (memAt x (i d)).imp
    (Formula.iExs (Fin 4)
      (predecessorSetAt (Sum.inl (i d)) (Sum.inl (i r)) (Sum.inl x) (Sum.inr 0) ⊓
        restrictionAt (Sum.inl (i g)) (Sum.inr 0) (Sum.inr 1) ⊓
        memAt (Sum.inr 3) (Sum.inl (i g)) ⊓ pairAt (Sum.inl x) (Sum.inr 2) (Sum.inr 3) ⊓
        stepAt order (Sum.inl (i b)) (Sum.inl (i inf)) (Sum.inl (i sup)) (Sum.inl (i comp))
          (Sum.inl (i fallback)) (Sum.inl x) (Sum.inr 1) (Sum.inr 2)))

private theorem realize_recursionAt (M : ZFCModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (xs : α → M.1.Carrier)
    (b inf sup comp fallback d r g : α) :
    (recursionAt order b inf sup comp fallback d r g).Realize xs ↔
      IsModelRelativeRecursionSolution M (xs d) (xs r) (xs g)
        ![xs b, xs inf, xs sup, xs comp, xs fallback]
        (atomicBooleanStepOperationFormula order) := by
  simp only [recursionAt, Formula.realize_inf, realize_allOne M.1, Formula.realize_imp,
    Formula.realize_iExs, realize_functionGraphAt M.1, realize_memAt M.1, realize_pairAt M.1,
    realize_predecessorSetAt M.1, realize_restrictionAt M.1, realize_stepAt M.1, Sum.elim_inl,
    Sum.elim_inr, IsModelRelativeRecursionSolution, and_assoc]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h x hx
    obtain ⟨w, hw⟩ := h x hx
    exact ⟨w 0, w 1, w 2, w 3, hw⟩
  · intro h x hx
    obtain ⟨preds, restricted, val, entry, hw⟩ := h x hx
    exact ⟨![preds, restricted, val, entry], hw⟩

/-- First-order formula for an encoded atomic value. Its free variables are the condition
carrier, the five recursion parameters, the two names and the value pair. -/
noncomputable def stageValueFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.Formula (Fin 9) :=
  Formula.iExs (Fin 6)
    (closureAt (Sum.inl 0) (Sum.inr 0) ⊓
      memAt (Sum.inl 6) (Sum.inr 0) ⊓ memAt (Sum.inl 7) (Sum.inr 0) ⊓
      pairDomainAt (Sum.inr 0) (Sum.inr 1) ⊓ dependencyAt (Sum.inr 1) (Sum.inr 2) ⊓
      relationOnAt (Sum.inr 1) (Sum.inr 2) ⊓ wfAt (Sum.inr 1) (Sum.inr 2) ⊓
      recursionAt order (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inl 4) (Sum.inl 5)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) ⊓
      pairAt (Sum.inl 6) (Sum.inl 7) (Sum.inr 4) ⊓ memAt (Sum.inr 4) (Sum.inr 1) ⊓
      memAt (Sum.inr 5) (Sum.inr 3) ⊓ pairAt (Sum.inr 4) (Sum.inl 8) (Sum.inr 5))

theorem realize_stageValueFormula (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier) (P : InternalPreorder M.1)
    (s t v : M.1.Carrier) :
    (stageValueFormula A.orderFormula).Realize
        ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, s, t, v] ↔
      IsAtomicBooleanStageValueCode M A fallback P s t v := by
  have hClosure (w : Fin 6 → M.1.Carrier) :=
    realize_closureAt M.1 P (Sum.elim
      ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, s, t, v] w)
      (Sum.inl 0) (Sum.inr 0) rfl
  simp only [stageValueFormula, Formula.realize_iExs, Formula.realize_inf, hClosure,
    realize_memAt M.1, realize_pairDomainAt M.1,
    realize_dependencyAt M.1, realize_relationOnAt M.1, realize_wfAt M.1, realize_recursionAt M,
    realize_pairAt M.1, Sum.elim_inl, Sum.elim_inr,
    IsAtomicBooleanStageValueCode, and_assoc]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, w 1, w 2, w 3, w 4, w 5, hw⟩
  · rintro ⟨d, q, r, g, n, e, h⟩
    exact ⟨![d, q, r, g, n, e], h⟩

/-- Read both coordinates of the encoded value of two internal names. -/
noncomputable def atomicCoordinatesFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.Formula (Fin 10) :=
  exOne fun i v ↦
    (stageValueFormula order).relabel ![i 0, i 1, i 2, i 3, i 4, i 5, i 6, i 7, v] ⊓
      pairAt (i 8) (i 9) v

theorem realize_atomicCoordinatesFormula (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier) (P : InternalPreorder M.1)
    (s t : InternalName P) (e m : M.1.Carrier) :
    (atomicCoordinatesFormula A.orderFormula).Realize
        ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback,
          s.1, t.1, e, m] ↔
      e = A.encode (atomicBooleanValuationOfNames M A fallback P s t).1 ∧
      m = A.encode (atomicBooleanValuationOfNames M A fallback P s t).2 := by
  simp only [atomicCoordinatesFormula, realize_exOne M.1, Formula.realize_inf,
    Formula.realize_relabel, comp_cons, comp_nil, realize_pairAt M.1, Sum.elim_inl,
    Sum.elim_inr]
  constructor
  · rintro ⟨v, hStage, hPair⟩
    have hv := atomicBooleanStageValueCode_unique M A fallback P s.1 t.1 v
      (atomicBooleanStageValueCodeOfNames M A fallback P s t)
      ((realize_stageValueFormula M A fallback P s.1 t.1 v).mp hStage)
      (atomicBooleanStageValueCodeOfNames_spec M A fallback P s t)
    rw [hv] at hPair
    exact NameRankFormula.zfcModel_kuratowskiPair_injective M hPair
      (atomicBooleanValuationOfNames_spec M A fallback P s t)
  · rintro ⟨rfl, rfl⟩
    exact ⟨atomicBooleanStageValueCodeOfNames M A fallback P s t,
      (realize_stageValueFormula M A fallback P s.1 t.1 _).mpr
        (atomicBooleanStageValueCodeOfNames_spec M A fallback P s t),
      atomicBooleanValuationOfNames_spec M A fallback P s t⟩

/-- Select the equality coordinate (`false`) or the membership coordinate (`true`). -/
noncomputable def atomicCoordinateFormula (order : MembershipLanguage.BoundedFormula Empty 2)
    (isMembership : Bool) : MembershipLanguage.Formula (Fin 9) :=
  exOne fun i other ↦ (atomicCoordinatesFormula order).relabel
    ![i 0, i 1, i 2, i 3, i 4, i 5, i 6, i 7,
      if isMembership then other else i 8, if isMembership then i 8 else other]

theorem realize_atomicCoordinateFormula (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier) (P : InternalPreorder M.1)
    (s t : InternalName P) (x : M.1.Carrier) (isMembership : Bool) :
    (atomicCoordinateFormula A.orderFormula isMembership).Realize
        ![P.conditions, A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
          fallback, s.1, t.1, x] ↔
      x = A.encode (if isMembership then (atomicBooleanValuationOfNames M A fallback P s t).2
        else (atomicBooleanValuationOfNames M A fallback P s t).1) := by
  cases isMembership <;>
    simp [atomicCoordinateFormula, realize_exOne M.1, Formula.realize_relabel, comp_cons,
      comp_nil, realize_atomicCoordinatesFormula M A fallback P s t]

/-- Existentially bind the name in a value formula. The parameter at `p` codes the
condition set. The last remaining variable represents a possible Boolean output. -/
noncomputable def nameRangeFormula {n : ℕ} (p : Fin n)
    (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit)) :
    MembershipLanguage.Formula (Fin (n + 1)) :=
  exOne fun i name ↦
    NameFormula.internalName.relabel ![i p.castSucc, name] ⊓
    body.relabel (Sum.elim (Sum.elim (i ∘ Fin.castSucc) (fun _ ↦ name))
      (fun _ ↦ i (Fin.last n)))

theorem realize_nameRangeFormula {n : ℕ} (M : MembershipModel) (P : InternalPreorder M)
    (p : Fin n) (params : Fin n → M.Carrier) (hp : params p = P.conditions)
    (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit)) (x : M.Carrier) :
    (nameRangeFormula p body).Realize (Fin.snoc params x) ↔
      ∃ s : InternalName P,
        body.Realize (Sum.elim (Sum.elim params (fun _ ↦ s.1)) (fun _ ↦ x)) := by
  simp only [nameRangeFormula, realize_exOne M, Formula.realize_inf, Formula.realize_relabel,
    comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, hp,
    NameFormula.realizes_internalName_iff P]
  have hAssignment (s : M.Carrier) :
      Sum.elim (Fin.snoc params x) (fun _ : Unit ↦ s) ∘
          Sum.elim (Sum.elim (Sum.inl ∘ Fin.castSucc) (fun _ : Unit ↦ Sum.inr ()))
            (fun _ : Unit ↦ Sum.inl (Fin.last n)) =
        Sum.elim (Sum.elim params (fun _ : Unit ↦ s)) (fun _ : Unit ↦ x) := by
    funext j
    rcases j with (j | j) | j <;> simp [Function.comp_def]
  simp only [hAssignment]
  exact ⟨fun ⟨s, hs, hφ⟩ ↦ ⟨⟨s, hs⟩, hφ⟩, fun ⟨s, hφ⟩ ↦ ⟨s.1, s.2, hφ⟩⟩

/-- The range of a definable Boolean valuation on names has a code in the ground model.
Internal completeness gives a greatest lower bound for that entire range. -/
theorem zfcModel_nameRangeInfimum {n : ℕ} (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (P : InternalPreorder M.1)
    (p : Fin n) (params : Fin n → M.1.Carrier) (hp : params p = P.conditions)
    (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit)) (value : InternalName P → B)
    (hBody : ∀ s b, body.Realize (Sum.elim (Sum.elim params (fun _ ↦ (s : InternalName P).1))
      (fun _ ↦ A.encode b)) ↔ value s = b) :
    ∃ X i, A.IsSubsetCode X ∧ A.IsInfimumCode X i ∧
      (∀ b, M.1.mem (A.encode b) X ↔ b ∈ Set.range value) ∧ IsGLB (Set.range value) i := by
  obtain ⟨X, i, hX, hi, hmem⟩ := A.zfcModel_booleanInfimumOfFormula M
    (nameRangeFormula p body) params
  have hRange (b : B) : M.1.mem (A.encode b) X ↔ b ∈ Set.range value := by
    rw [hmem b, realize_nameRangeFormula M.1 P p params hp body]
    exact exists_congr (fun s ↦ hBody s b)
  refine ⟨X, i, hX, hi, hRange, ?_⟩
  exact ⟨fun b hb ↦ hi.1 b ((hRange b).mpr hb),
    fun b hb ↦ hi.2 b (fun c hc ↦ hb ((hRange c).mp hc))⟩

private noncomputable def lowerBoundAt {n : ℕ}
    (order : MembershipLanguage.BoundedFormula Empty 2)
    (range : F (Fin (n + 1))) (params : Fin n → α) (carrier b : α) : F α :=
  allOne fun i y ↦
    (memAt y (i carrier) ⊓ range.relabel (Fin.snoc (i ∘ params) y)).imp
      (boundedFormulaAt order ![i b, y])

private theorem realize_orderAt (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (xs : α → M.Carrier) (a b : α) :
    (boundedFormulaAt order ![a, b]).Realize xs ↔
      order.Realize (fun e ↦ nomatch e) ![xs a, xs b] := by
  rw [boundedFormulaAt_realizes M]
  change order.Realize _ (xs ∘ ![a, b]) ↔ _
  simp only [comp_cons, comp_nil]
  rfl

private theorem realize_lowerBoundAt {n : ℕ} (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (range : F (Fin (n + 1)))
    (xs : α → M.Carrier) (params : Fin n → α) (carrier b : α) :
    (lowerBoundAt order range params carrier b).Realize xs ↔
      ∀ y, M.mem y (xs carrier) → range.Realize (Fin.snoc (xs ∘ params) y) →
        order.Realize (fun e ↦ nomatch e) ![xs b, y] := by
  have hAssignment (y : M.Carrier) :
      Sum.elim xs (fun _ : Unit ↦ y) ∘ Fin.snoc (Sum.inl ∘ params) (Sum.inr ()) =
        Fin.snoc (xs ∘ params) y := by
    funext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [Function.comp_def]
  simp only [lowerBoundAt, realize_allOne M, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_relabel, realize_memAt M, realize_orderAt M, Sum.elim_inl,
    Sum.elim_inr, hAssignment, and_imp]

/-- A formula defining the universal value as the greatest lower bound of the name range.
The variable at `carrier` represents the Boolean carrier set. The output is the right summand. -/
noncomputable def universalValueFormula {n : ℕ}
    (order : MembershipLanguage.BoundedFormula Empty 2) (p carrier : Fin n)
    (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit)) :
    MembershipLanguage.Formula (Fin n ⊕ Unit) :=
  let range := nameRangeFormula p body
  memAt (Sum.inr ()) (Sum.inl carrier) ⊓ lowerBoundAt order range Sum.inl
    (Sum.inl carrier) (Sum.inr ()) ⊓
    allOne fun i y ↦
      (memAt y (i (Sum.inl carrier)) ⊓ lowerBoundAt order range (i ∘ Sum.inl)
        (i (Sum.inl carrier)) y).imp (boundedFormulaAt order ![y, i (Sum.inr ())])

/-- The universal formula holds exactly at an encoded greatest lower bound. -/
theorem realize_universalValueFormula {n : ℕ} (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (p carrier : Fin n)
    (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit))
    (params : Fin n → M.Carrier) (x : M.Carrier) :
    (universalValueFormula order p carrier body).Realize (Sum.elim params (fun _ ↦ x)) ↔
      M.mem x (params carrier) ∧
      (∀ z, M.mem z (params carrier) → (nameRangeFormula p body).Realize (Fin.snoc params z) →
        order.Realize (fun e ↦ nomatch e) ![x, z]) ∧
      ∀ y, M.mem y (params carrier) →
        (∀ z, M.mem z (params carrier) → (nameRangeFormula p body).Realize (Fin.snoc params z) →
          order.Realize (fun e ↦ nomatch e) ![y, z]) →
        order.Realize (fun e ↦ nomatch e) ![y, x] := by
  simp only [universalValueFormula, Formula.realize_inf, realize_memAt M, realize_lowerBoundAt M,
    realize_allOne M, Formula.realize_imp, realize_orderAt M, Sum.elim_inl, Sum.elim_inr,
    and_assoc, and_imp]
  rfl

section UniversalValue

variable {n : ℕ} (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (P : InternalPreorder M.1)
variable (p carrier : Fin n) (params : Fin n → M.1.Carrier)
variable (hp : params p = P.conditions) (hCarrier : params carrier = A.carrierCode)
variable (body : MembershipLanguage.Formula ((Fin n ⊕ Unit) ⊕ Unit)) (value : InternalName P → B)
variable (hBody : ∀ s b, body.Realize (Sum.elim (Sum.elim params (fun _ ↦ (s : InternalName P).1))
  (fun _ ↦ A.encode b)) ↔ value s = b)

include hp hCarrier hBody in
theorem realize_universalValueFormula_encode (b : B) :
    (universalValueFormula A.orderFormula p carrier body).Realize
      (Sum.elim params (fun _ ↦ A.encode b)) ↔ IsGLB (Set.range value) b := by
  have hOrder (a c : B) :
      A.orderFormula.Realize (fun e ↦ nomatch e) ![A.encode a, A.encode c] ↔ a ≤ c := by
    constructor
    · intro h
      obtain ⟨a', c', ha, hc, hLe⟩ := (A.orderFormula_correct _ _).mp h
      simpa only [A.encode_injective ha, A.encode_injective hc] using hLe
    · intro h
      exact (A.orderFormula_correct _ _).mpr ⟨a, c, rfl, rfl, h⟩
  have hLower (a : B) :
      (∀ z, M.1.mem z (params carrier) →
        (nameRangeFormula p body).Realize (Fin.snoc params z) →
          A.orderFormula.Realize (fun e ↦ nomatch e) ![A.encode a, z]) ↔
      a ∈ lowerBounds (Set.range value) := by
    constructor
    · intro h c hc
      have hRange := (realize_nameRangeFormula M.1 P p params hp body (A.encode c)).mpr
        (Exists.imp (fun s hs ↦ (hBody s c).mpr hs) hc)
      exact (hOrder a c).mp (h (A.encode c) (hCarrier ▸
        (A.encode_mem_iff _).mpr ⟨c, rfl⟩) hRange)
    · intro h z hz hr
      obtain ⟨c, rfl⟩ := (A.encode_mem_iff z).mp (hCarrier ▸ hz)
      obtain ⟨s, hs⟩ := (realize_nameRangeFormula M.1 P p params hp body _).mp hr
      exact (hOrder a c).mpr (h ⟨s, (hBody s c).mp hs⟩)
  rw [realize_universalValueFormula]
  constructor
  · rintro ⟨_, h, hGreatest⟩
    refine ⟨(hLower b).mp h, fun a ha ↦ (hOrder a b).mp ?_⟩
    exact hGreatest (A.encode a) (hCarrier ▸ (A.encode_mem_iff _).mpr ⟨a, rfl⟩)
      ((hLower a).mpr ha)
  · intro h
    refine ⟨hCarrier ▸ (A.encode_mem_iff _).mpr ⟨b, rfl⟩, (hLower b).mpr h.1, ?_⟩
    intro y hy hLowerY
    obtain ⟨a, rfl⟩ := (A.encode_mem_iff y).mp (hCarrier ▸ hy)
    exact (hOrder a b).mpr (h.2 ((hLower a).mp hLowerY))

include hp hCarrier hBody in
/-- The model codes the quantified range and the universal formula picks out its infimum. -/
theorem zfcModel_universalValueFormula :
    ∃ X i, A.IsSubsetCode X ∧ A.IsInfimumCode X i ∧
      (∀ b, M.1.mem (A.encode b) X ↔ b ∈ Set.range value) ∧
      ∀ x, (universalValueFormula A.orderFormula p carrier body).Realize
        (Sum.elim params (fun _ ↦ x)) ↔ x = A.encode i := by
  obtain ⟨X, i, hX, hi, hRange, hGLB⟩ :=
    zfcModel_nameRangeInfimum M A P p params hp body value hBody
  refine ⟨X, i, hX, hi, hRange, fun x ↦ ?_⟩
  constructor
  · intro hx
    have hxCarrier :=
      ((realize_universalValueFormula M.1 A.orderFormula p carrier body params x).mp hx).1
    obtain ⟨b, rfl⟩ := (A.encode_mem_iff x).mp (hCarrier ▸ hxCarrier)
    have hb := (realize_universalValueFormula_encode M A P p carrier params hp hCarrier body value
      hBody b).mp hx
    exact congrArg A.encode (le_antisymm (hGLB.2 hb.1) (hb.2 hGLB.1))
  · rintro rfl
    exact (realize_universalValueFormula_encode M A P p carrier params hp hCarrier body value
      hBody i).mpr hGLB

include hp hCarrier hBody in
/-- The universally quantified value is generic exactly when every body value is generic. -/
theorem zfcModel_universalValueFormula_generic (U : MGenericUltrafilter M A) :
    ∃ i, (∀ x, (universalValueFormula A.orderFormula p carrier body).Realize
      (Sum.elim params (fun _ ↦ x)) ↔ x = A.encode i) ∧
      (i ∈ U.1.carrier ↔ ∀ s : InternalName P, value s ∈ U.1.carrier) := by
  obtain ⟨X, i, _, hi, hRange, hDef⟩ :=
    zfcModel_universalValueFormula M A P p carrier params hp hCarrier body value hBody
  have hGeneric := AtomicBooleanQuotientExtensionality.genericInfimum_mem_iff M A U X i hi
  refine ⟨i, hDef, hGeneric.trans ?_⟩
  constructor
  · intro h s
    exact h (value s) ((hRange _).mpr ⟨s, rfl⟩)
  · intro h b hb
    obtain ⟨s, rfl⟩ := (hRange b).mp hb
    exact h s

end UniversalValue

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula

end
