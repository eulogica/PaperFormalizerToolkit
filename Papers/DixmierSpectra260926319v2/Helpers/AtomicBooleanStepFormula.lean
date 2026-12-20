module

public import Toolkit.Foundations.SetTheory.CorazzaForcing
public import Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

/-!
# Formula for Corazza's atomic Boolean recursion step

The formula below is assembled from the existing membership/equality term formulas and a
first-order least-upper/lower-bound clause based on the supplied coded Boolean order. Its free
context is five set-code parameters followed by (node, predecessor graph, output). The default
branch assigns an explicit output pair to a malformed node. This base module contains realization
and fixed-A totality lemmas plus the operation-formula definition. Semantic witness extraction,
fixed-A functionality, and packaging as Jech total-functionality live in
AtomicBooleanStepFunctionality; set-stage recursion and coherence remain downstream obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

abbrev Formula (α : Type*) := MembershipLanguage.Formula α
abbrev Term (α : Type*) := MembershipLanguage.Term α

/-- Membership atom in the finite-context membership language. -/
def memAt {α : Type*} (x y : Term α) : Formula α := membershipSymbol.formula₂ x y

/-- Insert the supplied Boolean-order formula at two selected coordinates. -/
def orderAt {α : Type*} (order : MembershipLanguage.BoundedFormula Empty 2)
    (indices : Fin 2 → α) : Formula α :=
  boundedFormulaAt order indices

/-- Formula saying that every element of `terms` belongs to the Boolean carrier. -/
def subsetBody : Formula (Fin 3 ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).imp
    (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))

noncomputable def subsetFormula : Formula (Fin 3) :=
  Formula.iAlls (Fin 1) subsetBody

/-- Formula saying that every term lies below the candidate supremum. -/
def supremumUpperBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3 ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).imp
    (orderAt order ![Sum.inr 0, Sum.inl 2])

noncomputable def supremumUpperFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  Formula.iAlls (Fin 1) (supremumUpperBody order)

/-- Inner body for the least-upper-bound clause, with free `(carrier,terms,value)`, an upper
bound `t`, and a universally quantified term `x`. -/
def supremumAllTermsBelowBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula ((Fin 3 ⊕ Fin 1) ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 1)))).imp
    (orderAt order ![Sum.inr 0, Sum.inl (Sum.inr 0)])

noncomputable def supremumAllTermsBelowFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : Formula (Fin 3 ⊕ Fin 1) :=
  Formula.iAlls (Fin 1) (supremumAllTermsBelowBody order)

/-- Formula saying that every Boolean-coded upper bound dominates the candidate supremum. -/
noncomputable def supremumLeastBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3 ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      supremumAllTermsBelowFormula order).imp
    (orderAt order ![Sum.inl 2, Sum.inr 0])

noncomputable def supremumLeastFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  Formula.iAlls (Fin 1) (supremumLeastBody order)

/-- First-order least-upper-bound formula on `(carrierCode, termsCode, valueCode)`. -/
noncomputable def supremumFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  subsetFormula ⊓
    (orderAt order ![2, 2] ⊓
      (supremumUpperFormula order ⊓ supremumLeastFormula order))

/-- Formula saying that the candidate infimum lies below every term. -/
def infimumLowerBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3 ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).imp
    (orderAt order ![Sum.inl 2, Sum.inr 0])

noncomputable def infimumLowerFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  Formula.iAlls (Fin 1) (infimumLowerBody order)

/-- Inner body for the greatest-lower-bound clause, with free `(carrier,terms,value)`, a lower
bound `t`, and a universally quantified term `x`. -/
def infimumAllTermsAboveBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula ((Fin 3 ⊕ Fin 1) ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inl 1)))).imp
    (orderAt order ![Sum.inl (Sum.inr 0), Sum.inr 0])

noncomputable def infimumAllTermsAboveFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : Formula (Fin 3 ⊕ Fin 1) :=
  Formula.iAlls (Fin 1) (infimumAllTermsAboveBody order)

/-- Formula saying that every Boolean-coded lower bound is below the candidate infimum. -/
noncomputable def infimumGreatestBody (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3 ⊕ Fin 1) :=
  (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      infimumAllTermsAboveFormula order).imp
    (orderAt order ![Sum.inr 0, Sum.inl 2])

noncomputable def infimumGreatestFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  Formula.iAlls (Fin 1) (infimumGreatestBody order)

/-- First-order greatest-lower-bound formula on `(carrierCode, termsCode, valueCode)`. -/
noncomputable def infimumFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    Formula (Fin 3) :=
  subsetFormula ⊓
    (orderAt order ![2, 2] ⊓
      (infimumLowerFormula order ⊓ infimumGreatestFormula order))

/-- The carrier-subset clause has its expected membership semantics. -/
theorem subsetFormula_realizes (M : MembershipModel) (C X q : M.Carrier) :
    subsetFormula.Realize ![C, X, q] ↔ ∀ x, M.mem x X → M.mem x C := by
  simp [subsetFormula, subsetBody, memAt, MembershipModel.relMap_membership]
  constructor
  · intro h x hx
    exact h (fun _ => x) hx
  · intro h i hi
    exact h (i 0) hi

/-- The supremum upper-bound clause is exactly the order formula on each coded term. -/
theorem supremumUpperFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (supremumUpperFormula order).Realize ![C, X, v] ↔
      ∀ x, M.mem x X →
        order.Realize (fun e => nomatch e) ![x, v] := by
  simp [supremumUpperFormula, supremumUpperBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership]
  constructor
  · intro h x hx
    have h' := h (fun (_ : Fin 1) => x) hx
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] (fun (_ : Fin 1) => x)
          (![Sum.inr (0 : Fin 1), Sum.inl (2 : Fin 3)] j)) = ![x, v] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] i
          (![Sum.inr (0 : Fin 1), Sum.inl (2 : Fin 3)] j)) = ![i 0, v] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The inner universal in the least-upper-bound clause is indexed by the actual terms. -/
theorem supremumAllTermsBelowFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier)
    (t : Fin 1 → M.Carrier) :
    (supremumAllTermsBelowFormula order).Realize (Sum.elim ![C, X, v] t) ↔
      ∀ x, M.mem x X →
        order.Realize (fun e => nomatch e) ![x, t 0] := by
  simp [supremumAllTermsBelowFormula, supremumAllTermsBelowBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership]
  constructor
  · intro h x hx
    have h' := h (fun (_ : Fin 1) => x) hx
    have hmap :
        (fun j : Fin 2 => Sum.elim (Sum.elim ![C, X, v] t)
          (fun (_ : Fin 1) => x)
          (![Sum.inr (0 : Fin 1), Sum.inl (Sum.inr (0 : Fin 1))] j)) =
            ![x, t 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim (Sum.elim ![C, X, v] t) i
          (![Sum.inr (0 : Fin 1), Sum.inl (Sum.inr (0 : Fin 1))] j)) =
            ![i 0, t 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The greatest-upper-bound clause is the expected order implication. -/
theorem supremumLeastFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (supremumLeastFormula order).Realize ![C, X, v] ↔
      ∀ t, (M.mem t C ∧
        (∀ x, M.mem x X →
          order.Realize (fun e => nomatch e) ![x, t])) →
            order.Realize (fun e => nomatch e) ![v, t] := by
  simp [supremumLeastFormula, supremumLeastBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership,
    supremumAllTermsBelowFormula_realizes]
  constructor
  · intro h t ht
    have h' := h (fun (_ : Fin 1) => t) ht
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] (fun (_ : Fin 1) => t)
          (![Sum.inl (2 : Fin 3), Sum.inr (0 : Fin 1)] j)) = ![v, t] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] i
          (![Sum.inl (2 : Fin 3), Sum.inr (0 : Fin 1)] j)) = ![v, i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The repeated-value order test expresses that the candidate code lies in the Boolean carrier
when order is a correct coded preorder. -/
theorem supremumOrderAtValue_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (orderAt order ![2, 2]).Realize ![C, X, v] ↔
      order.Realize (fun e => nomatch e) ![v, v] := by
  rw [orderAt, boundedFormulaAt_realizes]
  have hmap :
      (fun i : Fin 2 => ![C, X, v] (![2, 2] i)) = ![v, v] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  exact ⟨fun h => hmap ▸ h, fun h => hmap.symm ▸ h⟩

/-- Exact formula-level meaning of the least-upper-bound syntax, before interpreting the
order formula as an external Boolean order. -/
theorem supremumFormula_realizes_order (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (supremumFormula order).Realize ![C, X, v] ↔
      (∀ x, M.mem x X → M.mem x C) ∧
      (order.Realize (fun e => nomatch e) ![v, v] ∧
        ((∀ x, M.mem x X →
            order.Realize (fun e => nomatch e) ![x, v]) ∧
          ∀ t, (M.mem t C ∧
            (∀ x, M.mem x X →
              order.Realize (fun e => nomatch e) ![x, t])) →
                order.Realize (fun e => nomatch e) ![v, t])) := by
  simp only [supremumFormula, Formula.realize_inf,
    subsetFormula_realizes, supremumOrderAtValue_realizes,
    supremumUpperFormula_realizes, supremumLeastFormula_realizes]
/-- Interpreting the coded order as a Boolean order turns the formula into exactly the
model-coded supremum predicate. Reflexivity of the order test supplies an encoding of the
candidate value. -/
theorem supremumFormula_realizes {B : Type v} [BooleanAlgebra B]
    (M : ZFCModel) (A : MCompleteBooleanAlgebra M B)
    (terms valueCode : M.1.Carrier) :
    (supremumFormula A.orderFormula).Realize
        ![A.carrierCode, terms, valueCode] ↔
      A.IsSubsetCode terms ∧
        ∃ s, A.encode s = valueCode ∧ A.IsSupremumCode terms s := by
  rw [supremumFormula_realizes_order]
  constructor
  · rintro ⟨hSubset, hRef, hUpper, hLeast⟩
    obtain ⟨s, t, hs, ht, hst⟩ :=
      (A.orderFormula_correct valueCode valueCode).mp hRef
    have hstCode : s = t := A.encode_injective (hs.trans ht.symm)
    subst t
    refine ⟨hSubset, s, hs, ?_⟩
    constructor
    · intro b hb
      obtain ⟨b', c', hb', hc', hbc⟩ :=
        (A.orderFormula_correct (A.encode b) valueCode).mp (hUpper (A.encode b) hb)
      have hbEq : b' = b := A.encode_injective hb'
      have hcEq : c' = s := A.encode_injective (hc'.trans hs.symm)
      subst b'
      subst c'
      exact hbc
    · intro t ht
      have htCarrier : M.1.mem (A.encode t) A.carrierCode :=
        (A.encode_mem_iff (A.encode t)).2 ⟨t, rfl⟩
      have hUpperCode : ∀ x, M.1.mem x terms →
          A.orderFormula.Realize (fun e => nomatch e) ![x, A.encode t] := by
        intro x hx
        have hxCarrier := hSubset x hx
        obtain ⟨b, hbCode⟩ := (A.encode_mem_iff x).mp hxCarrier
        have hbTerms : M.1.mem (A.encode b) terms := by
          rw [hbCode]
          exact hx
        exact (A.orderFormula_correct x (A.encode t)).2
          ⟨b, t, hbCode, rfl, ht b hbTerms⟩
      obtain ⟨b, c, hb, hc, hbc⟩ :=
        (A.orderFormula_correct valueCode (A.encode t)).mp
          (hLeast (A.encode t) ⟨htCarrier, hUpperCode⟩)
      have hbEq : b = s := A.encode_injective (hb.trans hs.symm)
      have hcEq : c = t := A.encode_injective hc
      subst b
      subst c
      exact hbc
  · rintro ⟨hSubset, s, hs, hSup⟩
    refine ⟨hSubset, ?_, ?_, ?_⟩
    · exact (A.orderFormula_correct valueCode valueCode).2
        ⟨s, s, hs, hs, le_rfl⟩
    · intro x hx
      have hxCarrier := hSubset x hx
      obtain ⟨b, hbCode⟩ := (A.encode_mem_iff x).mp hxCarrier
      have hbTerms : M.1.mem (A.encode b) terms := by
        rw [hbCode]
        exact hx
      exact (A.orderFormula_correct x valueCode).2
        ⟨b, s, hbCode, hs, hSup.1 b hbTerms⟩
    · intro t ht
      obtain ⟨tCode, htCode⟩ := (A.encode_mem_iff t).mp ht.1
      have hUpperCode : ∀ b, M.1.mem (A.encode b) terms → b ≤ tCode := by
        intro b hb
        obtain ⟨b', c', hb', hc', hbc⟩ :=
          (A.orderFormula_correct (A.encode b) t).mp (ht.2 (A.encode b) hb)
        have hbEq : b' = b := A.encode_injective hb'
        have hcEq : c' = tCode := A.encode_injective (hc'.trans htCode.symm)
        subst b'
        subst c'
        exact hbc
      have hst := hSup.2 tCode hUpperCode
      exact (A.orderFormula_correct valueCode t).2
        ⟨s, tCode, hs, htCode, hst⟩
/-- The infimum lower-bound clause is exactly the order formula on each coded term. -/
theorem infimumLowerFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (infimumLowerFormula order).Realize ![C, X, v] ↔
      ∀ x, M.mem x X →
        order.Realize (fun e => nomatch e) ![v, x] := by
  simp [infimumLowerFormula, infimumLowerBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership]
  constructor
  · intro h x hx
    have h' := h (fun (_ : Fin 1) => x) hx
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] (fun (_ : Fin 1) => x)
          (![Sum.inl (2 : Fin 3), Sum.inr (0 : Fin 1)] j)) = ![v, x] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] i
          (![Sum.inl (2 : Fin 3), Sum.inr (0 : Fin 1)] j)) = ![v, i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The inner universal in the greatest-lower-bound clause is indexed by the terms. -/
theorem infimumAllTermsAboveFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier)
    (t : Fin 1 → M.Carrier) :
    (infimumAllTermsAboveFormula order).Realize (Sum.elim ![C, X, v] t) ↔
      ∀ x, M.mem x X →
        order.Realize (fun e => nomatch e) ![t 0, x] := by
  simp [infimumAllTermsAboveFormula, infimumAllTermsAboveBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership]
  constructor
  · intro h x hx
    have h' := h (fun (_ : Fin 1) => x) hx
    have hmap :
        (fun j : Fin 2 => Sum.elim (Sum.elim ![C, X, v] t)
          (fun (_ : Fin 1) => x)
          (![Sum.inl (Sum.inr (0 : Fin 1)), Sum.inr (0 : Fin 1)] j)) =
            ![t 0, x] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim (Sum.elim ![C, X, v] t) i
          (![Sum.inl (Sum.inr (0 : Fin 1)), Sum.inr (0 : Fin 1)] j)) =
            ![t 0, i 0] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The greatest-lower-bound clause is the expected order implication. -/
theorem infimumGreatestFormula_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (infimumGreatestFormula order).Realize ![C, X, v] ↔
      ∀ t, (M.mem t C ∧
        (∀ x, M.mem x X →
          order.Realize (fun e => nomatch e) ![t, x])) →
            order.Realize (fun e => nomatch e) ![t, v] := by
  simp [infimumGreatestFormula, infimumGreatestBody, memAt, orderAt,
    boundedFormulaAt_realizes, MembershipModel.relMap_membership,
    infimumAllTermsAboveFormula_realizes]
  constructor
  · intro h t ht
    have h' := h (fun (_ : Fin 1) => t) ht
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] (fun (_ : Fin 1) => t)
          (![Sum.inr (0 : Fin 1), Sum.inl (2 : Fin 3)] j)) = ![t, v] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    exact hmap ▸ h'
  · intro h i hi
    have hmap :
        (fun j : Fin 2 => Sum.elim ![C, X, v] i
          (![Sum.inr (0 : Fin 1), Sum.inl (2 : Fin 3)] j)) = ![i 0, v] := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
    have h' := h (i 0) hi
    exact hmap.symm ▸ h'

/-- The repeated-value order test expresses that the candidate code lies in the Boolean carrier. -/
theorem infimumOrderAtValue_realizes (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (orderAt order ![2, 2]).Realize ![C, X, v] ↔
      order.Realize (fun e => nomatch e) ![v, v] := by
  rw [orderAt, boundedFormulaAt_realizes]
  have hmap :
      (fun i : Fin 2 => ![C, X, v] (![2, 2] i)) = ![v, v] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  exact ⟨fun h => hmap ▸ h, fun h => hmap.symm ▸ h⟩

/-- Exact formula-level meaning of the greatest-lower-bound syntax, before interpreting the
order formula as an external Boolean order. -/
theorem infimumFormula_realizes_order (M : MembershipModel)
    (order : MembershipLanguage.BoundedFormula Empty 2) (C X v : M.Carrier) :
    (infimumFormula order).Realize ![C, X, v] ↔
      (∀ x, M.mem x X → M.mem x C) ∧
      (order.Realize (fun e => nomatch e) ![v, v] ∧
        ((∀ x, M.mem x X →
            order.Realize (fun e => nomatch e) ![v, x]) ∧
          ∀ t, (M.mem t C ∧
            (∀ x, M.mem x X →
              order.Realize (fun e => nomatch e) ![t, x])) →
                order.Realize (fun e => nomatch e) ![t, v])) := by
  simp only [infimumFormula, Formula.realize_inf,
    subsetFormula_realizes, infimumOrderAtValue_realizes,
    infimumLowerFormula_realizes, infimumGreatestFormula_realizes]
/-- Interpreting the coded order as a Boolean order turns the formula into exactly the
model-coded infimum predicate. Reflexivity of the order test supplies an encoding of the
candidate value. -/
theorem infimumFormula_realizes {B : Type v} [BooleanAlgebra B]
    (M : ZFCModel) (A : MCompleteBooleanAlgebra M B)
    (terms valueCode : M.1.Carrier) :
    (infimumFormula A.orderFormula).Realize
        ![A.carrierCode, terms, valueCode] ↔
      A.IsSubsetCode terms ∧
        ∃ s, A.encode s = valueCode ∧ A.IsInfimumCode terms s := by
  rw [infimumFormula_realizes_order]
  constructor
  · rintro ⟨hSubset, hRef, hLower, hGreatest⟩
    obtain ⟨s, t, hs, ht, hst⟩ :=
      (A.orderFormula_correct valueCode valueCode).mp hRef
    have hstCode : s = t := A.encode_injective (hs.trans ht.symm)
    subst t
    refine ⟨hSubset, s, hs, ?_⟩
    constructor
    · intro b hb
      obtain ⟨b', c', hb', hc', hbc⟩ :=
        (A.orderFormula_correct valueCode (A.encode b)).mp
          (hLower (A.encode b) hb)
      have hbEq : b' = s := A.encode_injective (hb'.trans hs.symm)
      have hcEq : c' = b := A.encode_injective hc'
      subst b'
      subst c'
      exact hbc
    · intro t ht
      have htCarrier : M.1.mem (A.encode t) A.carrierCode :=
        (A.encode_mem_iff (A.encode t)).2 ⟨t, rfl⟩
      have hLowerCode : ∀ x, M.1.mem x terms →
          A.orderFormula.Realize (fun e => nomatch e) ![A.encode t, x] := by
        intro x hx
        have hxCarrier := hSubset x hx
        obtain ⟨b, hbCode⟩ := (A.encode_mem_iff x).mp hxCarrier
        have hbTerms : M.1.mem (A.encode b) terms := by
          rw [hbCode]
          exact hx
        exact (A.orderFormula_correct (A.encode t) x).2
          ⟨t, b, rfl, hbCode, ht b hbTerms⟩
      obtain ⟨b, c, hb, hc, hbc⟩ :=
        (A.orderFormula_correct (A.encode t) valueCode).mp
          (hGreatest (A.encode t) ⟨htCarrier, hLowerCode⟩)
      have hbEq : b = t := A.encode_injective hb
      have hcEq : c = s := A.encode_injective (hc.trans hs.symm)
      subst b
      subst c
      exact hbc
  · rintro ⟨hSubset, s, hs, hInf⟩
    refine ⟨hSubset, ?_, ?_, ?_⟩
    · exact (A.orderFormula_correct valueCode valueCode).2
        ⟨s, s, hs, hs, le_rfl⟩
    · intro x hx
      have hxCarrier := hSubset x hx
      obtain ⟨b, hbCode⟩ := (A.encode_mem_iff x).mp hxCarrier
      have hbTerms : M.1.mem (A.encode b) terms := by
        rw [hbCode]
        exact hx
      exact (A.orderFormula_correct valueCode x).2
        ⟨s, b, hs, hbCode, hInf.1 b hbTerms⟩
    · intro t ht
      obtain ⟨tCode, htCode⟩ := (A.encode_mem_iff t).mp ht.1
      have hLowerCode : ∀ b, M.1.mem (A.encode b) terms → tCode ≤ b := by
        intro b hb
        obtain ⟨b', c', hb', hc', hbc⟩ :=
          (A.orderFormula_correct t (A.encode b)).mp (ht.2 (A.encode b) hb)
        have hbEq : b' = tCode := A.encode_injective (hb'.trans htCode.symm)
        have hcEq : c' = b := A.encode_injective hc'
        subst b'
        subst c'
        exact hbc
      have hts := hInf.2 tCode hLowerCode
      exact (A.orderFormula_correct t valueCode).2
        ⟨tCode, s, htCode, hs, hts⟩
/-- Formula equivalence expressed as the conjunction of its two implications. -/
def iffFormula {α : Type*} (left right : Formula α) : Formula α :=
  left.imp right ⊓ right.imp left

def membershipTermSetMap : Fin 6 → Fin 6 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inr 0]

/-- A code for the full membership-term set: its members are exactly the Boolean terms selected
by membershipTermFormula. -/
noncomputable def membershipTermSetBody : Formula (Fin 6 ⊕ Fin 1) :=
  iffFormula
    (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 5)))
    (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2)) ⊓
      membershipTermFormula.relabel membershipTermSetMap)

noncomputable def membershipTermSetFormula : Formula (Fin 6) :=
  Formula.iAlls (Fin 1) membershipTermSetBody

def equalityImplicationTermSetMap : Fin 7 → Fin 7 ⊕ Fin 1 :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0]

/-- A code for the full equality-implication term set, with exact membership given by
equalityImplicationFormula. -/
noncomputable def equalityImplicationTermSetBody : Formula (Fin 7 ⊕ Fin 1) :=
  iffFormula
    (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 6)))
    (memAt (Term.var (Sum.inr 0)) (Term.var (Sum.inl 2)) ⊓
      equalityImplicationFormula.relabel equalityImplicationTermSetMap)

noncomputable def equalityImplicationTermSetFormula : Formula (Fin 7) :=
  Formula.iAlls (Fin 1) equalityImplicationTermSetBody
/-- The membership-term set formula realizes the separated subset of the Boolean carrier on
all elements of M, not only on externally encoded Boolean values. -/
theorem membershipTermSetBody_realizes (M : MembershipModel)
    (tau sigma carrierCode previousValues infGraph termsCode : M.Carrier)
    (term : Fin 1 → M.Carrier) :
    membershipTermSetBody.Realize
        (Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termsCode] term) ↔
      (M.mem (term 0) termsCode ↔
        (M.mem (term 0) carrierCode ∧
          IsMembershipTerm M tau sigma carrierCode previousValues infGraph (term 0))) := by
  have hmap :
      (Sum.elim ![tau, sigma, carrierCode, previousValues, infGraph, termsCode] term) ∘
        membershipTermSetMap =
          ![tau, sigma, carrierCode, previousValues, infGraph, term 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ j => exact Fin.elim0 j
  simp only [membershipTermSetBody, iffFormula, Formula.realize_inf,
    Formula.realize_imp, memAt, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.relMap_membership,
    Formula.realize_relabel]
  rw [hmap, membershipTermFormula_realizes]
  change ((M.mem (term 0) termsCode →
      (M.mem (term 0) carrierCode ∧
        IsMembershipTerm M tau sigma carrierCode previousValues infGraph (term 0))) ∧
    ((M.mem (term 0) carrierCode ∧
      IsMembershipTerm M tau sigma carrierCode previousValues infGraph (term 0)) →
      M.mem (term 0) termsCode)) ↔
    (M.mem (term 0) termsCode ↔
      (M.mem (term 0) carrierCode ∧
        IsMembershipTerm M tau sigma carrierCode previousValues infGraph (term 0)))
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The membership-term set formula characterizes membership for every carrier element. -/
theorem membershipTermSetFormula_realizes (M : MembershipModel)
    (tau sigma carrierCode previousValues infGraph termsCode : M.Carrier) :
    membershipTermSetFormula.Realize
        ![tau, sigma, carrierCode, previousValues, infGraph, termsCode] ↔
      ∀ term, M.mem term termsCode ↔
        (M.mem term carrierCode ∧
          IsMembershipTerm M tau sigma carrierCode previousValues infGraph term) := by
  simp only [membershipTermSetFormula, Formula.realize_iAlls,
    membershipTermSetBody_realizes]
  constructor
  · intro h term
    exact h (fun _ => term)
  · intro h i
    exact h (i 0)

/-- The equality-implication term set formula realizes the separated subset of the Boolean
carrier on all elements of M. -/
theorem equalityImplicationTermSetBody_realizes (M : MembershipModel)
    (sigma tau carrierCode previousValues complGraph supGraph termsCode : M.Carrier)
    (term : Fin 1 → M.Carrier) :
    equalityImplicationTermSetBody.Realize
        (Sum.elim
          ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termsCode] term) ↔
      (M.mem (term 0) termsCode ↔
        (M.mem (term 0) carrierCode ∧
          IsEqualityImplicationTerm M sigma tau carrierCode previousValues
            complGraph supGraph (term 0))) := by
  have hmap :
      (Sum.elim
          ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termsCode] term) ∘
        equalityImplicationTermSetMap =
          ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, term 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact Fin.elim0 j
  simp only [equalityImplicationTermSetBody, iffFormula, Formula.realize_inf,
    Formula.realize_imp, memAt, Formula.realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.relMap_membership,
    Formula.realize_relabel]
  rw [hmap, equalityImplicationFormula_realizes]
  change ((M.mem (term 0) termsCode →
      (M.mem (term 0) carrierCode ∧
        IsEqualityImplicationTerm M sigma tau carrierCode previousValues complGraph supGraph
          (term 0))) ∧
    ((M.mem (term 0) carrierCode ∧
      IsEqualityImplicationTerm M sigma tau carrierCode previousValues complGraph supGraph
        (term 0)) → M.mem (term 0) termsCode)) ↔
    (M.mem (term 0) termsCode ↔
      (M.mem (term 0) carrierCode ∧
        IsEqualityImplicationTerm M sigma tau carrierCode previousValues complGraph supGraph
          (term 0)))
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The equality-implication term set formula characterizes membership for every carrier element. -/
theorem equalityImplicationTermSetFormula_realizes (M : MembershipModel)
    (sigma tau carrierCode previousValues complGraph supGraph termsCode : M.Carrier) :
    equalityImplicationTermSetFormula.Realize
        ![sigma, tau, carrierCode, previousValues, complGraph, supGraph, termsCode] ↔
      ∀ term, M.mem term termsCode ↔
        (M.mem term carrierCode ∧
          IsEqualityImplicationTerm M sigma tau carrierCode previousValues
            complGraph supGraph term) := by
  simp only [equalityImplicationTermSetFormula, Formula.realize_iAlls,
    equalityImplicationTermSetBody_realizes]
  constructor
  · intro h term
    exact h (fun _ => term)
  · intro h i
    exact h (i 0)
/-- An encoded term-set code whose encoded members satisfy `predicate` is exactly the guarded
subset of the Boolean carrier. This extends the encoded-element characterization to every element
of the model using `encode_mem_iff`. -/
theorem termSet_allElements_realizes
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (terms : M.1.Carrier)
    (predicate : M.1.Carrier → Prop)
    (hSubset : A.IsSubsetCode terms)
    (hEncoded : ∀ b, M.1.mem (A.encode b) terms ↔ predicate (A.encode b)) :
    ∀ x, M.1.mem x terms ↔ M.1.mem x A.carrierCode ∧ predicate x := by
  intro x
  constructor
  · intro hx
    have hxCarrier := hSubset x hx
    obtain ⟨b, hb⟩ := (A.encode_mem_iff x).mp hxCarrier
    have hxTerms : M.1.mem (A.encode b) terms := by simpa [hb] using hx
    have hbPredicate : predicate (A.encode b) := (hEncoded b).mp hxTerms
    have hxPredicate : predicate x := by simpa [hb] using hbPredicate
    exact ⟨hxCarrier, hxPredicate⟩
  · rintro ⟨hxCarrier, hxPredicate⟩
    obtain ⟨b, hb⟩ := (A.encode_mem_iff x).mp hxCarrier
    have hbPredicate : predicate (A.encode b) := by simpa [hb] using hxPredicate
    have hbTerms : M.1.mem (A.encode b) terms := (hEncoded b).2 hbPredicate
    simpa [hb] using hbTerms
abbrev StepFree := Fin 8
abbrev StepWitness := Fin 9
abbrev StepContext := StepFree ⊕ StepWitness

def stepNodePairMap : Fin 3 → StepContext :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 5]

def stepMembershipTermMap : Fin 6 → StepContext :=
  ![Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 6, Sum.inl 1, Sum.inr 2]

def stepMembershipSupremumMap : Fin 3 → StepContext :=
  ![Sum.inl 0, Sum.inr 2, Sum.inr 3]

def stepEqualityLeftTermMap : Fin 7 → StepContext :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 6, Sum.inl 3, Sum.inl 2, Sum.inr 4]

def stepEqualityLeftInfimumMap : Fin 3 → StepContext :=
  ![Sum.inl 0, Sum.inr 4, Sum.inr 5]

def stepEqualityRightTermMap : Fin 7 → StepContext :=
  ![Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 6, Sum.inl 3, Sum.inl 2, Sum.inr 6]

def stepEqualityRightInfimumMap : Fin 3 → StepContext :=
  ![Sum.inl 0, Sum.inr 6, Sum.inr 7]

def stepEqualityMeetMap : Fin 4 → StepContext :=
  ![Sum.inl 1, Sum.inr 5, Sum.inr 7, Sum.inr 8]

def stepOutputPairMap : Fin 3 → StepContext :=
  ![Sum.inr 8, Sum.inr 3, Sum.inl 7]

/-- The witness formula for a pair node. Free variables are five model-code parameters followed
by `(node, predecessor restriction, output)`; witnesses are the two names, three term sets, the
membership supremum, two equality infima, and their meet. -/
noncomputable def atomicStepWitnessFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : Formula StepContext :=
  NameFormula.kuratowskiPair.relabel stepNodePairMap ⊓
    (membershipTermSetFormula.relabel stepMembershipTermMap ⊓
      ((supremumFormula order).relabel stepMembershipSupremumMap) ⊓
        (equalityImplicationTermSetFormula.relabel stepEqualityLeftTermMap ⊓
          ((infimumFormula order).relabel stepEqualityLeftInfimumMap) ⊓
            (equalityImplicationTermSetFormula.relabel stepEqualityRightTermMap ⊓
              ((infimumFormula order).relabel stepEqualityRightInfimumMap) ⊓
                (binaryGraphFormula.relabel stepEqualityMeetMap ⊓
                  NameFormula.kuratowskiPair.relabel stepOutputPairMap))))

/-- Semantic reading of the witnesses in the valid-pair atomic step formula. The three term-set
codes are characterized on all model elements, with an explicit Boolean-carrier guard. -/
def AtomicStepWitnessData (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (node previousValues output sigma tau membershipTerms membershipValue leftTerms leftInf
      rightTerms rightInf equalityMeetCode : M.1.Carrier) : Prop :=
  IsKuratowskiPair M.1 sigma tau node ∧
    ((∀ term, M.1.mem term membershipTerms ↔
        (M.1.mem term A.carrierCode ∧
          IsMembershipTerm M.1 tau sigma A.carrierCode previousValues A.infGraph term)) ∧
      (A.IsSubsetCode membershipTerms ∧
        ∃ s, A.encode s = membershipValue ∧ A.IsSupremumCode membershipTerms s)) ∧
    ((∀ term, M.1.mem term leftTerms ↔
        (M.1.mem term A.carrierCode ∧
          IsEqualityImplicationTerm M.1 sigma tau A.carrierCode previousValues
            A.complGraph A.supGraph term)) ∧
      (A.IsSubsetCode leftTerms ∧
        ∃ s, A.encode s = leftInf ∧ A.IsInfimumCode leftTerms s)) ∧
    ((∀ term, M.1.mem term rightTerms ↔
        (M.1.mem term A.carrierCode ∧
          IsEqualityImplicationTerm M.1 tau sigma A.carrierCode previousValues
            A.complGraph A.supGraph term)) ∧
      (A.IsSubsetCode rightTerms ∧
        ∃ s, A.encode s = rightInf ∧ A.IsInfimumCode rightTerms s)) ∧
    (IsBinaryGraphEntry M.1 A.infGraph leftInf rightInf equalityMeetCode ∧
      IsKuratowskiPair M.1 equalityMeetCode membershipValue output)

/-- A coded supremum of a fixed internal term set is unique. -/
theorem atomicStep_supremumCode_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (X : M.1.Carrier) {s t : B}
    (hs : A.IsSupremumCode X s) (ht : A.IsSupremumCode X t) : s = t := by
  exact le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

/-- A coded infimum of a fixed internal term set is unique. -/
theorem atomicStep_infimumCode_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (X : M.1.Carrier) {s t : B}
    (hs : A.IsInfimumCode X s) (ht : A.IsInfimumCode X t) : s = t := by
  exact le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

/-- The coded infimum graph has a unique output at fixed model-code inputs. -/
theorem atomicStep_infGraph_output_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) {left right output output' : M.1.Carrier}
    (h : IsBinaryGraphEntry M.1 A.infGraph left right output)
    (h' : IsBinaryGraphEntry M.1 A.infGraph left right output') : output = output' := by
  rcases h with ⟨inputPair, entry, hmem, hinput, houtput⟩
  rcases h' with ⟨inputPair', entry', hmem', hinput', houtput'⟩
  obtain ⟨b, c, codedInput, hCodedInput, hCodedOutput⟩ :=
    (A.infGraph_correct entry).mp hmem
  obtain ⟨b', c', codedInput', hCodedInput', hCodedOutput'⟩ :=
    (A.infGraph_correct entry').mp hmem'
  have hOutputCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M houtput hCodedOutput
  have hOutputCoordinates' :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M houtput' hCodedOutput'
  have hInputEq : inputPair = codedInput := hOutputCoordinates.1
  have hInputEq' : inputPair' = codedInput' := hOutputCoordinates'.1
  subst inputPair
  subst inputPair'
  have hInputCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hinput hCodedInput
  have hInputCoordinates' :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hinput' hCodedInput'
  have hb : b = b' := A.encode_injective (hInputCoordinates.1.symm.trans hInputCoordinates'.1)
  have hc : c = c' := A.encode_injective (hInputCoordinates.2.symm.trans hInputCoordinates'.2)
  calc
    output = A.encode (b ⊓ c) := hOutputCoordinates.2
    _ = A.encode (b' ⊓ c') := by rw [hb, hc]
    _ = output' := hOutputCoordinates'.2.symm

/-- Any two valid-branch witness tuples at the same node and predecessor restriction produce the
same output code. This is the semantic uniqueness core for formula functionality. -/
theorem atomicStepWitnessData_output_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (node previousValues output₁ output₂ sigma₁ tau₁ membershipTerms₁ membershipValue₁
      leftTerms₁ leftInf₁ rightTerms₁ rightInf₁ equalityMeetCode₁
      sigma₂ tau₂ membershipTerms₂ membershipValue₂ leftTerms₂ leftInf₂ rightTerms₂ rightInf₂
      equalityMeetCode₂ : M.1.Carrier)
    (h₁ : AtomicStepWitnessData M A node previousValues output₁ sigma₁ tau₁
      membershipTerms₁ membershipValue₁ leftTerms₁ leftInf₁ rightTerms₁ rightInf₁
      equalityMeetCode₁)
    (h₂ : AtomicStepWitnessData M A node previousValues output₂ sigma₂ tau₂
      membershipTerms₂ membershipValue₂ leftTerms₂ leftInf₂ rightTerms₂ rightInf₂
      equalityMeetCode₂) : output₁ = output₂ := by
  rcases h₁ with ⟨hNode₁,
    ⟨hMemTerms₁, ⟨_, s₁, hMemCode₁, hMemSup₁⟩⟩,
    ⟨hLeftTerms₁, ⟨_, l₁, hLeftCode₁, hLeftInf₁⟩⟩,
    ⟨hRightTerms₁, ⟨_, r₁, hRightCode₁, hRightInf₁⟩⟩,
    ⟨hGraph₁, hPair₁⟩⟩
  rcases h₂ with ⟨hNode₂,
    ⟨hMemTerms₂, ⟨_, s₂, hMemCode₂, hMemSup₂⟩⟩,
    ⟨hLeftTerms₂, ⟨_, l₂, hLeftCode₂, hLeftInf₂⟩⟩,
    ⟨hRightTerms₂, ⟨_, r₂, hRightCode₂, hRightInf₂⟩⟩,
    ⟨hGraph₂, hPair₂⟩⟩
  obtain ⟨hSigma, hTau⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hNode₁ hNode₂
  have hMemSetEq : membershipTerms₁ = membershipTerms₂ := by
    apply M.2.extensionality
    intro term
    rw [hMemTerms₁ term, hMemTerms₂ term, hTau, hSigma]
  have hLeftSetEq : leftTerms₁ = leftTerms₂ := by
    apply M.2.extensionality
    intro term
    rw [hLeftTerms₁ term, hLeftTerms₂ term, hSigma, hTau]
  have hRightSetEq : rightTerms₁ = rightTerms₂ := by
    apply M.2.extensionality
    intro term
    rw [hRightTerms₁ term, hRightTerms₂ term, hTau, hSigma]
  subst sigma₂
  subst tau₂
  subst membershipTerms₂
  subst leftTerms₂
  subst rightTerms₂
  have hs : s₁ = s₂ := atomicStep_supremumCode_unique M A membershipTerms₁ hMemSup₁ hMemSup₂
  have hMembershipValue : membershipValue₁ = membershipValue₂ := by
    calc
      membershipValue₁ = A.encode s₁ := hMemCode₁.symm
      _ = A.encode s₂ := congrArg A.encode hs
      _ = membershipValue₂ := hMemCode₂
  have hl : l₁ = l₂ := atomicStep_infimumCode_unique M A leftTerms₁ hLeftInf₁ hLeftInf₂
  have hLeftInfCode : leftInf₁ = leftInf₂ := by
    calc
      leftInf₁ = A.encode l₁ := hLeftCode₁.symm
      _ = A.encode l₂ := congrArg A.encode hl
      _ = leftInf₂ := hLeftCode₂
  have hr : r₁ = r₂ := atomicStep_infimumCode_unique M A rightTerms₁ hRightInf₁ hRightInf₂
  have hRightInfCode : rightInf₁ = rightInf₂ := by
    calc
      rightInf₁ = A.encode r₁ := hRightCode₁.symm
      _ = A.encode r₂ := congrArg A.encode hr
      _ = rightInf₂ := hRightCode₂
  have hGraph₂' : IsBinaryGraphEntry M.1 A.infGraph leftInf₁ rightInf₁ equalityMeetCode₂ := by
    rw [hLeftInfCode, hRightInfCode]
    exact hGraph₂
  have hMeetCode : equalityMeetCode₁ = equalityMeetCode₂ :=
    atomicStep_infGraph_output_unique M A hGraph₁ hGraph₂'
  have hPair₂' : IsKuratowskiPair M.1 equalityMeetCode₁ membershipValue₁ output₂ := by
    rw [hMeetCode, hMembershipValue]
    exact hPair₂
  exact NameRankFormula.zfcModel_kuratowskiPair_unique M hPair₁ hPair₂'

/-- The composite formula's witness clause realizes exactly the term sets, their Boolean bounds,
the final infimum-graph entry, and the output pair. -/
theorem atomicStepWitnessFormula_realizes
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (defaultOutputPair node previousValues output sigma tau membershipTerms membershipValue
      leftTerms leftInf rightTerms rightInf equalityMeetCode : M.1.Carrier) :
    (atomicStepWitnessFormula A.orderFormula).Realize
        (Sum.elim
          ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
            node, previousValues, output]
          ![sigma, tau, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms,
            rightInf, equalityMeetCode]) ↔
      AtomicStepWitnessData M A node previousValues output sigma tau membershipTerms
        membershipValue leftTerms leftInf rightTerms rightInf equalityMeetCode := by
  let assignment : StepContext → M.1.Carrier :=
    Sum.elim
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, previousValues, output]
      ![sigma, tau, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms,
        rightInf, equalityMeetCode]
  have hNodePair : assignment ∘ stepNodePairMap = ![sigma, tau, node] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hMembershipTerms : assignment ∘ stepMembershipTermMap =
      ![tau, sigma, A.carrierCode, previousValues, A.infGraph, membershipTerms] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ j => exact Fin.elim0 j
  have hMembershipSupremum : assignment ∘ stepMembershipSupremumMap =
      ![A.carrierCode, membershipTerms, membershipValue] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hLeftTerms : assignment ∘ stepEqualityLeftTermMap =
      ![sigma, tau, A.carrierCode, previousValues, A.complGraph, A.supGraph, leftTerms] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact Fin.elim0 j
  have hLeftInfimum : assignment ∘ stepEqualityLeftInfimumMap =
      ![A.carrierCode, leftTerms, leftInf] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hRightTerms : assignment ∘ stepEqualityRightTermMap =
      ![tau, sigma, A.carrierCode, previousValues, A.complGraph, A.supGraph, rightTerms] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i =>
                cases i using Fin.cases with
                | zero => rfl
                | succ j => exact Fin.elim0 j
  have hRightInfimum : assignment ∘ stepEqualityRightInfimumMap =
      ![A.carrierCode, rightTerms, rightInf] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  have hMeet : assignment ∘ stepEqualityMeetMap =
      ![A.infGraph, leftInf, rightInf, equalityMeetCode] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
  have hOutputPair : assignment ∘ stepOutputPairMap =
      ![equalityMeetCode, membershipValue, output] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  change (atomicStepWitnessFormula A.orderFormula).Realize assignment ↔ _
  simp only [atomicStepWitnessFormula, Formula.realize_inf, Formula.realize_relabel,
    hNodePair, hMembershipTerms, hMembershipSupremum, hLeftTerms, hLeftInfimum,
    hRightTerms, hRightInfimum, hMeet, hOutputPair,
    NameFormula.kuratowskiPair_realizes, membershipTermSetFormula_realizes,
    supremumFormula_realizes, equalityImplicationTermSetFormula_realizes,
    infimumFormula_realizes, binaryGraphFormula_realizes, AtomicStepWitnessData]
/-- The model-coded one-step output construction supplies a semantic witness tuple for every
Kuratowski-pair node. Its term-set characterizations extend from encoded Boolean elements to all
model elements using the carrier-subset fields. -/
theorem atomicStepWitnessData_of_atomicBooleanStepOutputCode
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (node previousValues sigma tau : M.1.Carrier)
    (hNode : IsKuratowskiPair M.1 sigma tau node) :
    ∃ output membershipTerms membershipValue leftTerms leftInf rightTerms rightInf equalityMeetCode,
      AtomicStepWitnessData M A node previousValues output sigma tau membershipTerms
        membershipValue leftTerms leftInf rightTerms rightInf equalityMeetCode := by
  obtain ⟨membershipTerms, membershipValue, leftTerms, leftInf, rightTerms, rightInf,
      constructedNode, output, _entry,
      hMembershipSubset, hMembershipSupremum, hLeftSubset, hLeftInfimum,
      hRightSubset, hRightInfimum, hMembershipValues, hLeftValues, hRightValues,
      hMeetEntry, hOutputPair, hConstructedNode, _hEntry⟩ :=
    A.zfcModel_atomicBooleanStepOutputCode M sigma tau previousValues
  have hNodeEq : constructedNode = node :=
    NameRankFormula.zfcModel_kuratowskiPair_unique M hConstructedNode hNode
  have hNodeAtInput : IsKuratowskiPair M.1 sigma tau node := by
    simpa [hNodeEq] using hConstructedNode
  have hMembershipAll : ∀ term, M.1.mem term membershipTerms ↔
      (M.1.mem term A.carrierCode ∧
        IsMembershipTerm M.1 tau sigma A.carrierCode previousValues A.infGraph term) :=
    termSet_allElements_realizes M A membershipTerms
      (fun term => IsMembershipTerm M.1 tau sigma A.carrierCode previousValues A.infGraph term)
      hMembershipSubset hMembershipValues
  have hLeftAll : ∀ term, M.1.mem term leftTerms ↔
      (M.1.mem term A.carrierCode ∧
        IsEqualityImplicationTerm M.1 sigma tau A.carrierCode previousValues
          A.complGraph A.supGraph term) :=
    termSet_allElements_realizes M A leftTerms
      (fun term => IsEqualityImplicationTerm M.1 sigma tau A.carrierCode previousValues
        A.complGraph A.supGraph term) hLeftSubset hLeftValues
  have hRightAll : ∀ term, M.1.mem term rightTerms ↔
      (M.1.mem term A.carrierCode ∧
        IsEqualityImplicationTerm M.1 tau sigma A.carrierCode previousValues
          A.complGraph A.supGraph term) :=
    termSet_allElements_realizes M A rightTerms
      (fun term => IsEqualityImplicationTerm M.1 tau sigma A.carrierCode previousValues
        A.complGraph A.supGraph term) hRightSubset hRightValues
  refine ⟨output, membershipTerms, A.encode membershipValue, leftTerms, A.encode leftInf,
    rightTerms, A.encode rightInf, A.encode (leftInf ⊓ rightInf), ?_⟩
  unfold AtomicStepWitnessData
  refine ⟨hNodeAtInput, ?_⟩
  refine ⟨⟨hMembershipAll, ?_⟩, ?_⟩
  · exact ⟨hMembershipSubset, membershipValue, rfl, hMembershipSupremum⟩
  · refine ⟨⟨hLeftAll, ?_⟩, ?_⟩
    · exact ⟨hLeftSubset, leftInf, rfl, hLeftInfimum⟩
    · refine ⟨⟨hRightAll, ?_⟩, ?_⟩
      · exact ⟨hRightSubset, rightInf, rfl, hRightInfimum⟩
      · exact ⟨hMeetEntry, hOutputPair⟩

/-- Valid-pair branch: there exist formula witnesses computing the atomic value pair. -/
noncomputable def atomicStepValidPairFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : Formula StepFree :=
  Formula.iExs StepWitness (atomicStepWitnessFormula order)

/-- Every Kuratowski-pair node has an output satisfying Corazza's formalized valid-node branch,
for arbitrary predecessor-restriction code. -/
theorem atomicStepValidPairFormula_total_at_node
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B)
    (defaultOutputPair node previousValues : M.1.Carrier)
    (hNode : ∃ sigma tau, IsKuratowskiPair M.1 sigma tau node) :
    ∃ output,
      (atomicStepValidPairFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, previousValues, output] := by
  obtain ⟨sigma, tau, hNode⟩ := hNode
  obtain ⟨output, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms, rightInf,
      equalityMeetCode, hData⟩ :=
    atomicStepWitnessData_of_atomicBooleanStepOutputCode M A node previousValues sigma tau hNode
  refine ⟨output, ?_⟩
  rw [atomicStepValidPairFormula, Formula.realize_iExs]
  exact ⟨![sigma, tau, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms,
    rightInf, equalityMeetCode],
    (atomicStepWitnessFormula_realizes M A defaultOutputPair node previousValues output sigma tau
      membershipTerms membershipValue leftTerms leftInf rightTerms rightInf equalityMeetCode).2
      hData⟩

def stepNodePairWitnessMap : Fin 3 → StepFree ⊕ Fin 2 :=
  ![Sum.inr 0, Sum.inr 1, Sum.inl 5]

/-- Formula recognizing whether the node input is a Kuratowski pair. -/
noncomputable def stepNodeIsPairFormula : Formula StepFree :=
  Formula.iExs (Fin 2)
    (NameFormula.kuratowskiPair.relabel stepNodePairWitnessMap)

/-- Malformed-node branch: return the supplied default pair code. -/
theorem stepNodeIsPairFormula_realizes (M : MembershipModel) (free : StepFree → M.Carrier) :
    stepNodeIsPairFormula.Realize free ↔
      ∃ sigma tau, IsKuratowskiPair M sigma tau (free 5) := by
  rw [stepNodeIsPairFormula, Formula.realize_iExs]
  have hmap (witnesses : Fin 2 → M.Carrier) :
      (Sum.elim free witnesses) ∘ stepNodePairWitnessMap =
        ![witnesses 0, witnesses 1, free 5] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
  constructor
  · rintro ⟨witnesses, hwitness⟩
    refine ⟨witnesses 0, witnesses 1, ?_⟩
    apply (NameFormula.kuratowskiPair_realizes M (witnesses 0) (witnesses 1) (free 5)).mp
    simpa only [Formula.realize_relabel, hmap] using hwitness
  · rintro ⟨sigma, tau, hpair⟩
    refine ⟨![sigma, tau], ?_⟩
    have hreal : NameFormula.kuratowskiPair.Realize ![sigma, tau, free 5] :=
      (NameFormula.kuratowskiPair_realizes M sigma tau (free 5)).mpr hpair
    have hvec : ![![sigma, tau] 0, ![sigma, tau] 1, free 5] =
        ![sigma, tau, free 5] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact Fin.elim0 j
    simpa only [Formula.realize_relabel, hmap, hvec] using hreal
noncomputable def atomicStepDefaultFormula : Formula StepFree :=
  stepNodeIsPairFormula.not ⊓ Term.equal (Term.var 7) (Term.var 4)

/-- The malformed-node branch realizes precisely non-pairhood and equality with the explicit
default output code. -/
theorem atomicStepDefaultFormula_realizes (M : MembershipModel) (free : StepFree → M.Carrier) :
    atomicStepDefaultFormula.Realize free ↔
      (¬ ∃ sigma tau, IsKuratowskiPair M sigma tau (free 5)) ∧ free 7 = free 4 := by
  simp only [atomicStepDefaultFormula, Formula.realize_inf, Formula.realize_not,
    Term.realize_var, Formula.realize_equal, stepNodeIsPairFormula_realizes]

/-- At a non-pair node the default branch is realized by the supplied default output code. -/
theorem atomicStepDefaultFormula_total_at_nonpair
    (M : MembershipModel)
    (carrierCode infGraph supGraph complGraph defaultOutputPair node previousValues : M.Carrier)
    (hNode : ¬ ∃ sigma tau, IsKuratowskiPair M sigma tau node) :
    atomicStepDefaultFormula.Realize
      ![carrierCode, infGraph, supGraph, complGraph, defaultOutputPair, node, previousValues,
        defaultOutputPair] := by
  apply (atomicStepDefaultFormula_realizes M
    ![carrierCode, infGraph, supGraph, complGraph, defaultOutputPair, node, previousValues,
      defaultOutputPair]).2
  change (¬ ∃ sigma tau, IsKuratowskiPair M sigma tau node) ∧
    defaultOutputPair = defaultOutputPair
  exact ⟨hNode, rfl⟩

/-- Composite full formula for one atomic Boolean step. It has a pair-node branch and an explicit
malformed-node default; fixed-A totality is proved below, but functionality remains open. -/
noncomputable def atomicBooleanStepFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) : Formula StepFree :=
  atomicStepValidPairFormula order ⊔ atomicStepDefaultFormula

/-- For the five codes supplied by a fixed `MCompleteBooleanAlgebra`, the composite formula is
total on every node and every predecessor-restriction code. -/
theorem atomicBooleanStepFormula_total_for_A
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier) :
    ∀ node previousValues, ∃ output,
      (atomicBooleanStepFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, previousValues, output] := by
  intro node previousValues
  classical
  by_cases hNode : ∃ sigma tau, IsKuratowskiPair M.1 sigma tau node
  · obtain ⟨output, hvalid⟩ :=
      atomicStepValidPairFormula_total_at_node M A defaultOutputPair node previousValues hNode
    refine ⟨output, ?_⟩
    simpa only [atomicBooleanStepFormula, Formula.realize_sup] using Or.inl hvalid
  · refine ⟨defaultOutputPair, ?_⟩
    have hdefault := atomicStepDefaultFormula_total_at_nonpair M
      A.carrierCode A.infGraph A.supGraph A.complGraph defaultOutputPair node previousValues hNode
    simpa only [atomicBooleanStepFormula, Formula.realize_sup] using Or.inr hdefault

/-- The exact model-relative Jech formula type for five parameters and three inputs. -/
noncomputable def atomicBooleanStepOperationFormula
    (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.BoundedFormula Empty 8 :=
  NameRankFormula.asBounded (atomicBooleanStepFormula order)

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula

end
