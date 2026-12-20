module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality
public import Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeFormulaValuation
public import Mathlib.Data.Setoid.Basic

/-!
# The hereditary function-name quotient

Normalization supplies a representative of every quotient class. Inclusion of hereditary names
therefore induces an isomorphism with the quotient of all closure-only names.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeFormulaValuation
open Toolkit.Foundations.SetTheory.CorazzaForcing

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

local notation "Names" => InternalName A.booleanNamePreorder
local notation "HNames" => HereditaryBooleanName M A

/-- Inclusion into the closure-only name carrier. -/
def hereditaryToInternalName (name : HNames) : Names :=
  ⟨name.1, hereditaryName_isInternalName M A name.2⟩

variable (U : MBooleanUltrafilter M A)

/-- Equality modulo the ultrafilter restricted to hereditary function names. -/
noncomputable def hereditaryNameSetoid : Setoid HNames :=
  Setoid.comap (hereditaryToInternalName M A) (nameSetoid M A fallback A.booleanNamePreorder U)

abbrev HereditaryQuotientNames := Quotient (hereditaryNameSetoid M A fallback U)

/-- Inclusion of hereditary names induces a map of quotient carriers. -/
noncomputable def inclusionMap : HereditaryQuotientNames M A fallback U →
    QuotientNames M A fallback A.booleanNamePreorder U :=
  Quotient.map (hereditaryToInternalName M A) (fun _ _ h ↦ h)

theorem inclusionMap_injective : Function.Injective (inclusionMap M A fallback U) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro s t h
  have hRel : (nameSetoid M A fallback A.booleanNamePreorder U).r
      (hereditaryToInternalName M A s) (hereditaryToInternalName M A t) := Quotient.exact h
  exact Quotient.sound hRel

/-- Every class has a hereditary representative because normalization has equality value one. -/
theorem inclusionMap_surjective : Function.Surjective (inclusionMap M A fallback U) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro name
  obtain ⟨normalized, hEqual⟩ := internalName_hasHereditaryEquivalent M A fallback name
  refine ⟨Quotient.mk _ normalized, ?_⟩
  apply Eq.symm
  apply Quotient.sound
  change (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
    name (hereditaryToInternalName M A normalized)).1 ∈ U.carrier
  exact hEqual.symm ▸ U.top_mem

/-- Membership inherited from the quotient of closure-only names. -/
noncomputable def hereditaryQuotientModel : MembershipModel where
  Carrier := HereditaryQuotientNames M A fallback U
  mem x y := (quotientModel M A fallback A.booleanNamePreorder U).mem
    (inclusionMap M A fallback U x) (inclusionMap M A fallback U y)

theorem hereditaryQuotientModel_mem_nameClass_iff (s t : HNames) :
    (hereditaryQuotientModel M A fallback U).mem (Quotient.mk _ s) (Quotient.mk _ t) ↔
      (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (hereditaryToInternalName M A s) (hereditaryToInternalName M A t)).2 ∈ U.carrier :=
  Iff.rfl

/-- The two quotient structures are isomorphic as membership-language structures. -/
noncomputable def hereditaryQuotientStructureEquiv :
    MembershipLanguage.Equiv (hereditaryQuotientModel M A fallback U).Carrier
      (quotientModel M A fallback A.booleanNamePreorder U).Carrier where
  toEquiv := Equiv.ofBijective (inclusionMap M A fallback U)
    ⟨inclusionMap_injective M A fallback U, inclusionMap_surjective M A fallback U⟩
  map_fun' := by
    intro n f
    cases f
  map_rel' := by
    intro n r xs
    cases n with
    | zero => cases r
    | succ n =>
      cases n with
      | zero => cases r
      | succ n =>
        cases n with
        | zero => cases r; rfl
        | succ n => cases r

/-- Satisfaction in the hereditary function-name quotient, with named parameters. -/
def hereditaryQuotientRealizes {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty n)
    (xs : Fin n → HNames) : Prop :=
  (hereditaryQuotientModel M A fallback U).realizesBounded φ (fun i ↦ Quotient.mk _ (xs i))

theorem hereditaryQuotientRealizes_iff_quotientRealizes {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryQuotientRealizes M A fallback U φ xs ↔
      quotientRealizes M A fallback A.booleanNamePreorder U φ
        (hereditaryToInternalName M A ∘ xs) := by
  let : MembershipLanguage.Structure (hereditaryQuotientModel M A fallback U).Carrier :=
    (hereditaryQuotientModel M A fallback U).instMembershipLanguageStructure
  let : MembershipLanguage.Structure
      (quotientModel M A fallback A.booleanNamePreorder U).Carrier :=
    (quotientModel M A fallback A.booleanNamePreorder U).instMembershipLanguageStructure
  let e := hereditaryQuotientStructureEquiv M A fallback U
  have h := StrongHomClass.realize_boundedFormula
    (M := (hereditaryQuotientModel M A fallback U).Carrier)
    (N := (quotientModel M A fallback A.booleanNamePreorder U).Carrier) e φ
    (v := fun x : Empty ↦ nomatch x)
    (xs := fun i ↦ (Quotient.mk _ (xs i) : (hereditaryQuotientModel M A fallback U).Carrier))
  have hEmpty : e ∘ (fun x : Empty ↦ nomatch x) = (fun x : Empty ↦ nomatch x) := by
    funext x
    cases x
  rw [hEmpty] at h
  exact h.symm

/-- Generic Boolean truth transfers to the hereditary function-name quotient. -/
theorem hereditaryQuotientRealizes_iff_value_mem (V : MGenericUltrafilter M A) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → HNames) :
    hereditaryQuotientRealizes M A fallback V.1 φ xs ↔
      formulaBooleanValue M A fallback A.booleanNamePreorder φ
        (hereditaryToInternalName M A ∘ xs) ∈ V.1.carrier :=
  (hereditaryQuotientRealizes_iff_quotientRealizes M A fallback V.1 φ xs).trans
    (quotientRealizes_iff_formulaBooleanValue_mem M A fallback A.booleanNamePreorder V φ
      (hereditaryToInternalName M A ∘ xs))

end Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient

end
