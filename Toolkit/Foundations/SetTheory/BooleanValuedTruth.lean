module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Boolean-valued membership models and quotient truth

This file defines Boolean-valued models of membership and proves Jech's theorem on truth in their
quotients by ultrafilters. The laws of the model and fullness are explicit hypotheses, independent
of any forcing or ground-model assumption. -/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Toolkit.Foundations.SetTheory.BooleanValuedTruth

/-- The first-order language of equality and membership. -/
def MembershipLanguage : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun
    | 2 => Unit
    | _ => Empty

/-- The unique binary relation symbol, interpreted as membership. -/
def membershipSymbol : MembershipLanguage.Relations 2 := ()

/-- Interpret membership on an arbitrary carrier. -/
@[instance_reducible]
def membershipStructure (M : Type*) (mem : M → M → Prop) :
    MembershipLanguage.Structure M where
  funMap := by
    intro n f
    cases f
  RelMap := by
    intro n r xs
    cases n with
    | zero => exact nomatch r
    | succ n =>
      cases n with
      | zero => exact nomatch r
      | succ n =>
        cases n with
        | zero =>
          cases r
          exact mem (xs 0) (xs 1)
        | succ n => exact nomatch r

/-- An ultrafilter on a complete Boolean algebra, with the laws used by the quotient theorem. -/
structure BooleanUltrafilter (B : Type*) [CompleteBooleanAlgebra B] where
  carrier : Set B
  top_mem : ⊤ ∈ carrier
  bot_not_mem : ⊥ ∉ carrier
  upward : ∀ {a b : B}, a ≤ b → a ∈ carrier → b ∈ carrier
  inf_mem : ∀ {a b : B}, a ∈ carrier → b ∈ carrier → a ⊓ b ∈ carrier
  sup_mem_iff : ∀ a b : B, a ⊔ b ∈ carrier ↔ a ∈ carrier ∨ b ∈ carrier
  compl_mem_iff : ∀ a : B, aᶜ ∈ carrier ↔ a ∉ carrier

/-- A Boolean-valued membership model. Its four value laws are Jech's conditions (14.9). -/
structure BooleanValuedMembership (Name B : Type*) [CompleteBooleanAlgebra B] where
  equalValue : Name → Name → B
  memberValue : Name → Name → B
  equal_refl : ∀ a, equalValue a a = ⊤
  equal_symm : ∀ a b, equalValue a b = equalValue b a
  equal_trans : ∀ a b c, equalValue a b ⊓ equalValue b c ≤ equalValue a c
  member_congr : ∀ x y v w,
    memberValue x y ⊓ equalValue v x ⊓ equalValue w y ≤ memberValue v w

namespace BooleanValuedMembership

variable {Name B : Type*} [CompleteBooleanAlgebra B]
variable (S : BooleanValuedMembership Name B)

/-- Terms are variables because the language has no function symbols. -/
def termValue {n : ℕ} (t : MembershipLanguage.Term (Empty ⊕ Fin n))
    (xs : Fin n → Name) : Name := by
  let _ : MembershipLanguage.Structure Name := membershipStructure Name (fun _ _ => False)
  exact t.realize (Sum.elim (fun e => nomatch e) xs)

/-- Boolean value of the unique relation symbol. -/
def relationValue {n l : ℕ} (R : MembershipLanguage.Relations l)
    (ts : Fin l → MembershipLanguage.Term (Empty ⊕ Fin n))
    (xs : Fin n → Name) : B := by
  cases l with
  | zero => cases R
  | succ l =>
    cases l with
    | zero => cases R
    | succ l =>
      cases l with
      | zero =>
        cases R
        exact S.memberValue (termValue (ts 0) xs) (termValue (ts 1) xs)
      | succ l => cases R

/-- The Boolean value of each bounded formula, with quantifiers interpreted by complete joins
and meets. -/
def formulaValue :
    ∀ {n : ℕ}, MembershipLanguage.BoundedFormula Empty n → (Fin n → Name) → B
  | _, .falsum, _ => ⊥
  | _, .equal t₁ t₂, xs => S.equalValue (termValue t₁ xs) (termValue t₂ xs)
  | _, .rel R ts, xs => S.relationValue R ts xs
  | _, .imp φ ψ, xs => (formulaValue φ xs)ᶜ ⊔ formulaValue ψ xs
  | _, .all φ, xs => ⨅ a, formulaValue φ (Fin.snoc xs a)

/-- Jech's fullness property, restricted to the bounded-formula syntax. -/
def IsFull : Prop :=
  ∀ {n : ℕ} (φ : MembershipLanguage.BoundedFormula Empty (n + 1))
      (xs : Fin n → Name),
    ∃ a : Name, S.formulaValue φ (Fin.snoc xs a) =
      ⨆ a : Name, S.formulaValue φ (Fin.snoc xs a)

/-- Equality modulo an ultrafilter on Boolean equality values. -/
def nameSetoid (U : BooleanUltrafilter B) : Setoid Name where
  r a b := S.equalValue a b ∈ U.carrier
  iseqv := {
    refl := by
      intro a
      simpa [S.equal_refl a] using U.top_mem
    symm := by
      intro a b hab
      rw [← S.equal_symm a b]
      exact hab
    trans := by
      intro a b c hab hbc
      exact U.upward (S.equal_trans a b c) (U.inf_mem hab hbc)
  }

/-- Membership on the quotient, descended using Jech's membership-congruence law. -/
def extensionMember (U : BooleanUltrafilter B)
    (x y : Quotient (S.nameSetoid U)) : Prop :=
  Quotient.liftOn₂ x y (fun a b => S.memberValue a b ∈ U.carrier) (by
    intro a b a' b' haa hbb
    apply propext
    constructor
    · intro hab
      have haa' : S.equalValue a' a ∈ U.carrier := by
        rw [S.equal_symm]
        exact haa
      have hbb' : S.equalValue b' b ∈ U.carrier := by
        rw [S.equal_symm]
        exact hbb
      exact U.upward (S.member_congr a b a' b')
        (U.inf_mem (U.inf_mem hab haa') hbb')
    · intro hab
      exact U.upward (S.member_congr a' b' a b)
        (U.inf_mem (U.inf_mem hab haa) hbb)
  )

@[simp]
theorem extensionMember_mk (U : BooleanUltrafilter B) (a b : Name) :
    S.extensionMember U (Quotient.mk (S.nameSetoid U) a)
      (Quotient.mk (S.nameSetoid U) b) ↔ S.memberValue a b ∈ U.carrier := Iff.rfl

/-- Tarskian satisfaction in the Boolean-valued quotient structure. -/
def quotientRealizes (U : BooleanUltrafilter B) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → Name) : Prop := by
  let _ : MembershipLanguage.Structure (Quotient (S.nameSetoid U)) :=
    membershipStructure _ (S.extensionMember U)
  exact φ.Realize (fun e => nomatch e)
    (fun i => Quotient.mk (S.nameSetoid U) (xs i))

/-- [The value of a term in the quotient is the class of its value](goal). -/
lemma realize_term_quotient (U : BooleanUltrafilter B) {n : ℕ}
    (t : MembershipLanguage.Term (Empty ⊕ Fin n)) (xs : Fin n → Name) :
    let _ : MembershipLanguage.Structure (Quotient (S.nameSetoid U)) :=
      membershipStructure _ (S.extensionMember U)
    t.realize (Sum.elim (fun e : Empty ↦ nomatch e)
      fun i ↦ Quotient.mk (S.nameSetoid U) (xs i)) =
        Quotient.mk (S.nameSetoid U) (termValue t xs) := by
  intro _
  cases t with
  | var v =>
    cases v with
    | inl e => exact nomatch e
    | inr i => rfl
  | func f _ => exact nomatch f

/-- For [a full Boolean-valued structure](hyp:hfull), [an infimum over all names lies in the
ultrafilter exactly when all values do](goal). -/
lemma iInf_formulaValue_mem_iff (U : BooleanUltrafilter B) (hfull : S.IsFull) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty (n + 1)) (xs : Fin n → Name) :
    (⨅ a, S.formulaValue φ (Fin.snoc xs a)) ∈ U.carrier ↔
      ∀ a, S.formulaValue φ (Fin.snoc xs a) ∈ U.carrier := by
  refine ⟨fun h a ↦ U.upward (iInf_le _ a) h, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := hfull φ.not xs
  have h1 (a : Name) : S.formulaValue φ.not (Fin.snoc xs a) =
      (S.formulaValue φ (Fin.snoc xs a))ᶜ := by
    change (S.formulaValue φ (Fin.snoc xs a))ᶜ ⊔ ⊥ = _
    rw [sup_bot_eq]
  simp only [h1] at ha
  rw [← compl_iInf, compl_inj_iff] at ha
  rw [← ha]
  exact h a

/-- **Truth in the quotient of a Boolean-valued model**: let S be [a full Boolean-valued
structure](hyp:hfull) and U an ultrafilter on its Boolean algebra. [A formula holds in the quotient
by U exactly when its Boolean value belongs to U](goal).

This is Lemma 14.14 of T. Jech, *Set Theory* (Third Millennium Edition, Springer, 2003), Chapter 14,
pp. 208–209, for bounded formulas. The proof is by induction on the formula; fullness is used for
the quantifiers. The statement does not say that an arbitrary membership model carries such a
Boolean-valued structure, or that the quotient is a generic forcing extension. -/
theorem quotientRealizes_iff (U : BooleanUltrafilter B) (hfull : S.IsFull) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → Name) :
    S.quotientRealizes U φ xs ↔ S.formulaValue φ xs ∈ U.carrier := by
  induction φ with
  | falsum => exact ⟨fun h ↦ h.elim, fun h ↦ (U.bot_not_mem h).elim⟩
  | equal t₁ t₂ =>
    let _ : MembershipLanguage.Structure (Quotient (S.nameSetoid U)) :=
      membershipStructure _ (S.extensionMember U)
    change t₁.realize _ = t₂.realize _ ↔ S.equalValue _ _ ∈ U.carrier
    rw [S.realize_term_quotient U t₁ xs, S.realize_term_quotient U t₂ xs]
    exact Quotient.eq (r := S.nameSetoid U)
  | @rel n l R ts =>
    match l, R with
    | 2, () =>
      let _ : MembershipLanguage.Structure (Quotient (S.nameSetoid U)) :=
        membershipStructure _ (S.extensionMember U)
      change S.extensionMember U ((ts 0).realize _) ((ts 1).realize _) ↔ S.memberValue _ _ ∈ _
      rw [S.realize_term_quotient U (ts 0) xs, S.realize_term_quotient U (ts 1) xs]
      exact Iff.rfl
  | imp φ ψ hφ hψ =>
    change (S.quotientRealizes U φ xs → S.quotientRealizes U ψ xs) ↔
      (S.formulaValue φ xs)ᶜ ⊔ S.formulaValue ψ xs ∈ U.carrier
    rw [hφ, hψ, U.sup_mem_iff, U.compl_mem_iff]
    exact imp_iff_not_or
  | @all n φ hφ =>
    have h1 : S.quotientRealizes U φ.all xs ↔ ∀ a, S.quotientRealizes U φ (Fin.snoc xs a) := by
      have h2 (a : Name) : (fun i ↦ Quotient.mk (S.nameSetoid U) ((Fin.snoc xs a : _ → Name) i)) =
          Fin.snoc (fun i ↦ Quotient.mk (S.nameSetoid U) (xs i))
            (Quotient.mk (S.nameSetoid U) a) := by
        funext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      constructor
      · intro h a
        have h3 := h (Quotient.mk (S.nameSetoid U) a)
        rw [← h2] at h3
        exact h3
      · intro h q
        induction q using Quotient.inductionOn with
        | h a =>
          have h3 := h a
          rw [quotientRealizes, h2] at h3
          exact h3
    rw [h1, forall_congr' fun a ↦ hφ (Fin.snoc xs a)]
    exact (S.iInf_formulaValue_mem_iff U hfull φ xs).symm

end BooleanValuedMembership

/-- Truth in the quotient of a Boolean-valued model, under the name of its source (Jech, *Set
Theory*, Lemma 14.14). -/
theorem jech_ch14_lemma14_14_quotient_truth
    {Name B : Type*} [CompleteBooleanAlgebra B]
    (S : BooleanValuedMembership Name B) (U : BooleanUltrafilter B)
    (hfull : S.IsFull) {n : ℕ}
    (φ : MembershipLanguage.BoundedFormula Empty n) (xs : Fin n → Name) :
    S.quotientRealizes U φ xs ↔ S.formulaValue φ xs ∈ U.carrier :=
  S.quotientRealizes_iff U hfull φ xs

end Toolkit.Foundations.SetTheory.BooleanValuedTruth

end
