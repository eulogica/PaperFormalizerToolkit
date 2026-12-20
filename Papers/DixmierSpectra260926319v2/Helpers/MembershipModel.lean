module

public import Mathlib.ModelTheory.Semantics

/-!
# Membership-language structures

The carrier of a structure is its internal domain; the membership relation is interpreted on that
carrier. No external well-foundedness or transitivity is assumed. This is the first-order semantic
base for later model-relative set-theoretic constructions, not yet a ZFC model or forcing extension.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.ModelTheory

open FirstOrder FirstOrder.Language.Structure

/-- The one-sorted relational language with a single binary membership relation. -/
def MembershipLanguage : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun
    | 2 => Unit
    | _ => Empty

/-- The unique binary relation symbol, interpreted as set membership. -/
def membershipSymbol : MembershipLanguage.Relations 2 := ()

/-- Interpret the membership language on an arbitrary carrier and relation. -/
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

/-- The atomic formula `x ∈ y`, with its variables indexed by `Fin 2`. -/
def membershipFormula : MembershipLanguage.Formula (Fin 2) :=
  membershipSymbol.formula₂ (Language.Term.var 0) (Language.Term.var 1)

/-- Realizing the atomic membership formula recovers the model's interpreted binary relation. -/
theorem realize_membership {M : Type*} [MembershipLanguage.Structure M] (v : Fin 2 → M) :
    membershipFormula.Realize v ↔ RelMap membershipSymbol ![v 0, v 1] := by
  simp [membershipFormula]

/-- An arbitrary membership structure records its carrier and interpreted relation. -/
structure MembershipModel where
  Carrier : Type*
  mem : Carrier → Carrier → Prop

namespace MembershipModel

instance instMembershipLanguageStructure (M : MembershipModel) :
    MembershipLanguage.Structure M.Carrier :=
  membershipStructure M.Carrier M.mem

/-- The structure's unique binary relation is its recorded membership relation. -/
@[simp] theorem relMap_membership (M : MembershipModel) (x y : M.Carrier) :
    RelMap membershipSymbol ![x, y] = M.mem x y := rfl

/-- In a `MembershipModel`, the formula `x ∈ y` realizes exactly its chosen relation. -/
theorem realize_membership (M : MembershipModel) (v : Fin 2 → M.Carrier) :
    membershipFormula.Realize v ↔ M.mem (v 0) (v 1) := by
  rw [Papers.DixmierSpectra260926319v2.ModelTheory.realize_membership]
  rfl

end MembershipModel

open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

/-- A term naming one of the currently bound variables. -/
def boundVar {n : ℕ} (i : Fin n) : MembershipLanguage.Term (Empty ⊕ Fin n) :=
  Language.Term.var (Sum.inr i)

/-- The bounded formula `i ∈ j` with a fixed finite context of bound variables. -/
def memBound {n : ℕ} (i j : Fin n) : MembershipLanguage.BoundedFormula Empty n :=
  membershipSymbol.boundedFormula₂ (boundVar i) (boundVar j)

/-- The bounded formula asserting equality of two bound variables. -/
def eqBound {n : ℕ} (i j : Fin n) : MembershipLanguage.BoundedFormula Empty n :=
  .equal (boundVar i) (boundVar j)

/-- Extensionality with `x`, `y`, and `z` in the three bound-variable slots. -/
def extensionalityBody : MembershipLanguage.BoundedFormula Empty 3 :=
  (memBound (Fin.last 2) (Fin.castSucc (0 : Fin 2))).iff
    (memBound (Fin.last 2) (Fin.castSucc (1 : Fin 2)))

/-- Extensionality with `x` and `y` in the two bound-variable slots. -/
def extensionalityXY : MembershipLanguage.BoundedFormula Empty 2 :=
  (extensionalityBody.all).imp
    (eqBound (Fin.castSucc (0 : Fin 1)) (Fin.last 1))

/-- The first-order extensionality axiom for the membership language. -/
def extensionalitySentence : MembershipLanguage.Sentence := extensionalityXY.alls

/-- The extensionality condition on the interpreted membership relation. -/
def ExtensionalityProperty (M : MembershipModel) : Prop :=
  ∀ x y, (∀ z, M.mem z x ↔ M.mem z y) → x = y

/-- The first-order extensionality sentence holds exactly when the model's membership relation
is extensional. -/
theorem MembershipModel.realizes_extensionality (M : MembershipModel) :
    (M.Carrier ⊨ extensionalitySentence) ↔ ExtensionalityProperty M := by
  simp only [FirstOrder.Language.Sentence.Realize, extensionalitySentence, extensionalityXY,
    extensionalityBody, Nat.reduceAdd, memBound, boundVar, Fin.reduceLast, Fin.isValue,
    Fin.castSucc_zero, Fin.castSucc_one, eqBound,
    FirstOrder.Language.BoundedFormula.realize_alls,
    FirstOrder.Language.BoundedFormula.Realize,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_rel₂,
    FirstOrder.Language.Term.realize_var, Sum.elim_inr, Fin.snoc, Fin.coe_ofNat_eq_mod,
    Nat.mod_succ, lt_self_iff_false, ↓reduceDIte, cast_eq, Nat.zero_mod, zero_lt_two,
    Fin.reduceEq, not_false_eq_true, Fin.castLT_eq_castPred, Fin.castPred_zero,
    MembershipModel.relMap_membership, Nat.one_mod, Nat.one_lt_ofNat, Fin.castPred_one]
  constructor
  · intro h x y hxy
    exact h ![x, y] (by simpa using hxy)
  · intro h xs hxs
    exact h (xs 0) (xs 1) hxs

end Papers.DixmierSpectra260926319v2.ModelTheory

end
