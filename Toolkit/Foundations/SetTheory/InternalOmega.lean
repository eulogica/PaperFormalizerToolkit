module

public import Mathlib.Logic.Basic

/-!
# Induction from a least inductive set

A separated subset of a least inductive set is inductive when the
separating predicate satisfies the base and successor steps.
The theorem applies to internal Separation in semantic models of
set theory, with the membership, zero, and successor relations
given as arguments.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.InternalOmega

/-- A represented set contains a zero and a successor of each member. -/
def IsInductive {α : Type*} (mem : α → α → Prop) (isZero : α → Prop)
    (isSuccessor : α → α → Prop) (a : α) : Prop :=
  (∃ e, isZero e ∧ mem e a) ∧ ∀ x, mem x a → ∃ s, isSuccessor x s ∧ mem s a

/-- Induction on a least inductive set for any predicate that can be separated inside it. -/
theorem induction_of_leastInductive {α : Type*}
    (mem : α → α → Prop) (isZero : α → Prop) (isSuccessor : α → α → Prop)
    (omega : α) {P : α → Prop} (hInductive : IsInductive mem isZero isSuccessor omega)
    (hLeast : ∀ a, IsInductive mem isZero isSuccessor a → ∀ x, mem x omega → mem x a)
    (hSeparated : ∃ good, ∀ x, mem x good ↔ mem x omega ∧ P x)
    (hBase : ∀ e, isZero e → P e)
    (hStep : ∀ x s, mem x omega → isSuccessor x s → P x → P s) :
    ∀ x, mem x omega → P x := by
  obtain ⟨good, hGood⟩ := hSeparated
  have hInductiveGood : IsInductive mem isZero isSuccessor good := by
    constructor
    · obtain ⟨e, he, hmem⟩ := hInductive.1
      exact ⟨e, he, (hGood e).mpr ⟨hmem, hBase e he⟩⟩
    · intro x hx
      obtain ⟨hxOmega, hxP⟩ := (hGood x).mp hx
      obtain ⟨s, hSuccessor, hs⟩ := hInductive.2 x hxOmega
      exact ⟨s, hSuccessor, (hGood s).mpr ⟨hs, hStep x s hxOmega hSuccessor hxP⟩⟩
  intro x hx
  exact ((hGood x).mp (hLeast good hInductiveGood x hx)).2

end Toolkit.Foundations.SetTheory.InternalOmega
