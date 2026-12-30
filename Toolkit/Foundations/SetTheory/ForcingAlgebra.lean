module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# The complete Boolean algebra of a preorder

Let P be a preorder, whose elements are called conditions. The regular elements of the Heyting
algebra of the lower sets of P form a complete Boolean algebra B(P). A condition p *forces* an
element b of B(P) if p belongs to b, which means that the value ⟦p⟧ of p is at most b. This file
gives the usual rules for the forcing relation, see T. Jech, *Set Theory*, Third Millennium Edition,
Springer, 2003, Theorem 14.10. -/

@[expose] public section

open Set Heyting

namespace Toolkit.Foundations.SetTheory

universe u

/-- [The regular elements of a complete Heyting algebra form a complete Boolean algebra](goal). -/
noncomputable instance completeBooleanAlgebraRegular (α : Type u) [Order.Frame α] :
    CompleteBooleanAlgebra (Regular α) :=
  { (inferInstance : BooleanAlgebra (Regular α)) with
    sSup := fun S ↦ Regular.toRegular (⨆ a ∈ S, (a : α))
    sInf := fun S ↦ Regular.toRegular (⨅ a ∈ S, (a : α))
    isLUB_sSup := fun _ ↦ ⟨fun a ha ↦ Regular.gi.gc.le_u_l _ |>.trans' (le_iSup₂_of_le a ha le_rfl),
      fun _ hb ↦ (Regular.gi.gc _ _).2 (iSup₂_le fun _ ha ↦ hb ha)⟩
    isGLB_sInf := fun _ ↦ ⟨fun a ha ↦ (Regular.gi.gc _ _).2 (iInf₂_le a ha),
      fun _ hb ↦ (Regular.gi.gc.le_u_l _).trans' (le_iInf₂ fun _ ha ↦ hb ha)⟩ }

/-- [The complete Boolean algebra of a preorder](goal). -/
abbrev ForcingAlgebra (P : Type u) [Preorder P] : Type u := Regular (LowerSet P)

namespace ForcingAlgebra

variable {P : Type u} [Preorder P]

/-- [The condition p forces b](goal). -/
def Forces (p : P) (b : ForcingAlgebra P) : Prop := p ∈ (b : LowerSet P)

theorem le_iff {a b : ForcingAlgebra P} : a ≤ b ↔ ∀ p, Forces p a → Forces p b := Iff.rfl

/-- [A stronger condition](hyp:hpq) [forces more](goal). -/
theorem Forces.mono {p q : P} {b : ForcingAlgebra P} (h : Forces p b) (hpq : q ≤ p) : Forces q b :=
  (b : LowerSet P).lower hpq h

theorem Forces.of_le {p : P} {a b : ForcingAlgebra P} (h : Forces p a) (hab : a ≤ b) :
    Forces p b := le_iff.1 hab p h

theorem mem_compl_iff {p : P} {D : LowerSet P} : p ∈ Dᶜ ↔ ∀ q ≤ p, q ∉ D := by
  rw [← LowerSet.Iic_le, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  exact ⟨fun h q hq hq' ↦ h (show q ∈ LowerSet.Iic p ⊓ D from ⟨hq, hq'⟩),
    fun h q hq ↦ h q hq.1 hq.2⟩

@[simp] theorem forces_top (p : P) : Forces p ⊤ := trivial

@[simp] theorem not_forces_bot (p : P) : ¬ Forces p ⊥ := fun h ↦ h

/-- [A condition forces the complement if and only if no stronger condition forces b](goal). -/
theorem forces_compl_iff {p : P} {b : ForcingAlgebra P} :
    Forces p bᶜ ↔ ∀ q ≤ p, ¬ Forces q b := mem_compl_iff

theorem forces_inf_iff {p : P} {a b : ForcingAlgebra P} :
    Forces p (a ⊓ b) ↔ Forces p a ∧ Forces p b := Iff.rfl

/-- [A condition forces what is forced by a dense set of stronger conditions](goal). -/
theorem forces_iff_dense {p : P} {b : ForcingAlgebra P} :
    Forces p b ↔ ∀ q ≤ p, ∃ r ≤ q, Forces r b := by
  refine ⟨fun h q hq ↦ ⟨q, le_rfl, h.mono hq⟩, fun h ↦ ?_⟩
  rw [← compl_compl b, forces_compl_iff]
  intro q hq hq'
  obtain ⟨r, hr, hr'⟩ := h q hq
  exact forces_compl_iff.1 hq' r hr hr'

theorem forces_iInf_iff {ι : Sort*} {p : P} {b : ι → ForcingAlgebra P} :
    Forces p (⨅ i, b i) ↔ ∀ i, Forces p (b i) := by
  refine ⟨fun h i ↦ h.of_le (iInf_le b i), fun h ↦ ?_⟩
  -- the regularization of the principal lower set of p
  have h1 (c : ForcingAlgebra P) : Regular.toRegular (LowerSet.Iic p) ≤ c ↔ Forces p c :=
    ((Regular.gi (α := LowerSet P)).gc _ _).trans LowerSet.Iic_le
  exact (h1 _).1 (le_iInf fun i ↦ (h1 _).2 (h i))

/-- [A condition forces a supremum if and only if a dense set of stronger conditions force some
member](goal). -/
theorem forces_iSup_iff {ι : Sort*} {p : P} {b : ι → ForcingAlgebra P} :
    Forces p (⨆ i, b i) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, Forces r (b i) := by
  constructor
  · intro h q hq
    by_contra hcon
    push Not at hcon
    have h1 : Forces q (⨆ i, b i)ᶜ := by
      rw [compl_iSup, forces_iInf_iff]
      exact fun i ↦ forces_compl_iff.2 fun r hr ↦ hcon r hr i
    exact forces_compl_iff.1 h1 q le_rfl (h.mono hq)
  · intro h
    refine forces_iff_dense.2 fun q hq ↦ ?_
    obtain ⟨r, hr, i, hi⟩ := h q hq
    exact ⟨r, hr, hi.of_le (le_iSup b i)⟩

theorem forces_sup_iff {p : P} {a b : ForcingAlgebra P} :
    Forces p (a ⊔ b) ↔ ∀ q ≤ p, ∃ r ≤ q, Forces r a ∨ Forces r b := by
  rw [sup_eq_iSup, forces_iSup_iff]
  simp only [Bool.exists_bool, cond_false, cond_true, or_comm]

theorem forces_himp_iff {p : P} {a b : ForcingAlgebra P} :
    Forces p (a ⇨ b) ↔ ∀ q ≤ p, Forces q a → Forces q b := by
  constructor
  · intro h q hq hqa
    exact (forces_inf_iff.2 ⟨h.mono hq, hqa⟩).of_le himp_inf_le
  · intro h
    rw [himp_eq, forces_sup_iff]
    intro q hq
    by_cases h1 : ∃ r ≤ q, Forces r a
    · obtain ⟨r, hr, hra⟩ := h1
      exact ⟨r, hr, .inl (h r (hr.trans hq) hra)⟩
    · push Not at h1
      exact ⟨q, le_rfl, .inr (forces_compl_iff.2 h1)⟩

/-- [The value of a condition](goal), the least element that it forces. -/
def value (p : P) : ForcingAlgebra P := Regular.toRegular (LowerSet.Iic p)

/-- [A condition forces b if and only if its value is at most b](goal). -/
theorem value_le_iff {p : P} {b : ForcingAlgebra P} : value p ≤ b ↔ Forces p b :=
  ((Regular.gi (α := LowerSet P)).gc _ _).trans LowerSet.Iic_le

theorem forces_value (p : P) : Forces p (value p) := value_le_iff.1 le_rfl

/-- [The condition q forces the value of p if and only if the conditions below p and q are dense
below q](goal). -/
theorem forces_value_iff {p q : P} : Forces q (value p) ↔ ∀ r ≤ q, ∃ s ≤ r, s ≤ p := by
  change q ∈ (LowerSet.Iic p)ᶜᶜ ↔ _
  rw [mem_compl_iff]
  refine forall₂_congr fun r _ ↦ ?_
  rw [mem_compl_iff]
  push Not
  exact Iff.rfl

theorem value_mono {p q : P} (h : p ≤ q) : value p ≤ value q :=
  value_le_iff.2 ((forces_value q).mono h)

theorem value_ne_bot (p : P) : value p ≠ ⊥ := fun h ↦ not_forces_bot p (h ▸ forces_value p)

/-- [A nonzero element](hyp:hb) [is forced by some condition](goal). -/
theorem exists_forces {b : ForcingAlgebra P} (hb : b ≠ ⊥) : ∃ p, Forces p b := by
  by_contra! hcon
  exact hb (bot_unique (le_iff.2 fun p hp ↦ absurd hp (hcon p)))

/-- [Every element is the supremum of the values of the conditions that force it](goal). -/
theorem eq_iSup_value (b : ForcingAlgebra P) : b = ⨆ p : {p // Forces p b}, value p.1 :=
  le_antisymm (le_iff.2 fun p hp ↦ (forces_value p).of_le
    (le_iSup (fun p : {p // Forces p b} ↦ value p.1) ⟨p, hp⟩))
    (iSup_le fun p ↦ value_le_iff.2 p.2)

end ForcingAlgebra

end Toolkit.Foundations.SetTheory
