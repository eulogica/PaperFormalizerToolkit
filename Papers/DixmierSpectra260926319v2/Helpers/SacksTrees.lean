module

public import Mathlib.SetTheory.Descriptive.Tree

/-!
# The ground Sacks poset

This module isolates the basic poset of rooted perfect binary trees used at a single Sacks step.
Its conditions are trees in the Mathlib prefix-closed-tree type. The order is reverse inclusion,
so a smaller tree is a stronger condition. This is only the ground-poset layer: iteration names,
intermediate-model Sacks posets, generic evaluation, and forcing truth remain separate obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.SacksTrees

open Descriptive

/-- A binary tree whose every node has two distinct extensions at the same later level. -/
def IsPerfect (T : Descriptive.tree Bool) : Prop :=
  ∀ s : List Bool, s ∈ T →
    ∃ t₀ t₁ : List Bool,
      s <+: t₀ ∧ s <+: t₁ ∧ t₀ ∈ T ∧ t₁ ∈ T ∧ t₀.length = t₁.length ∧ t₀ ≠ t₁

/-- A rooted perfect binary tree, ordered by reverse inclusion. -/
structure Condition where
  tree : Descriptive.tree Bool
  root_mem : [] ∈ tree
  perfect : IsPerfect tree

namespace Condition

/-- Extensionality reduces equality of Sacks conditions to equality of their trees. -/
theorem ext {p q : Condition} (h : p.tree = q.tree) : p = q := by
  cases p with
  | mk pt pr pp =>
    cases q with
    | mk qt qr qp =>
      change pt = qt at h
      cases h
      rfl

instance : LE Condition := ⟨fun p q => (p.tree : Set (List Bool)) ⊆ q.tree⟩

instance : PartialOrder Condition where
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hpq hqr := Set.Subset.trans hpq hqr
  le_antisymm p q hpq hqp := by
    apply ext
    exact SetLike.coe_injective (Set.Subset.antisymm hpq hqp)

/-- The full binary tree is the weakest Sacks condition. -/
def top : Condition where
  tree := ⊤
  root_mem := by simp
  perfect := by
    intro s hs
    refine ⟨s ++ [false], s ++ [true], ⟨[false], rfl⟩, ⟨[true], rfl⟩, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro h
      have h' : [false] = [true] := List.append_right_injective s h
      simp at h'

@[simp] theorem mem_top (s : List Bool) : s ∈ top.tree := by simp [top]

/-- Every condition is stronger than the full-tree condition. -/
theorem le_top (p : Condition) : p ≤ top := by
  intro s hs
  simp [top]

/-- Strengthening preserves membership of the common root. -/
theorem root_mem_of_le {p q : Condition} (hpq : p ≤ q) : [] ∈ q.tree :=
  hpq p.root_mem

end Condition

end Papers.DixmierSpectra260926319v2.SacksTrees

end
