module

public import Mathlib.Order.RelClasses

/-!
# Well-founded recursion with compatible preceding data

An extension rule is required to succeed on prefixes satisfying the
same local condition at every earlier index. A well-founded recursion
with an arbitrary fallback is shown to use the rule at every index.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Given a local extension on every valid prefix, construct a family
whose restriction to each prefix and next value satisfy the same rule.
The family may have a different value type at each index. -/
theorem exists_wellFoundedHistory_of_localExtensions
    {I : Type*} [Preorder I] [WellFoundedLT I]
    (A : I → Type*) [∀ i, Nonempty (A i)]
    (Valid : ∀ i, (∀ j, j < i → A j) → A i → Prop)
    (extend : ∀ (i : I) (past : ∀ j, j < i → A j),
      (∀ (j : I) (hj : j < i), Valid j (fun k hk => past k (hk.trans hj)) (past j hj)) →
        ∃ x, Valid i past x) :
    ∃ f : ∀ i, A i, ∀ i, Valid i (fun j _ => f j) (f i) := by
  classical
  let step (i : I) (past : ∀ j, j < i → A j) : A i :=
    if h : ∃ x, Valid i past x then Classical.choose h
    else Classical.choice (inferInstance : Nonempty (A i))
  let f : ∀ i, A i := wellFounded_lt.fix step
  have hFix (i : I) : f i = step i (fun j _ => f j) :=
    WellFounded.fix_eq wellFounded_lt step i
  refine ⟨f, fun i => wellFounded_lt.induction
    (C := fun j => Valid j (fun k _ => f k) (f j)) i ?_⟩
  intro i ih
  have hNext : ∃ x, Valid i (fun j _ => f j) x :=
    extend i (fun j _ => f j) (fun j hj => ih j hj)
  rw [hFix i]
  change Valid i (fun j _ => f j)
    (if h : ∃ x, Valid i (fun j _ => f j) x then Classical.choose h
      else Classical.choice (inferInstance : Nonempty (A i)))
  rw [dif_pos hNext]
  exact Classical.choose_spec hNext

end Papers.DixmierSpectra260926319v2.Certificate
