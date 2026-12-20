module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
public import Mathlib.Data.Nat.Find

/-!
# Infinite branches in the real-code tree

An infinite branch is a sequence of natural-number child choices.
A nonaccessible node has a nonaccessible child. Choosing its least
index at each step constructs a branch.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

/-- The address after following the first `n` child choices from `p`. -/
def branchPath (p : Address) (b : ℕ → ℕ) : ℕ → Address
  | 0 => p
  | n + 1 => branchPath p b n ++ [b n]

/-- A sequence of child choices is a branch if every step is active. -/
def InfiniteBranchFrom (labels : Labels) (p : Address) (b : ℕ → ℕ) : Prop :=
  ∀ n, labels (branchPath p b n) = 2 ∨ labels (branchPath p b n) = 1 ∧ b n = 0

private theorem acc_noDescendingSequence {labels : Labels} {p : Address}
    (hp : Acc (Child labels) p) (t : ℕ → Address) (ht : t 0 = p)
    (hSteps : ∀ n, Child labels (t (n + 1)) (t n)) : False := by
  induction hp generalizing t with
  | intro p _ ih =>
      have hFirst : Child labels (t 1) p := by simpa only [ht] using hSteps 0
      exact ih (t 1) hFirst (fun n => t (n + 1)) rfl (fun n => hSteps (n + 1))

private theorem exists_nonaccessibleChild {labels : Labels} {p : Address}
    (hp : ¬ Acc (Child labels) p) :
    ∃ n : ℕ, (labels p = 2 ∨ labels p = 1 ∧ n = 0) ∧
      ¬ Acc (Child labels) (p ++ [n]) := by
  classical
  by_contra h
  apply hp
  refine Acc.intro p ?_
  rintro _ ⟨n, rfl, hn⟩
  by_contra hNot
  exact h ⟨n, hn, hNot⟩

/-- A sequence starts an infinite active branch whenever the root is
nonaccessible. The construction always takes the least eligible child. -/
theorem exists_infiniteBranchFrom_of_not_acc {labels : Labels} {p : Address}
    (hp : ¬ Acc (Child labels) p) : ∃ b : ℕ → ℕ, InfiniteBranchFrom labels p b := by
  classical
  let N := {q : Address // ¬ Acc (Child labels) q}
  let next (q : N) : ℕ := Nat.find (exists_nonaccessibleChild q.property)
  have hNext (q : N) : (labels q.val = 2 ∨ labels q.val = 1 ∧ next q = 0) ∧
      ¬ Acc (Child labels) (q.val ++ [next q]) :=
    Nat.find_spec (exists_nonaccessibleChild q.property)
  let step (q : N) : N := ⟨q.val ++ [next q], (hNext q).2⟩
  let walk : ℕ → N := Nat.rec (⟨p, hp⟩ : N) (fun _ q => step q)
  let b (n : ℕ) : ℕ := next (walk n)
  have hPath (n : ℕ) : branchPath p b n = (walk n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change branchPath p b n ++ [next (walk n)] = (walk n).val ++ [next (walk n)]
        rw [ih]
  refine ⟨b, fun n => ?_⟩
  rw [hPath]
  exact (hNext (walk n)).1

/-- Accessibility is equivalent to the universal no-infinite-branch
predicate on reals. -/
theorem acc_iff_forall_not_infiniteBranchFrom (labels : Labels) (p : Address) :
    Acc (Child labels) p ↔ ∀ b : ℕ → ℕ, ¬ InfiniteBranchFrom labels p b := by
  classical
  constructor
  · intro hp b hb
    apply acc_noDescendingSequence hp (branchPath p b) rfl
    intro n
    exact ⟨b n, rfl, hb n⟩
  · intro h
    by_contra hp
    obtain ⟨b, hb⟩ := exists_infiniteBranchFrom_of_not_acc hp
    exact h b hb

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
