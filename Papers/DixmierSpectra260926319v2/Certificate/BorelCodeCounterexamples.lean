module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTruthAssignment
import Mathlib.Tactic.Choose

/-!
# Finite paths and real counterexamples for Borel codes

Reachability is a test on a finite list of child choices. Failure of
an inclusion between represented sets is witnessed by a point and
two truth reals, one with root bit one and one with root bit zero.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set

/-- Check the active edges along a finite list of child choices. -/
def ActivePath (labels : Labels) : Address → List ℕ → Prop
  | _, [] => True
  | p, n :: ns =>
      (labels p = 2 ∨ labels p = 1 ∧ n = 0) ∧ ActivePath labels (p ++ [n]) ns

theorem activePath_append (labels : Labels) (p : Address) (xs ys : List ℕ) :
    ActivePath labels p (xs ++ ys) ↔
      ActivePath labels p xs ∧ ActivePath labels (p ++ xs) ys := by
  induction xs generalizing p with
  | nil => simp [ActivePath]
  | cons n ns ih => simp [ActivePath, ih, List.append_assoc, and_assoc]

private theorem ReachableFrom.follow_activePath {labels : Labels} {root p : Address}
    {xs : List ℕ} (hp : ReachableFrom labels root p)
    (hPath : ActivePath labels p xs) : ReachableFrom labels root (p ++ xs) := by
  induction xs generalizing p with
  | nil => simpa using hp
  | cons n ns ih =>
      change (labels p = 2 ∨ labels p = 1 ∧ n = 0) ∧
        ActivePath labels (p ++ [n]) ns at hPath
      have hStep : ReachableFrom labels root (p ++ [n]) :=
        .step hp ⟨n, rfl, hPath.1⟩
      simpa [List.append_assoc] using ih hStep hPath.2

/-- Reachable addresses are exactly those obtained by following a finite
active path from the root. -/
theorem reachableFrom_iff_exists_activePath (labels : Labels) (root p : Address) :
    ReachableFrom labels root p ↔
      ∃ xs : List ℕ, p = root ++ xs ∧ ActivePath labels root xs := by
  constructor
  · intro hp
    induction hp with
    | root => exact ⟨[], by simp, trivial⟩
    | step _ hChild ih =>
        obtain ⟨xs, rfl, hPath⟩ := ih
        obtain ⟨n, rfl, hNode⟩ := hChild
        refine ⟨xs ++ [n], by simp [List.append_assoc], ?_⟩
        apply (activePath_append labels root xs [n]).mpr
        exact ⟨hPath, hNode, trivial⟩
  · rintro ⟨xs, rfl, hPath⟩
    exact ReachableFrom.follow_activePath .root hPath

/-- The truth-assignment check only needs the local equations at the
endpoints of finite active paths. -/
theorem truthAssignment_iff_finitePaths (labels : Labels) (leaf : ℕ → Prop)
    (root : Address) (r : ℕ → ℕ) :
    TruthAssignment labels leaf root r ↔
      ∀ xs : List ℕ, ActivePath labels root xs →
        NodeTruth labels leaf (labelsOfReal r) (root ++ xs) := by
  constructor
  · intro h xs hs
    exact h _ ((reachableFrom_iff_exists_activePath labels root (root ++ xs)).mpr ⟨xs, rfl, hs⟩)
  · intro h p hp
    obtain ⟨xs, rfl, hs⟩ := (reachableFrom_iff_exists_activePath labels root p).mp hp
    exact h xs hs

/-- An accessible labeled tree has a denotation for every fixed
generator sequence in the ambient Lean universe. -/
theorem exists_denotesAt_of_acc {X : Type*} {labels : Labels}
    (g : ℕ → Set X) {p : Address} (hp : Acc (Child labels) p) :
    ∃ S : Set X, DenotesAt labels g p S := by
  induction hp with
  | intro p _ ih =>
      match hTag : labels p with
      | 0 => exact ⟨∅, DenotesAt.empty hTag⟩
      | 1 =>
          obtain ⟨T, hT⟩ := ih (p ++ [0]) ⟨0, rfl, Or.inr ⟨hTag, rfl⟩⟩
          exact ⟨Tᶜ, DenotesAt.compl hTag hT⟩
      | 2 =>
          have hChild (n : ℕ) : ∃ T : Set X, DenotesAt labels g (p ++ [n]) T :=
            ih (p ++ [n]) ⟨n, rfl, Or.inl hTag⟩
          choose T hT using hChild
          exact ⟨⋃ n, T n, DenotesAt.iUnion T hTag hT⟩
      | n + 3 => exact ⟨g n, DenotesAt.basic n hTag⟩

/-- A real has a denotation exactly when its tree has no infinite branch. -/
theorem exists_represents_iff_forall_not_infiniteBranch {X : Type*} (g : ℕ → Set X)
    (r : ℕ → ℕ) :
    (∃ S : Set X, Represents g r S) ↔
      ∀ b : ℕ → ℕ, ¬ InfiniteBranchFrom (labelsOfReal r) [] b := by
  rw [← acc_iff_forall_not_infiniteBranchFrom (labelsOfReal r) []]
  constructor
  · rintro ⟨_, h⟩
    exact h.1
  · intro h
    obtain ⟨S, hS⟩ := exists_denotesAt_of_acc g h
    exact ⟨S, h, hS⟩

/-- Any violation of the inclusion of two represented sets has a point
and two reals satisfying the local truth equations. -/
theorem Represents.subset_iff_no_truthCounterexample {X : Type*} {g h : ℕ → Set X}
    {r s : ℕ → ℕ} {S T : Set X} (hS : Represents g r S) (hT : Represents h s T) :
    S ⊆ T ↔ ¬ ∃ (x : X) (u v : ℕ → ℕ),
      TruthAssignment (labelsOfReal r) (fun n => x ∈ g n) [] u ∧
      TruthAssignment (labelsOfReal s) (fun n => x ∈ h n) [] v ∧
      labelsOfReal u [] = 1 ∧ labelsOfReal v [] = 0 := by
  classical
  constructor
  · intro hIncluded
    rintro ⟨x, u, v, hu, hv, hOne, hZero⟩
    have hx := (hS.mem_iff_exists_truthAssignment x).mpr ⟨u, hu, hOne⟩
    have hxNot := (hT.not_mem_iff_exists_truthAssignment x).mpr ⟨v, hv, hZero⟩
    exact hxNot (hIncluded hx)
  · intro hNo x hx
    by_contra hxNot
    obtain ⟨u, hu, hOne⟩ := (hS.mem_iff_exists_truthAssignment x).mp hx
    obtain ⟨v, hv, hZero⟩ := (hT.not_mem_iff_exists_truthAssignment x).mp hxNot
    exact hNo ⟨x, u, v, hu, hv, hOne, hZero⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
