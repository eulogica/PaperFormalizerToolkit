module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualAdjointTotal
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology CanonicalModels BidualImages WeakStarDerivative

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real operator-domain instance of Ostrovskii's published adjacent-stage
statement (Studia Math. 268 (2023), p. 293). The quotient is by the actual
canonical image. The stages use the bounded weak-star derivative on p. 291. -/
def OstrovskiiAdjacentStageStatement (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ¬ FiniteDimensional ℝ ((StrongBidual E) ⧸ (NormedSpace.inclusionInDoubleDual ℝ E).range) →
    ∀ η : CountableOrdinal, ∃ Γ : Submodule ℝ (StrongDual ℝ E),
      transfinite (pMWeakSubspace Γ) η ≠ univ ∧
      transfinite (pMWeakSubspace Γ) η.succ = univ

/-- Iterated weak-star derived sets stay in any weak-star closed superset. -/
theorem weakStar_transfinite_subset_of_isClosed {L C : Set (WeakDual ℝ E)}
    (hC : IsClosed C) (hL : L ⊆ C) (η : CountableOrdinal) : transfinite L η ⊆ C := by
  refine WellFoundedLT.induction (motive := fun b ↦ transfinite L b ⊆ C) η ?_
  intro b ih
  rw [transfinite_eq]
  by_cases hzero : b.val = 0
  · rw [if_pos hzero]
    exact hL
  · rw [if_neg hzero]
    refine iUnion_subset fun a ↦ ?_
    exact iUnion_subset fun n ↦ closure_minimal (fun _ h ↦ ih a.val a.property h.1) hC

/-- Fullness of any derived stage detects totality of the original subspace.
In particular totality is a local consequence of the adjacent-stage result. -/
theorem total_of_weakStar_transfinite_eq_univ (Γ : Submodule ℝ (StrongDual ℝ E))
    (η : CountableOrdinal) (hFull : transfinite (pMWeakSubspace Γ) η = univ) : MTotal Γ := by
  intro x hx
  let C : Set (WeakDual ℝ E) := {φ | φ x = 0}
  have hC : IsClosed C := isClosed_eq (WeakDual.eval_continuous x) continuous_const
  have hΓ : pMWeakSubspace Γ ⊆ C := by
    intro ψ hψ
    exact hx ⟨WeakDual.toStrongDual ψ, hψ⟩
  have hAll := weakStar_transfinite_subset_of_isClosed hC hΓ η
  rw [hFull] at hAll
  obtain ⟨f, -, hEval⟩ := exists_dual_vector'' ℝ x
  have hZero : f x = 0 := hAll (mem_univ (StrongDual.toWeakDual f))
  exact norm_eq_zero.mp (hEval.symm.trans hZero)

end Papers.ComplexityPolishSubgroups20261115
