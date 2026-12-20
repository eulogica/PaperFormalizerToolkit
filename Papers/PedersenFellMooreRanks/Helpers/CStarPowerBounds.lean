module
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace Papers.PedersenFellMooreRanks

/-- If [an element is self-adjoint](hyp:hx) and [for every positive tolerance, the roots
of the norms of its successive powers are eventually at most a fixed real bound plus
that tolerance](hyp:h), then [the element's norm is at most that bound](goal). -/
lemma selfAdjoint_norm_le_of_power_root_bounds
    {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    (x : E) (hx : IsSelfAdjoint x) (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ‖x ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C + ε) :
    ‖x‖ ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  have hlt : N < 2 ^ N := Nat.lt_two_pow_self
  let n := 2 ^ N - 1
  have hn : N ≤ n := by dsimp [n]; omega
  have hpow : n + 1 = 2 ^ N := by dsimp [n]; omega
  have hcast : (n : ℝ) + 1 = ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hpow
  have hroot : ‖x ^ (n + 1)‖ ^ ((1 : ℝ) / ((n : ℝ) + 1)) = ‖x‖ := by
    rw [hpow, hx.norm_pow_two_pow, hcast, ← Real.rpow_natCast_mul (norm_nonneg x)]
    simp [one_div]
  rw [← hroot]
  exact hN n hn

/-- If [an element is self-adjoint](hyp:hx), [a real sequence bounds the norms of its
successive positive powers](hyp:hdom), and [the corresponding roots of the sequence
are eventually at most a fixed real bound plus any positive tolerance](hyp:h), then
[the element's norm is at most that bound](goal). -/
lemma selfAdjoint_norm_le_of_dominated_power_roots
    {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    (x : E) (hx : IsSelfAdjoint x) (u : ℕ → ℝ) (C : ℝ)
    (hdom : ∀ n, ‖x ^ (n + 1)‖ ≤ u n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      u n ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C + ε) :
    ‖x‖ ≤ C := by
  apply selfAdjoint_norm_le_of_power_root_bounds x hx C
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  exact (Real.rpow_le_rpow (norm_nonneg _) (hdom n) (by positivity)).trans (hN n hn)

/-- If [a real bound is nonnegative](hyp:hC), [a real sequence bounds the norms of the
successive positive powers of an element's adjoint times the element](hyp:hdom), and
[the corresponding roots of the sequence are eventually at most the square of the
bound plus any positive tolerance](hyp:h), then [the element's norm is at most the
bound](goal). -/
lemma norm_le_of_star_mul_self_dominated_power_roots
    {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    (x : E) (u : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdom : ∀ n, ‖(star x * x) ^ (n + 1)‖ ≤ u n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      u n ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤ C * C + ε) :
    ‖x‖ ≤ C := by
  have hsq := selfAdjoint_norm_le_of_dominated_power_roots
    (star x * x) (IsSelfAdjoint.star_mul_self x) u (C * C) hdom h
  rw [CStarRing.norm_star_mul_self] at hsq
  nlinarith [norm_nonneg x]

end Papers.PedersenFellMooreRanks

