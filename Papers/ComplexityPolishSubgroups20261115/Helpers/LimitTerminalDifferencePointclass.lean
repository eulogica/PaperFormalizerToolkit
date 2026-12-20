module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitPointclassRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter BorelHierarchy
open scoped BigOperators Topology Ordinal

variable {H : Type*} [TopologicalSpace H]
  {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]

/-- The ℓ₁ condition on a sequence of continuous coordinate maps is an actual
countable union of closed bounds on its finite initial sums. -/
theorem isSigma_two_summable_coordinate_norms (e : ∀ n, H → E n) (he : ∀ n, Continuous (e n)) :
    IsSigma H 2 {x : H | Summable fun n ↦ ‖e n x‖} := by
  let F : ℕ → Set H := fun m ↦ ⋂ k : ℕ,
    {x | ∑ n ∈ Finset.range k, ‖e n x‖ ≤ (m : ℝ)}
  refine isSigma_two_iff_exists_closed.mpr ⟨F, fun m ↦ isClosed_iInter fun k ↦ ?_, ?_⟩
  · exact isClosed_le (continuous_finsetSum _ fun n _ ↦ (he n).norm) continuous_const
  · ext x
    simp only [F, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := exists_nat_ge (∑' n, ‖e n x‖)
      exact ⟨m, fun k ↦ (h.sum_le_tsum (Finset.range k) fun i _ ↦ norm_nonneg _).trans hm⟩
    · rintro ⟨m, hm⟩
      exact summable_of_sum_range_le (fun n ↦ norm_nonneg _) hm

/-- The late-small-partial-sum test used in the terminal hyperplane. -/
def terminalLateSmallSums (q : ℕ → H → ℝ) : Set H :=
  ⋂ j : ℕ, ⋂ K : ℕ, ⋃ k : {k : ℕ // K ≤ k},
    {x | ‖q k.val x‖ < 1 / (j + 1 : ℝ)}

theorem isPi_two_terminalLateSmallSums (q : ℕ → H → ℝ) (hq : ∀ k, Continuous (q k)) :
    IsPi H 2 (terminalLateSmallSums q) := by
  apply isPi_two_of_isGδ
  refine IsGδ.iInter fun j ↦ IsGδ.iInter_of_isOpen fun K ↦ isOpen_iUnion fun k ↦ ?_
  exact isOpen_lt (hq k.val).norm continuous_const

omit [TopologicalSpace H] in
/-- On a convergent scalar sequence the late-small-values condition is
equivalent to having limit zero. -/
theorem mem_terminalLateSmallSums_iff_of_tendsto (q : ℕ → H → ℝ) (x : H) (s : ℝ)
    (hs : Tendsto (fun k ↦ q k x) atTop (𝓝 s)) : x ∈ terminalLateSmallSums q ↔ s = 0 := by
  simp only [terminalLateSmallSums, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h
    by_contra hn
    have hε : 0 < ‖s‖ / 2 := div_pos (norm_pos_iff.mpr hn) (by norm_num)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hs (‖s‖ / 2) hε
    obtain ⟨k, hk⟩ := h j K
    have hd := hK k.val k.property
    have hTriangle : ‖s‖ ≤ dist (q k.val x) s + ‖q k.val x‖ := by
      simpa only [dist_zero_right, dist_comm s (q k.val x)] using dist_triangle s (q k.val x) 0
    linarith
  · rintro rfl j K
    obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.mp hs (1 / (j + 1 : ℝ)) (by positivity)
    exact ⟨⟨max K K', le_max_left _ _⟩, by
      simpa only [dist_zero_right] using hK' (max K K') (le_max_right _ _)⟩

/-- The terminal hyperplane trace is the difference of the late-small-sums
class and the complement of the summable coordinate domain. -/
theorem isDifferencePi_two_terminal_coordinate_kernel
    [∀ n, NormedSpace ℝ (E n)]
    (e : ∀ n, H → E n) (he : ∀ n, Continuous (e n))
    (f : ∀ n, E n →L[ℝ] ℝ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    IsDifferencePi H 2 {x : H | (Summable fun n ↦ ‖e n x‖) ∧ (∑' n, f n (e n x)) = 0} := by
  let q : ℕ → H → ℝ := fun k x ↦ ∑ n ∈ Finset.range k, f n (e n x)
  have hq (k : ℕ) : Continuous (q k) :=
    continuous_finsetSum _ fun n _ ↦ (f n).continuous.comp (he n)
  refine ⟨terminalLateSmallSums q, {x : H | Summable fun n ↦ ‖e n x‖}ᶜ,
    isPi_two_terminalLateSmallSums q hq, ?_, ?_⟩
  · simpa only [IsPi, compl_compl] using isSigma_two_summable_coordinate_norms e he
  · ext x
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_compl_iff, not_not]
    rw [@and_comm (x ∈ terminalLateSmallSums q) (Summable fun n ↦ ‖e n x‖)]
    apply and_congr_right
    intro hE
    have hNorm : Summable fun n ↦ ‖f n (e n x)‖ := by
      refine hE.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      exact ((f n).le_opNorm (e n x)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (e n x)))
    exact (mem_terminalLateSmallSums_iff_of_tendsto q x _ hNorm.of_norm.hasSum.tendsto_sum_nat).symm

end Papers.ComplexityPolishSubgroups20261115
