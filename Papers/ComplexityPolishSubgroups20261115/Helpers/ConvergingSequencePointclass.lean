module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology BorelHierarchy
open scoped Ordinal

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- The set of parameters for which a continuous family of sequences is Cauchy
is third multiplicative. The closed tail tests use the non-strict Cauchy criterion. -/
theorem isPi_three_cauchySeq {row : X → ℕ → Y}
    (hrow : ∀ n, Continuous fun x ↦ row x n) :
    IsPi X 3 {x | CauchySeq (row x)} := by
  let tail : ℕ → ℕ → Set X := fun k N ↦
    ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
      {x | dist (row x m) (row x n) ≤ 1 / ((k : ℝ) + 1)}
  have hclosed (k N : ℕ) : IsClosed (tail k N) := by
    exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        isClosed_le ((hrow m).dist (hrow n)) continuous_const
  have hcriterion : {x | CauchySeq (row x)} = ⋂ k, ⋃ N, tail k N := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, tail]
    constructor
    · intro hx k
      have hp : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx _ hp
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).le⟩
    · intro hx
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans_lt hk⟩
  rw [hcriterion]
  change IsSigma X 3 (⋂ k, ⋃ N, tail k N)ᶜ
  rw [compl_iInter]
  have hTwoThree : (2 : Ordinal.{0}) < 3 := by
    exact_mod_cast (show (2 : ℕ) < 3 by decide)
  refine IsSigma.lowerUnion (fun _ ↦ 2) _ (fun _ ↦ ⟨by norm_num, hTwoThree⟩) ?_
  intro k
  rw [compl_compl]
  exact isSigma_two_iff_exists_closed.mpr ⟨tail k, hclosed k, rfl⟩

/-- Completeness converts the same Cauchy tests into an exact description of
the set of parameters whose sequence converges. -/
theorem isPi_three_convergent_sequence [CompleteSpace Y] {row : X → ℕ → Y}
    (hrow : ∀ n, Continuous fun x ↦ row x n) :
    IsPi X 3 {x | ∃ y, Tendsto (row x) atTop (𝓝 y)} := by
  have h : {x | ∃ y, Tendsto (row x) atTop (𝓝 y)} = {x | CauchySeq (row x)} := by
    ext x
    exact ⟨fun ⟨_, hy⟩ ↦ hy.cauchySeq, cauchySeq_tendsto_of_complete⟩
  rw [h]
  exact isPi_three_cauchySeq hrow

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
