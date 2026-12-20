module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceProductCategory
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageMinimality
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology BorelHierarchy
open scoped Ordinal

private def zeroTail (N : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ n ≥ N, x n = false}

/-- The eventually zero points of the binary product. -/
def eventuallyZeroBool : Set (ℕ → Bool) := {x | ∃ N, ∀ n ≥ N, x n = false}

/-- Binary matrices whose rows are each eventually zero. -/
def eventuallyZeroBoolRows : Set (ℕ → ℕ → Bool) :=
  {x | ∀ i, x i ∈ eventuallyZeroBool}

theorem mem_eventuallyZeroBoolRows (x : ℕ → ℕ → Bool) :
    x ∈ eventuallyZeroBoolRows ↔ ∀ i, ∃ N, ∀ n ≥ N, x i n = false := Iff.rfl

private theorem zeroTail_union : eventuallyZeroBool = ⋃ N, zeroTail N := by
  ext x
  change (∃ N, x ∈ zeroTail N) ↔ x ∈ ⋃ N, zeroTail N
  exact mem_iUnion.symm

private theorem closed_zeroTail (N : ℕ) : IsClosed (zeroTail N) := by
  have heq : zeroTail N = ⋂ n : {n : ℕ // N ≤ n}, {x : ℕ → Bool | x n.val = false} := by
    ext x
    exact ⟨fun hx ↦ mem_iInter.mpr fun n ↦ hx n.val n.property,
      fun hx n hn ↦ mem_iInter.mp hx ⟨n, hn⟩⟩
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_eq (continuous_apply n.val) continuous_const

private theorem nowhereDense_zeroTail (N : ℕ) : IsNowhereDense (zeroTail N) := by
  change interior (closure (zeroTail N)) = ∅
  rw [(closed_zeroTail N).closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp isOpen_interior x hx
  let m := max N (I.sup id + 1)
  have hmN : N ≤ m := le_max_left _ _
  have hmI : m ∉ I := by
    intro hm
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
    have hge : I.sup id + 1 ≤ m := le_max_right _ _
    omega
  let y := Function.update x m true
  have hy : y ∈ (I : Set ℕ).pi U := by
    intro n hn
    have hne : n ≠ m := fun he ↦ hmI (he ▸ hn)
    simpa [y, Function.update_of_ne hne] using (hU n hn).2
  have hfalse : y m = false := interior_subset (hsub hy) m hmN
  simp [y] at hfalse

private theorem dense_eventuallyZeroBool : Dense eventuallyZeroBool := by
  intro x
  let truncate (N : ℕ) : ℕ → Bool := fun m ↦ if m < N then x m else false
  have hlim : Tendsto truncate atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro m
    apply tendsto_const_nhds.congr'
    refine eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩
    simp [truncate, (Nat.lt_succ_self m).trans_le hn]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun N ↦
    ⟨N, fun n hn ↦ by simp [truncate, not_lt_of_ge hn]⟩)

private theorem countable_eventuallyZeroBool : Countable eventuallyZeroBool := by
  change eventuallyZeroBool.Countable
  rw [zeroTail_union]
  apply countable_iUnion
  intro N
  let take : zeroTail N → Fin N → Bool := fun x n ↦ x.val n.val
  have hinj : Function.Injective take := by
    intro x y h
    apply Subtype.ext
    funext n
    by_cases hn : n < N
    · exact congrFun h ⟨n, hn⟩
    · rw [x.property n (le_of_not_gt hn), y.property n (le_of_not_gt hn)]
  exact hinj.countable

/-- The countable power of the finite-support binary rows is not third additive. -/
theorem not_isSigma_three_eventuallyZeroBoolRows :
    ¬ IsSigma (ℕ → ℕ → Bool) 3 eventuallyZeroBoolRows := by
  intro hSigma
  let D := eventuallyZeroBool
  let _ : TopologicalSpace D := ⊥
  let _ : DiscreteTopology D := discreteTopology_bot _
  let _ : Countable D := countable_eventuallyZeroBool
  let _ : Nonempty D := ⟨⟨fun _ ↦ false, ⟨0, fun _ _ ↦ rfl⟩⟩⟩
  let f : D → (ℕ → Bool) := Subtype.val
  have hr : range f = eventuallyZeroBool := Subtype.range_coe
  have hd : DenseRange f := by rw [DenseRange, hr]; exact dense_eventuallyZeroBool
  have hm : IsMeagre (range f) := by
    rw [hr, zeroTail_union]
    exact isMeagre_iUnion fun n ↦ (nowhereDense_zeroTail n).isMeagre
  apply not_countable_union_isGδ_pi_range f continuous_of_discreteTopology hd hm
  obtain ⟨Z, q, hq, hEq⟩ := hSigma.exists_iUnion_lowerPi
    (show (1 : Ordinal.{0}) < 3 by exact_mod_cast (show (1 : ℕ) < 3 by decide))
  refine ⟨Z, fun i ↦ ?_, ?_⟩
  · have hTwo : q i ≤ 2 := by
      by_contra hn
      have h3 : (2 : Ordinal.{0}) + 1 ≤ q i :=
        Order.add_one_le_of_lt (lt_of_not_ge hn)
      have hThree : (3 : Ordinal.{0}) ≤ q i := by
        simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using h3
      exact (not_lt_of_ge hThree) (hq i).2.1
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ℕ → ℕ → Bool)
    exact BorelHierarchy.isGδ_of_isPi_two ((hq i).2.2.mono (hq i).1 hTwo)
  · rw [hr]
    exact hEq

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
