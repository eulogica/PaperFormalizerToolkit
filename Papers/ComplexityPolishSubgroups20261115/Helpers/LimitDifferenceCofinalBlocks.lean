module

public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter TopologicalSpace BidualImages
open scoped Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)

theorem countableOrdinal_succ_lt_of_isSuccLimit {a b : CountableOrdinal}
    (hLim : Order.IsSuccLimit b.val) (hab : a.val < b.val) : a.succ.val < b.val := by
  rw [CountableOrdinal.succ_val, ← Order.succ_eq_add_one]
  exact hLim.succ_lt hab

/-- The strictly increasing cofinal list of successor stages used in the
limit-difference construction. Its rank witnesses can use the next successors. -/
theorem exists_strictMono_cofinal_successors (limit : CountableOrdinal)
    (hLim : Order.IsSuccLimit limit.val) :
    ∃ δ : ℕ → CountableOrdinal,
      StrictMono (fun n ↦ (δ n).succ) ∧
      (∀ n, (δ n).succ.succ.val < limit.val) ∧
      ∀ ξ : CountableOrdinal, ξ.val < limit.val → ∃ n, ξ.val ≤ (δ n).succ.val := by
  obtain ⟨δ, hStrict, hBelow, hCofinal⟩ := SequenceGroups.exists_limit_sequence limit hLim
  refine ⟨δ, ?_, fun n ↦ countableOrdinal_succ_lt_of_isSuccLimit hLim
    (countableOrdinal_succ_lt_of_isSuccLimit hLim (hBelow n)), ?_⟩
  · intro m n hmn
    have h : (δ m).val < (δ n).val := hStrict hmn
    change (δ m).succ.val < (δ n).succ.val
    simp only [CountableOrdinal.succ_val, ← Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt h).trans_lt (Order.lt_succ (δ n).val)
  · intro ξ hξ
    obtain ⟨n, hn⟩ := hCofinal ξ.val hξ
    exact ⟨n, hn.trans (lt_add_one (δ n).val).le⟩

/-- Scaling a compact injective range witness by a positive scalar gives norm
at most one and the same literal range. -/
private theorem AdditiveHilbertRangeWitness.exists_norm_le_one {η : CountableOrdinal}
    (W : AdditiveHilbertRangeWitness η) : ∃ W' : AdditiveHilbertRangeWitness η, ‖W'.operator‖ ≤ 1 := by
  let d : ℝ := max 1 ‖W.operator‖
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  let c : ℝ := d⁻¹
  have hc : 0 < c := inv_pos.mpr hd
  let T : W.Domain →L[ℝ] RealSequenceHilbert := c • W.operator
  have hRange : range T = range W.operator := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, W.operator.map_smul c x⟩
    · rintro ⟨x, rfl⟩
      refine ⟨c⁻¹ • x, ?_⟩
      change c • W.operator (c⁻¹ • x) = W.operator x
      rw [map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hInj : Function.Injective T := by
    intro x y hxy
    apply W.injective
    have h := congrArg (fun v : RealSequenceHilbert ↦ c⁻¹ • v) hxy
    change c⁻¹ • (c • W.operator x) = c⁻¹ • (c • W.operator y) at h
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h
  have hSigma : BorelHierarchy.IsSigma RealSequenceHilbert (1 + η.val + 1) (range T) := by
    rw [hRange]
    exact W.range_sigma
  have hNotPi : ¬ BorelHierarchy.IsPi RealSequenceHilbert (1 + η.val + 1) (range T) := by
    rw [hRange]
    exact W.range_not_pi
  refine ⟨⟨W.Domain, W.separable_bidual, T, hInj, W.compact.smul c, hSigma, hNotPi⟩, ?_⟩
  change ‖c • W.operator‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  calc
    c * ‖W.operator‖ ≤ c * d := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
    _ = 1 := inv_mul_cancel₀ hd.ne'

theorem exists_norm_le_one_additiveHilbertRangeWitness (η : CountableOrdinal) :
    ∃ W : AdditiveHilbertRangeWitness η, ‖W.operator‖ ≤ 1 := by
  obtain ⟨limitBase, m, hLimit, hη⟩ := η.exists_limitBase_add_nat
  obtain ⟨W, _⟩ := thm_additive_ranges limitBase hLimit m
  have hEq : additiveRangePredecessor limitBase m = η := Subtype.ext hη.symm
  rw [← hEq]
  exact W.exists_norm_le_one

/-- The actual compact block operators, at successor ranks strictly above
their chosen predecessor stages and strictly below the prescribed limit. -/
theorem exists_limitDifference_cofinal_blocks (limit : CountableOrdinal)
    (hLim : Order.IsSuccLimit limit.val) :
    ∃ δ : ℕ → CountableOrdinal,
      StrictMono (fun n ↦ (δ n).succ) ∧
      (∀ n, (δ n).succ.succ.val < limit.val) ∧
      (∀ ξ : CountableOrdinal, ξ.val < limit.val → ∃ n, ξ.val ≤ (δ n).succ.val) ∧
      ∃ W : ∀ n, AdditiveHilbertRangeWitness (δ n).succ,
        ∀ n, ‖(W n).operator‖ ≤ 1 ∧ soleckiRank (W n).polishRange = (δ n).succ.succ.val := by
  obtain ⟨δ, hStrict, hBelow, hCofinal⟩ := exists_strictMono_cofinal_successors limit hLim
  choose W hNorm using fun n ↦ exists_norm_le_one_additiveHilbertRangeWitness (δ n).succ
  exact ⟨δ, hStrict, hBelow, hCofinal, W, fun n ↦ ⟨hNorm n, (W n).solecki_rank_and_relative_class.1⟩⟩

end Papers.ComplexityPolishSubgroups20261115
