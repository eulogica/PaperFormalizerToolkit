module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetExactIndexModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetBeforeModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetRootModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactUpperFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRealizationIndices
public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexityP

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Order Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

local instance : CompleteSpace (Multiplicative ℝ) := inferInstanceAs (CompleteSpace ℝ)
local instance : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)

local instance (s : CofinalSystem) (α : CountableOrdinal) :
    PolishSpace (Multiplicative (s.Ambient α ℝ)) :=
  inferInstanceAs (PolishSpace (s.Ambient α ℝ))

private theorem nondiscreteMultiplicativeReal : ¬ DiscreteTopology (Multiplicative ℝ) := by
  intro h
  exact not_isOpen_singleton (0 : ℝ) (@isOpen_discrete ℝ _ h _)

private theorem no_succ_of_zero_or_limit {lim : CountableOrdinal}
    (h : lim.val = 0 ∨ IsSuccLimit lim.val) : ¬ ∃ b : Ordinal.{0}, lim.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases h with h | h
  · exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) (hb.symm.trans h)
  · exact h.succ_ne b (by rw [Order.succ_eq_add_one, ← hb])

private theorem carrier_ne_univ_of_index_ne_zero {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [PolishSpace A] {N : PolishSubgroup A}
    (h : cosetBorelIndex N ≠ whole CountableOrdinal.zero) : (N.subgroup : Set A) ≠ Set.univ := by
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  intro hUniv
  apply h
  refine borelIndex_eq_whole_of_nonsuccessor_pi_and_no_lower_pi N.borel_carrier CountableOrdinal.zero
    (no_succ_of_zero_or_limit (Or.inl rfl)) ?_ ?_
  · rw [hUniv]
    simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using
      (isPi_one_iff A).mpr (isClosed_univ : IsClosed (Set.univ : Set A))
  · intro b hb hLt _
    exact (not_lt_of_ge (Order.one_le_iff_ne_zero.mpr (ne_of_gt hb)))
      (by simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using hLt)

private def realLeafTail (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

variable (s : CofinalSystem)

private theorem limitIntegralFrechetLeaf (lim : CountableOrdinal) (hLim : IsSuccLimit lim.val) :
    FrechetIndexRealization (s.Ambient lim ℝ) (whole lim) := by
  let A := s.Ambient lim (Multiplicative ℝ)
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let N := s.exactBeforePolishSubgroup (G := Multiplicative ℝ) (α := lim) (γ := lim)
  have hIndex : lim.val = 1 + lim.val + (0 : ℕ) := by
    simp only [Nat.cast_zero, add_zero, Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)]
  have hClass := (theorem_complexity_P nondiscreteMultiplicativeReal s lim lim 0 (Or.inr hLim) hIndex).1 hLim
  have hRank : wholeRank lim = lim.val := by
    rw [wholeRank, if_neg (no_succ_of_zero_or_limit (Or.inr hLim)),
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)]
  have hExact : cosetBorelIndex N = whole lim := by
    apply borelIndex_eq_whole_of_exact_pi N.borel_carrier lim
    · rw [hRank]; exact hClass.2.1
    · rw [hRank]; exact hClass.2.2
  have hRange : Set.range (s.linearBeforeLeaf (Z := ℝ) (α := lim) (γ := lim)) = (N.subgroup : Set A) :=
    (s.range_linearBeforeLeaf (Z := ℝ) (α := lim) (γ := lim)).trans
      (Set.ext fun x ↦ (s.mem_beforeSubgroup x lim.val).symm)
  refine frechetIndexRealization_of_polishedRange (s.separableFrechetBeforeModel (Z := ℝ) (α := lim) (γ := lim))
    (s.linearBeforeLeaf (Z := ℝ) (α := lim) (γ := lim)) s.linearBeforeLeaf_injective hRange
    (carrier_ne_univ_of_index_ne_zero (N := N) ?_) hExact
  rw [hExact]
  intro h
  exact hLim.ne_bot (congrArg (fun ξ ↦ (base ξ).val) h)

private theorem successorIntegralFrechetLeaf (lim : CountableOrdinal) (n : ℕ)
    (hLim : lim.val = 0 ∨ IsSuccLimit lim.val) :
    FrechetIndexRealization (s.Ambient ((CountableOrdinal.one.add lim).add (realLeafTail n)) ℝ)
      (whole (lim.add (realLeafTail n)).succ) := by
  let α := (CountableOrdinal.one.add lim).add (realLeafTail n)
  let σ := (lim.add (realLeafTail n)).succ
  let A := s.Ambient α (Multiplicative ℝ)
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let N := s.exactStagePolishSubgroup (G := Multiplicative ℝ) (α := α) (γ := α.val)
  have hClass := (theorem_complexity_P nondiscreteMultiplicativeReal s α lim n hLim rfl).2.2.1
  have hRank : wholeRank σ = 1 + lim.val + n + 2 := by
    rw [wholeRank, if_pos ⟨lim.val + n, rfl⟩]
    change (1 : Ordinal.{0}) + (lim.val + n + 1) + 1 = 1 + lim.val + n + 2
    simp only [add_assoc, one_add_one_eq_two]
  have hExact : cosetBorelIndex N = whole σ := by
    apply borelIndex_eq_whole_of_exact_pi N.borel_carrier σ
    · rw [hRank]; exact hClass.1
    · rw [hRank]; exact hClass.2
  have hRange : Set.range (s.linearStageLeaf (Z := ℝ) (α := α) (γ := α.val)) = (N.subgroup : Set A) :=
    (s.range_linearStageLeaf (Z := ℝ) (α := α) (γ := α.val)).trans
      (Set.ext fun x ↦ (s.mem_stageSubgroup x α.val).symm)
  refine frechetIndexRealization_of_polishedRange (s.separableFrechetStageModel (Z := ℝ) (α := α) (γ := α.val))
    (s.linearStageLeaf (Z := ℝ) (α := α) (γ := α.val)) s.linearStageLeaf_injective hRange
    (carrier_ne_univ_of_index_ne_zero (N := N) ?_) hExact
  rw [hExact]
  intro h
  exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) (lim.val + n)))
    (congrArg (fun ξ ↦ (base ξ).val) h)

private theorem positiveOfRealLeaf (lim : CountableOrdinal) (n : ℕ) :
    ((CountableOrdinal.one.add lim).add (realLeafTail n)).val ≠ 0 :=
  ne_of_gt ((zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + lim.val)).trans_le le_self_add)

private theorem nonsuccessorHalfFrechetLeaf (lim : CountableOrdinal)
    (hLim : lim.val = 0 ∨ IsSuccLimit lim.val) :
    FrechetIndexRealization (s.Ambient ((CountableOrdinal.one.add lim).add (realLeafTail 0)) ℝ) (half lim) := by
  let α := (CountableOrdinal.one.add lim).add (realLeafTail 0)
  let A := s.Ambient α (Multiplicative ℝ)
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  have hα : α.val ≠ 0 := positiveOfRealLeaf lim 0
  let N := s.summableRootPolishSubgroup (G := Multiplicative ℝ) hα
  have hClass := (theorem_complexity_P nondiscreteMultiplicativeReal s α lim 0 hLim rfl).2.2.2.2.1 rfl
  have hExact : cosetBorelIndex N = half lim :=
    borelIndex_eq_half_of_exact_nonsuccessor_sigma N.borel_carrier lim
      (no_succ_of_zero_or_limit hLim) hClass.1 hClass.2
  refine frechetIndexRealization_of_polishedRange (s.separableFrechetSummableModel (Z := ℝ) hα)
    (s.linearRootLeaf hα (summableRowLinear ℝ))
    (s.linearRootLeaf_injective hα _ (summableRowLinear_injective ℝ))
    (s.range_linearSummableRootLeaf hα) (carrier_ne_univ_of_index_ne_zero (N := N) ?_) hExact
  rw [hExact]
  intro h
  have hTag := congrArg tag h
  simp only [tag_half, tag_whole] at hTag
  omega

private theorem variationFrechetLeaf (lim : CountableOrdinal) (n : ℕ)
    (hLim : lim.val = 0 ∨ IsSuccLimit lim.val) :
    FrechetIndexRealization (s.Ambient ((CountableOrdinal.one.add lim).add (realLeafTail n)) ℝ)
      (if n = 0 then upper lim else half (lim.add (realLeafTail n))) := by
  let α := (CountableOrdinal.one.add lim).add (realLeafTail n)
  let A := s.Ambient α (Multiplicative ℝ)
  let : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  have hα : α.val ≠ 0 := positiveOfRealLeaf lim n
  let N := s.variationRootPolishSubgroup (G := Multiplicative ℝ) hα
  have hClass := (theorem_complexity_P nondiscreteMultiplicativeReal s α lim n hLim rfl).2.2.2.1
  have hExact : cosetBorelIndex N = (if n = 0 then upper lim else half (lim.add (realLeafTail n))) := by
    cases n with
    | zero =>
      rw [if_pos rfl]
      apply borelIndex_eq_upper_of_exact_nonsuccessor_difference N.borel_carrier lim (no_succ_of_zero_or_limit hLim)
      · simpa only [successorRank, Nat.cast_zero, add_zero] using hClass.1
      · simpa only [successorRank, Nat.cast_zero, add_zero] using hClass.2
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero _)]
      let ρ := lim.add (realLeafTail k.succ)
      have hSucc : ∃ b : Ordinal.{0}, ρ.val = b + 1 :=
        ⟨lim.val + k, by
          change lim.val + (k.succ : ℕ) = (lim.val + k) + 1
          simp only [Nat.cast_succ, add_assoc]⟩
      apply borelIndex_eq_half_of_exact_successor_difference N.borel_carrier ρ hSucc
      · simpa only [successorRank, show ρ.val = lim.val + (k.succ : ℕ) from rfl, add_assoc] using hClass.1
      · simpa only [successorRank, show ρ.val = lim.val + (k.succ : ℕ) from rfl, add_assoc] using hClass.2
  refine frechetIndexRealization_of_polishedRange (s.separableFrechetVariationModel (Z := ℝ) hα)
    (s.linearRootLeaf hα (variationRowLinear ℝ))
    (s.linearRootLeaf_injective hα _ (variationRowLinear_injective ℝ))
    (s.range_linearVariationRootLeaf hα) (carrier_ne_univ_of_index_ne_zero (N := N) ?_) hExact
  rw [hExact]
  split_ifs <;> intro h
  all_goals
    have hTag := congrArg tag h
    simp only [tag_half, tag_upper, tag_whole] at hTag
    omega

/-- Each positive index in the manuscript's `ℐ_Z` is attained in its literal
real leaf product by a proper Fréchet subspace. -/
theorem exists_frechetLeafRealization (ξ : FractionalOrdinal) (hξ : ξ ∈ realizationIndexZ)
    (hPositive : ξ ≠ whole CountableOrdinal.zero) :
    ∃ α : CountableOrdinal, FrechetIndexRealization (s.Ambient α ℝ) ξ := by
  rcases hξ with ⟨a, ha | ha⟩ | ⟨lim, hLim, rfl⟩
  · subst ξ
    obtain ⟨lim, n, hLim, ha⟩ := a.exists_limitBase_add_nat
    cases n with
    | zero =>
      have hA : a = lim := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using ha)
      subst a
      rcases hLim with h | h
      · exact (hPositive (congrArg whole (Subtype.ext h))).elim
      · exact ⟨lim, s.limitIntegralFrechetLeaf lim h⟩
    | succ k =>
      have hA : a = (lim.add (realLeafTail k)).succ := Subtype.ext (by
        change a.val = (lim.val + k) + 1
        simpa only [Nat.cast_succ, add_assoc] using ha)
      subst a
      exact ⟨_, s.successorIntegralFrechetLeaf lim k hLim⟩
  · subst ξ
    obtain ⟨lim, n, hLim, ha⟩ := a.exists_limitBase_add_nat
    cases n with
    | zero =>
      have hA : a = lim := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using ha)
      subst a
      exact ⟨_, s.nonsuccessorHalfFrechetLeaf lim hLim⟩
    | succ k =>
      have hA : a = lim.add (realLeafTail k.succ) := Subtype.ext ha
      subst a
      exact ⟨_, by simpa only [if_neg (Nat.succ_ne_zero k)] using s.variationFrechetLeaf lim k.succ hLim⟩
  · exact ⟨_, by simpa using s.variationFrechetLeaf lim 0 hLim⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
