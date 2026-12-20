module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactUpperFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootCLI
public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexityP
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Order Topology BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

private theorem no_succ_of_zero_or_limit {a : CountableOrdinal}
    (ha : a.val = 0 ∨ IsSuccLimit a.val) :
    ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases ha with hz | hlim
  · exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) (hb.symm.trans hz)
  · exact hlim.succ_ne b (by rw [Order.succ_eq_add_one, ← hb])

private theorem not_open_at_nonzero_index {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [PolishSpace A] (N : PolishSubgroup A)
    {ξ : FractionalOrdinal} (hIndex : cosetBorelIndex N = ξ)
    (hne : ξ ≠ whole CountableOrdinal.zero) : ¬ IsOpen (N.subgroup : Set A) := by
  intro hOpen
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  have hPi := (isPi_one_iff A).mpr (N.subgroup.isClosed_of_isOpen hOpen)
  have hC : Cumulative A (whole CountableOrdinal.zero) (N.subgroup : Set A) :=
    (cumulative_whole_of_not_successor A _ (no_succ_of_zero_or_limit (Or.inl rfl)) _).mpr
      (by simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using hPi)
  have hLeast : whole CountableOrdinal.zero ≤ cosetBorelIndex N := by
    apply le_of_not_gt
    intro h
    rcases lt_iff.mp h with hBase | ⟨_, hTag⟩
    · exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ (base (cosetBorelIndex N)).val from
        zero_le)) hBase
    · exact (Nat.not_lt_zero _) hTag
  exact hne (hIndex.symm.trans ((borelIndex_le_of_cumulative A _ N.borel_carrier hC).antisymm hLeast))

private def finiteLeafTail (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

namespace CofinalSystem

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G] [CompleteSpace G]
  [SecondCountableTopology G]

/-- Every nonzero index in the original subgroup construction list occurs
on the actual leaf product of the specified nondiscrete abelian base. -/
theorem exists_abelianSequenceLeafExample (hND : ¬ DiscreteTopology G)
    (ξ : FractionalOrdinal) (hne : ξ ≠ whole CountableOrdinal.zero)
    (hξ : (∃ a : CountableOrdinal, ξ = whole a ∨ ξ = half a) ∨
      ∃ a : CountableOrdinal, (a.val = 0 ∨ IsSuccLimit a.val) ∧ ξ = upper a) :
    ∃ α : CountableOrdinal, ∃ N : PolishSubgroup (s.Ambient α G),
      ¬ IsOpen (N.subgroup : Set (s.Ambient α G)) ∧
      @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
      cosetBorelIndex N = ξ := by
  rcases hξ with ⟨a, rfl | rfl⟩ | ⟨lim, hLim, rfl⟩
  · obtain ⟨lim, n, hLim, ha⟩ := a.exists_limitBase_add_nat
    cases n with
    | zero =>
      have haLim : a = lim := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using ha)
      subst a
      rcases hLim with hZero | hLim
      · exact (hne (congrArg whole (Subtype.ext hZero))).elim
      let A := s.Ambient lim G
      let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
      let _ : MeasurableSpace A := borel A
      let _ : BorelSpace A := ⟨rfl⟩
      let N := s.exactBeforePolishSubgroup (G := G) (α := lim) (γ := lim)
      have hShift := Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
      have hHeight : lim.val = 1 + lim.val + (0 : ℕ) := by
        simp only [Nat.cast_zero, add_zero, hShift]
      have hClass := (theorem_complexity_P hND s lim lim 0 (Or.inr hLim) hHeight).1 hLim
      have hRank : wholeRank lim = lim.val := by
        rw [wholeRank, if_neg (no_succ_of_zero_or_limit (Or.inr hLim)), hShift]
      have hIndex : cosetBorelIndex N = whole lim := by
        apply borelIndex_eq_whole_of_exact_pi N.borel_carrier lim
        · rw [hRank]
          exact hClass.2.1
        · rw [hRank]
          exact hClass.2.2
      exact ⟨lim, N, not_open_at_nonzero_index N hIndex hne,
        s.beforeProjectiveTopology_hasCompatibleCompleteLeftInvariantMetric, hIndex⟩
    | succ k =>
      let α := (CountableOrdinal.one.add lim).add (finiteLeafTail k)
      let A := s.Ambient α G
      let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
      let _ : MeasurableSpace A := borel A
      let _ : BorelSpace A := ⟨rfl⟩
      let N := s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)
      have haSucc : a.val = (lim.val + k) + 1 := by
        simpa only [Nat.cast_succ, add_assoc] using ha
      have hRank : wholeRank a = 1 + lim.val + k + 2 := by
        rw [wholeRank, if_pos ⟨lim.val + k, haSucc⟩, successorRank, haSucc]
        simp only [add_assoc, one_add_one_eq_two]
      have hClass := (theorem_complexity_P hND s α lim k hLim rfl).2.2.1
      have hIndex : cosetBorelIndex N = whole a := by
        apply borelIndex_eq_whole_of_exact_pi N.borel_carrier a
        · rw [hRank]
          exact hClass.1
        · rw [hRank]
          exact hClass.2
      exact ⟨α, N, not_open_at_nonzero_index N hIndex hne,
        s.stageTopology_hasCompatibleCompleteLeftInvariantMetric, hIndex⟩
  · obtain ⟨lim, n, hLim, ha⟩ := a.exists_limitBase_add_nat
    let α := (CountableOrdinal.one.add lim).add (finiteLeafTail n)
    let A := s.Ambient α G
    let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    let _ : MeasurableSpace A := borel A
    let _ : BorelSpace A := ⟨rfl⟩
    have hα : α.val ≠ 0 :=
      ne_of_gt ((zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + lim.val)).trans_le
        le_self_add)
    let S := s.summableRootPolishSubgroup (G := G) hα
    have hClass := (theorem_complexity_P hND s α lim n hLim rfl).2.2.2.2
    have hIndex : cosetBorelIndex S = half a := by
      cases n with
      | zero =>
        have haLim : a = lim := Subtype.ext (by simpa only [Nat.cast_zero, add_zero] using ha)
        rw [haLim]
        exact borelIndex_eq_half_of_exact_nonsuccessor_sigma S.borel_carrier lim
          (no_succ_of_zero_or_limit hLim) (hClass.1 rfl).1 (hClass.1 rfl).2
      | succ k =>
        have hSucc : ∃ b : Ordinal.{0}, a.val = b + 1 :=
          ⟨lim.val + k, by simpa only [Nat.cast_succ, add_assoc] using ha⟩
        have hD := hClass.2 (Nat.succ_ne_zero _)
        apply borelIndex_eq_half_of_exact_successor_difference S.borel_carrier a hSucc
        · simpa only [successorRank, ha, add_assoc] using hD.1
        · simpa only [successorRank, ha, add_assoc] using hD.2
    exact ⟨α, S, not_open_at_nonzero_index S hIndex hne,
      s.summableRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric hα, hIndex⟩
  · let α := CountableOrdinal.one.add lim
    let A := s.Ambient α G
    let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    let _ : MeasurableSpace A := borel A
    let _ : BorelSpace A := ⟨rfl⟩
    have hα : α.val ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + lim.val))
    let D := s.variationRootPolishSubgroup (G := G) hα
    have hHeight : α.val = 1 + lim.val + (0 : ℕ) := by
      simp only [α, CountableOrdinal.add_val, Nat.cast_zero, add_zero, CountableOrdinal.one]
    have hClass := (theorem_complexity_P hND s α lim 0 hLim hHeight).2.2.2.1
    have hIndex : cosetBorelIndex D = upper lim := by
      apply borelIndex_eq_upper_of_exact_nonsuccessor_difference D.borel_carrier lim
        (no_succ_of_zero_or_limit hLim)
      · simpa only [successorRank, Nat.cast_zero, add_zero] using hClass.1
      · simpa only [successorRank, Nat.cast_zero, add_zero] using hClass.2
    exact ⟨α, D, not_open_at_nonzero_index D hIndex hne,
      s.variationRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric hα, hIndex⟩

end CofinalSystem

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
