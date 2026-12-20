module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ManuscriptExponentialUltrametric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchPositiveFractionalExamples

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open BorelHierarchy CosetComplexity FractionalOrdinal Order Set Topology TopologicalSpace
open scoped Ordinal

variable {G : Type*} [CommGroup G] [tG : TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G]

local instance : PolishSpace G where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
  toIsCompletelyMetrizableSpace :=
    ⟨⟨nonarchDiscreteGroupMetric, nonarchDiscreteGroupMetric_topology tG,
      nonarchDiscreteGroupMetric_complete⟩⟩

/-- The ranked-tree realization with the actual exponential coefficient metric.
The original ambient product topology is the topology of that metric on each coefficient. -/
theorem exists_nonarchLeafExample_on_exponentialPower (s : CofinalSystem)
    (ξ : FractionalOrdinal)
    (hξ : (∃ a : CountableOrdinal, a.val ≠ 0 ∧ ξ = whole a) ∨
      ∃ a : CountableOrdinal, ξ = half a) :
    ∃ α : CountableOrdinal, NonarchLeafExample (s.Ambient α (ManuscriptSequenceGroup G)) ξ := by
  let H := ManuscriptSequenceGroup G
  let m : NormedCommGroup H := manuscriptExponentialNormedCommGroup (G := G)
  have hComplete : @CompleteSpace H m.toMetricSpace.toUniformSpace :=
    manuscriptExponentialMetric_complete (G := G)
  let t := m.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hSecond : @SecondCountableTopology H t := manuscriptSequenceMetric_secondCountable (G := G)
  let e := manuscriptSequenceCoordinateEquiv (G := G)
  have he : @Continuous H (PNat → G) t Pi.topologicalSpace e := continuous_id
  have heInv : @Continuous (PNat → G) H Pi.topologicalSpace t e.symm := continuous_id
  exact @CofinalSystem.exists_nonarchLeafExample_on_product
    G _ tG _ _ _ H m hComplete hSecond e he heInv s ξ hξ

/-- Every half index is realized by the specified graph on the exact exponential power. -/
theorem nonarchStageOnManuscriptExponentialPower_realizes_half (s : CofinalSystem)
    (a : CountableOrdinal) :
    ∃ (α : CountableOrdinal) (hα : α.val ≠ 0),
      let N := s.nonarchStageOnManuscriptExponentialPower (G := G) hα
      ¬ IsOpen (N.subgroup : Set (s.Ambient α (ManuscriptSequenceGroup G))) ∧
        @NonarchimedeanGroup N.subgroup _ N.topology ∧
        @HasCompatibleCompleteLeftInvariantMetric N.subgroup _ N.topology ∧
        cosetBorelIndex N = half a := by
  obtain ⟨lim, n, hLim, ha⟩ := a.exists_limitBase_add_nat
  let k : CountableOrdinal := ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩
  let α := (CountableOrdinal.one.add lim).add k
  let ρ := lim.add k
  have hρ : ρ = a := Subtype.ext ha.symm
  have hα : α.val ≠ 0 :=
    ne_of_gt ((zero_lt_one.trans_le (le_self_add : (1 : Ordinal) ≤ 1 + lim.val)).trans_le le_self_add)
  let H := ManuscriptSequenceGroup G
  let : NormedCommGroup H := manuscriptExponentialNormedCommGroup (G := G)
  let : CompleteSpace H := manuscriptExponentialMetric_complete (G := G)
  let : SecondCountableTopology H := manuscriptSequenceMetric_secondCountable (G := G)
  let e := manuscriptSequenceCoordinateEquiv (G := G)
  have he : Continuous e := continuous_id
  have heInv : Continuous e.symm := continuous_id
  let N := s.nonarchStageOnManuscriptExponentialPower (G := G) hα
  let A := s.Ambient α H
  let _ : PseudoMetricSpace A := pseudoMetrizableSpacePseudoMetric A
  let _ : TopologicalSpace A := Pi.topologicalSpace
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  have hClass := (theorem_complexity_nAP e he heInv s α lim n hLim rfl).2.2
  have hIndex : cosetBorelIndex N = half ρ := by
    cases n with
    | zero =>
      have hρlim : ρ = lim := Subtype.ext (by change lim.val + 0 = lim.val; exact add_zero _)
      have hNo : ¬ ∃ b : Ordinal, lim.val = b + 1 := by
        rintro ⟨b, hb⟩
        rcases hLim with hZero | hLimit
        · exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) (hb.symm.trans hZero)
        · exact hLimit.succ_ne b (by rw [Order.succ_eq_add_one, ← hb])
      rw [hρlim]
      exact borelIndex_eq_half_of_exact_nonsuccessor_sigma N.borel_carrier lim hNo
        (hClass.1 rfl).1 (hClass.1 rfl).2
    | succ j =>
      have hSucc : ∃ b : Ordinal, ρ.val = b + 1 := ⟨lim.val + j, by
        change lim.val + (j.succ : ℕ) = (lim.val + j) + 1
        simp only [Nat.cast_succ, add_assoc]⟩
      have hLevel : successorRank ρ.val = 1 + lim.val + ((j + 1 : ℕ) : Ordinal) + 1 := by
        change 1 + (lim.val + ((j + 1 : ℕ) : Ordinal)) + 1 = _
        simp only [add_assoc]
      have hDiff := hClass.2 (Nat.succ_ne_zero _)
      apply borelIndex_eq_half_of_exact_successor_difference N.borel_carrier ρ hSucc
      · rw [hLevel]
        exact hDiff.1
      · rw [hLevel]
        exact hDiff.2
  have hNonopen : ¬ IsOpen (N.subgroup : Set A) := by
    intro hOpen
    have hClosed := N.subgroup.isClosed_of_isOpen hOpen
    have hPi : IsPi A 1 (N.subgroup : Set A) := (isPi_one_iff A).2 hClosed
    have hIndex0 : cosetBorelIndex N ≤ whole CountableOrdinal.zero := by
      apply borelIndex_le_of_cumulative A _ N.borel_carrier
      have hNo : ¬ ∃ b : Ordinal, CountableOrdinal.zero.val = b + 1 := by
        rintro ⟨b, hb⟩
        exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) hb.symm
      exact (cumulative_whole_of_not_successor A CountableOrdinal.zero hNo _).2
        (by simpa only [show CountableOrdinal.zero.val = 0 from rfl, add_zero] using hPi)
    rw [hIndex] at hIndex0
    rcases lt_iff.mp (lt_of_le_of_ne hIndex0 (by
        intro h
        have hTag := congrArg tag h
        simp only [tag_half, tag_whole] at hTag
        omega)) with hBase | ⟨_, hTag⟩
    · exact (not_lt_of_ge (show (0 : Ordinal) ≤ (base (half ρ)).val from zero_le)) hBase
    · exact (Nat.not_lt_zero _) hTag
  exact ⟨α, hα, hNonopen, s.nonarchStage_nonarchimedean_of_product hα e he heInv,
    s.nonarchStage_cli hα e heInv s.nonarchBefore_cli (nonarchSigma_cli G),
    hIndex.trans (congrArg half hρ)⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

#print axioms Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem.exists_nonarchLeafExample_on_exponentialPower
#print axioms Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem.nonarchStageOnManuscriptExponentialPower_realizes_half
