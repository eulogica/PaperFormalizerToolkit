module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachLimitExclusion
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SuccessorBanachRange

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Order SequenceGroups LimitDifference CanonicalModels
open scoped Ordinal

section Stabilization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

private theorem soleckiStage_succ_congr (H : PolishSubgroup G) (b c : CountableOrdinal)
    (h : soleckiStage H b = soleckiStage H c) :
    soleckiStage H b.succ = soleckiStage H c.succ := by
  apply PolishSubgroup.eq_of_subgroup_eq
  rw [soleckiStage_succ_subgroup_eq_firstInIntermediate H b (soleckiStage_contains H b),
    soleckiStage_succ_subgroup_eq_firstInIntermediate H c (soleckiStage_contains H c)]
  exact firstInIntermediate_congr H _ _ h _ _

/-- Once two adjacent Solecki stages agree, the successor and limit recursion
keeps every subsequent stage equal to them. -/
theorem soleckiStage_eq_of_adjacent_eq (H : PolishSubgroup G) (b : CountableOrdinal)
    (hAdjacent : soleckiStage H b = soleckiStage H b.succ)
    (a : CountableOrdinal) (hba : b.val ≤ a.val) : soleckiStage H a = soleckiStage H b := by
  refine (@Ordinal.limitRecOn
    (fun ξ : Ordinal.{0} ↦ ∀ hCount : ξ < ω₁, b.val ≤ ξ →
      soleckiStage H ⟨ξ, hCount⟩ = soleckiStage H b) a.val ?_ ?_ ?_) a.property hba
  · intro hCount hBound
    have hEq : b = ⟨0, hCount⟩ := Subtype.ext (le_antisymm hBound bot_le)
    rw [← hEq]
  · intro c ih hCount hBound
    let d : CountableOrdinal := ⟨c, (lt_add_one c).trans hCount⟩
    change soleckiStage H d.succ = soleckiStage H b
    rcases le_or_gt b.val c with h | h
    · exact (soleckiStage_succ_congr H d b (ih d.property h)).trans hAdjacent.symm
    · have hEq : b = d.succ := Subtype.ext (le_antisymm hBound (Order.add_one_le_of_lt h))
      rw [← hEq]
  · intro c hLimit ih hCount hBound
    let d : CountableOrdinal := ⟨c, hCount⟩
    apply PolishSubgroup.eq_of_subgroup_eq
    refine le_antisymm (soleckiStage_antitone H b d hBound) ?_
    rw [soleckiStage_limit_stage H d hLimit, PolishSubgroup.intersection_subgroup]
    refine le_iInf ?_
    intro n
    let j := chosenCofinalSystem.childLevel d n
    have hj := chosenCofinalSystem.childLevel_lt d hLimit.ne_bot n
    rcases le_total j.val b.val with hjb | hbj
    · exact soleckiStage_antitone H j b hjb
    · rw [ih j.val hj j.property hbj]

end Stabilization

/-- Proposition 11.3. A Banach presentation of a positive limit stage of a
Fréchet subspace forces its Solecki rank strictly below that limit. -/
-- @node: prop:proposition-banachable-limit
lemma banachable_limit {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [IsTopologicalGroup (Multiplicative F)]
    [PolishSpace (Multiplicative F)] (H : PolishSubgroup (Multiplicative F))
    (hH : H.IsIntrinsicFrechet) (a : CountableOrdinal) (ha : IsSuccLimit a.val)
    (hBanach : Nonempty (BanachRangePresentation F
      ((soleckiStage H a).subgroup : Set (Multiplicative F)))) :
    soleckiRank H < a.val := by
  obtain ⟨P⟩ := hBanach
  let : NormedAddCommGroup P.Carrier := P.instNormedAddCommGroup
  let : NormedSpace ℝ P.Carrier := P.instNormedSpace
  let : CompleteSpace P.Carrier := P.instCompleteSpace
  let : TopologicalSpace.SeparableSpace P.Carrier := P.instSeparableSpace
  have hP : operatorPolishRange P.embed P.injective = soleckiStage H a :=
    PolishSubgroup.eq_of_subgroup_eq _ _ (SetLike.coe_injective P.range_eq)
  obtain ⟨b, hb, hEq⟩ :=
    exists_earlier_stage_eq_of_limit_banach_model P.embed P.injective H hH a ha hP
  have hAdjacent : soleckiStage H b = soleckiStage H b.succ := by
    apply PolishSubgroup.eq_of_subgroup_eq
    refine le_antisymm ?_ (soleckiStage_antitone H b b.succ (lt_add_one _).le)
    rw [hEq]
    exact soleckiStage_antitone H b.succ a (Order.add_one_le_of_lt hb)
  obtain ⟨c, hc, hC⟩ := exists_soleckiRank_stage_eq H
  apply lt_of_le_of_lt _ hb
  rcases le_total c.val b.val with hcb | hbc
  · exact hc ▸ hcb
  · exact soleckiRank_le_of_stage_eq H b ((soleckiStage_eq_of_adjacent_eq H b hAdjacent c hbc).symm.trans hC)

end Papers.ComplexityPolishSubgroups20261115
