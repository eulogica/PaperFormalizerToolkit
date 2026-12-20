module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceTerminalSoleckiRanks
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionRelativeClasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiAmbientDifferencePointclass

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set BorelHierarchy Order
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)
  (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val) (hND : ¬ DiscreteTopology G)

include hα hIndex hND in
theorem soleckiRank_terminalStage :
    soleckiRank (s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)) = ρ.val + 1 := by
  let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)
  apply s.soleckiRank_eq_succ_of_root_sandwich hα ρ hIndex P
    (s.summableRoot_subgroup_le_final_stage hα) s.stage_subgroup_le_before
    s.isPi_three_stage_in_exactBefore
  have hProper := (basic_complexity (G := G) s hND hα).1 α (pos_of_ne_zero hα) le_rfl
  intro hEqual
  apply (not_le_of_gt hProper)
  intro x hx
  apply (s.mem_stageSubgroup x α.val).1
  change x ∈ P.subgroup
  rw [hEqual]
  exact (s.mem_beforeSubgroup x α.val).2 hx

include hα hIndex hND in
/-- Exact ambient complexity of the literal convergent-row group over
the complete nondiscrete abelian base. -/
theorem exactPi_ambient_terminalStage :
    IsPi (s.Ambient α G) (1 + ρ.val + 2) (s.stageCarrier α.val) ∧
      ¬ IsSigma (s.Ambient α G) (1 + ρ.val + 2) (s.stageCarrier α.val) := by
  let F := s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex F
    (s.summableRoot_subgroup_le_final_stage hα) s.stage_subgroup_le_before
  have hF : (F.subgroup : Set (s.Ambient α G)) = s.stageCarrier α.val :=
    Set.ext fun x ↦ s.mem_stageSubgroup x α.val
  have hRelative := (basic_complexity (G := G) s hND hα).2.2.2
  rw [← hF]
  apply isPi_and_not_isSigma_ambient_of_relative_exactPiThree F ρ
  · change @IsPi (soleckiStage F ρ).subgroup (soleckiStage F ρ).topology 3
      {x | (x : s.Ambient α G) ∈ (F.subgroup : Set (s.Ambient α G))}
    rw [hStage, hF]
    exact hRelative.1
  · change ¬ @IsSigma (soleckiStage F ρ).subgroup (soleckiStage F ρ).topology 3
      {x | (x : s.Ambient α G) ∈ (F.subgroup : Set (s.Ambient α G))}
    rw [hStage, hF]
    exact hRelative.2

include hIndex hND in
/-- Exact ambient difference class of the literal vanishing-variation group. -/
theorem exactDifference_ambient_variationRoot :
    let D := s.variationRootPolishSubgroup (G := G) hα
    IsDifferencePi (s.Ambient α G) (1 + ρ.val + 1) (D.subgroup : Set (s.Ambient α G)) ∧
      ¬ IsDifferencePi (s.Ambient α G) (1 + ρ.val + 1) (D.subgroup : Set (s.Ambient α G))ᶜ := by
  let D := s.variationRootPolishSubgroup (G := G) hα
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex D
    (s.summableRoot_subgroup_le_variationRoot hα)
    ((s.variationRoot_subgroup_le_final_stage hα).trans s.stage_subgroup_le_before)
  have hD : (D.subgroup : Set (s.Ambient α G)) =
      s.variationCarrier (extendedLength (normGroupNorm G)) hα :=
    s.variationRootPolishSubgroup_carrier hα
  have hRelative := (basic_complexity (G := G) s hND hα).2.2.1
  apply exactDifference_ambient_of_relative_exactDifferencePiTwo D ρ
  · change @IsDifferencePi (soleckiStage D ρ).subgroup (soleckiStage D ρ).topology 2
      {x | (x : s.Ambient α G) ∈ (D.subgroup : Set (s.Ambient α G))}
    rw [hStage, hD]
    exact hRelative.1
  · change ¬ @IsPi (soleckiStage D ρ).subgroup (soleckiStage D ρ).topology 2
      {x | (x : s.Ambient α G) ∈ (D.subgroup : Set (s.Ambient α G))}
    rw [hStage, hD]
    exact hRelative.2.2.1
  · change ¬ @IsSigma (soleckiStage D ρ).subgroup (soleckiStage D ρ).topology 2
      {x | (x : s.Ambient α G) ∈ (D.subgroup : Set (s.Ambient α G))}
    rw [hStage, hD]
    exact hRelative.2.1

include hIndex hND in
theorem isSigma_two_summableRoot_in_soleckiStage :
    let S := s.summableRootPolishSubgroup (G := G) hα
    let B := soleckiStage S ρ
    @IsSigma B.subgroup B.topology 2 (soleckiSourceSlice S ρ : Set B.subgroup) := by
  let S := s.summableRootPolishSubgroup (G := G) hα
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex S le_rfl
    (s.summableRoot_subgroup_le_final_before hα)
  change @IsSigma (soleckiStage S ρ).subgroup (soleckiStage S ρ).topology 2
    {x | (x : s.Ambient α G) ∈ (S.subgroup : Set (s.Ambient α G))}
  have hS : (S.subgroup : Set (s.Ambient α G)) =
      s.summableCarrier (extendedLength (normGroupNorm G)) hα :=
    s.summableRootPolishSubgroup_carrier hα
  rw [hStage, hS]
  exact (basic_complexity (G := G) s hND hα).2.1.1

include hIndex hND in
theorem soleckiStage_ne_summableRoot :
    let S := s.summableRootPolishSubgroup (G := G) hα
    soleckiStage S ρ ≠ S := by
  dsimp only
  intro h
  have hLe := soleckiRank_le_of_stage_eq _ _ h
  rw [s.soleckiRank_summableRoot hα ρ hIndex hND] at hLe
  exact (not_le_of_gt (lt_add_one _)) hLe

include hIndex hND in
/-- In the zero or limit predecessor case the literal summable group
realizes the exact ambient additive class. -/
theorem exactSigma_ambient_summableRoot (hρ : ρ.val = 0 ∨ IsSuccLimit ρ.val) :
    let S := s.summableRootPolishSubgroup (G := G) hα
    IsSigma (s.Ambient α G) (1 + ρ.val + 1) (S.subgroup : Set (s.Ambient α G)) ∧
      ¬ IsPi (s.Ambient α G) (1 + ρ.val + 1) (S.subgroup : Set (s.Ambient α G)) :=
  isSigma_and_not_isPi_ambient_of_relative_sigmaTwo _ ρ hρ
    (s.isSigma_two_summableRoot_in_soleckiStage hα ρ hIndex hND)
    (s.soleckiStage_ne_summableRoot hα ρ hIndex hND)

include hND in
/-- At a successor predecessor, the isolated interior row excludes the
additive alternative for the original summable terminal subgroup. -/
theorem exactDifference_ambient_summableRoot_of_succ
    {γ : CountableOrdinal} (d : CountableOrdinal) (hγ : γ.val = 1 + d.val)
    (hTop : γ.succ.val ≠ 0) :
    let A := s.Ambient γ.succ G
    let S := s.summableRootPolishSubgroup (G := G) hTop
    IsDifferencePi A (1 + d.succ.val + 1) (S.subgroup : Set A) ∧
      ¬ IsDifferencePi A (1 + d.succ.val + 1) (S.subgroup : Set A)ᶜ := by
  let A := s.Ambient γ.succ G
  let S := s.summableRootPolishSubgroup (G := G) hTop
  have hαIndex : γ.succ.val = 1 + d.succ.val := by
    change γ.val + 1 = 1 + (d.val + 1)
    rw [hγ, add_assoc]
  have hNe := s.soleckiStage_ne_summableRoot hTop d.succ hαIndex hND
  have hRel := s.isSigma_two_summableRoot_in_soleckiStage hTop d.succ hαIndex hND
  have hD : let B := soleckiStage S d.succ
      @IsDifferencePi B.subgroup B.topology 2 (soleckiSourceSlice S d.succ : Set B.subgroup) := by
    let B := soleckiStage S d.succ
    let _ : TopologicalSpace B.subgroup := B.topology
    exact hRel.toDifferencePi (show (0 : Ordinal.{0}) < 2 by norm_num)
  apply exactDifference_ambient_of_relative_differencePiTwo S d.succ hD
    (not_isPi_ambient_of_stage_ne S d.succ hNe)
  intro hSigma
  let two := CountableOrdinal.succ CountableOrdinal.one
  have hTwo : two.val = 2 := by simp [two, CountableOrdinal.one, one_add_one_eq_two]
  have hOrd : 1 + d.succ.val + 1 = 1 + d.val + two.val := by
    change (1 : Ordinal.{0}) + (d.val + 1) + 1 = 1 + d.val + two.val
    rw [hTwo]
    simp only [add_assoc, one_add_one_eq_two]
  have hStage : soleckiStage S d =
      s.exactBeforePolishSubgroup (G := G) (α := γ.succ) (γ := γ) := by
    have hLe : 1 + d.val ≤ γ.succ.val := hγ.symm.trans_le (lt_add_one _).le
    have h := s.soleckiStage_eq_before_of_summable_sandwich hTop S le_rfl
      (s.summableRoot_subgroup_le_final_before hTop) d hLe
    have hId : (⟨1 + d.val, hLe.trans_lt γ.succ.property⟩ : CountableOrdinal) = γ :=
      Subtype.ext hγ.symm
    rwa [hId] at h
  rw [hOrd] at hSigma
  have h := (corollary_relativize S d two S.subgroup le_rfl S.borel_carrier).1 hSigma
  rw [hStage, hTwo, show (1 : Ordinal.{0}) + 2 = 3 by norm_num] at h
  have hγPos : 0 < γ.val := by
    rw [hγ]
    exact zero_lt_one.trans_le le_self_add
  apply s.not_isSigma_three_successor_summableCarrier_in_before hND hγPos hTop (normGroupNorm G)
  have hCarrier : (S.subgroup : Set A) = s.summableCarrier (extendedLength (normGroupNorm G)) hTop :=
    s.summableRootPolishSubgroup_carrier hTop
  rw [hCarrier] at h
  exact h

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
