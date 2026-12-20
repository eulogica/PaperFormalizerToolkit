module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiRankAtRoot
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology BorelHierarchy Order
open scoped Ordinal

variable {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  (s : CofinalSystem) {α : CountableOrdinal}

/-- For the product base, the convergent-row stage is in the exact ambient
multiplicative class at the indicated rank. -/
theorem exactPi_ambient_exactStage_on_nonarch_product [Nontrivial G]
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    IsPi (s.Ambient α H) (1 + ρ.val + 2) (s.stageCarrier α.val) ∧
      ¬ IsSigma (s.Ambient α H) (1 + ρ.val + 2) (s.stageCarrier α.val) := by
  let F := s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)
  let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
  let _ : TopologicalSpace B.subgroup := B.topology
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex F
    (s.summableRoot_subgroup_le_final_stage hα) s.stage_subgroup_le_before
  have hCarrier : (F.subgroup : Set (s.Ambient α H)) = s.stageCarrier α.val := by
    ext x
    exact s.mem_stageSubgroup x α.val
  rw [← hCarrier]
  apply isPi_and_not_isSigma_ambient_of_relative_exactPiThree F ρ
  · change @IsPi (soleckiStage F ρ).subgroup (soleckiStage F ρ).topology 3
      {x | (x : s.Ambient α H) ∈ F.subgroup}
    rw [hStage]
    exact s.isPi_three_stage_in_exactBefore
  · change ¬ @IsSigma (soleckiStage F ρ).subgroup (soleckiStage F ρ).topology 3
      {x | (x : s.Ambient α H) ∈ F.subgroup}
    rw [hStage]
    intro h
    apply s.not_isSigma_three_nonarchRelativeConvergentStage hα eH he heInv
    let e : B.subgroup ≃ₜ s.NonarchBefore H α := s.beforeProjectiveHomeomorph
    have hr := h.preimage e.symm.continuous
    have heq : e.symm ⁻¹' {x : B.subgroup | (x : s.Ambient α H) ∈ F.subgroup} =
        {x : s.NonarchBefore H α | s.beforeProjection x ∈ s.stageCarrier α.val} := by
      ext x
      exact s.mem_stageSubgroup (s.beforeProjection x) α.val
    rwa [heq] at hr

section FirstColumn

variable [Countable G]

/-- The preceding intrinsic stage sees the first-column subgroup as
second additive. -/
theorem isSigma_two_nonarchStage_in_soleckiStage
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    let N := s.nonarchStage hα eH heInv
    let B := soleckiStage N ρ
    @IsSigma B.subgroup B.topology 2 (soleckiSourceSlice N ρ : Set B.subgroup) := by
  let N := s.nonarchStage hα eH heInv
  let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
  let _ : TopologicalSpace B.subgroup := B.topology
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex N
    (s.summableRoot_subgroup_le_nonarchStage hα eH heInv he)
    (s.nonarchStage_subgroup_le_final_before hα eH heInv)
  change @IsSigma (soleckiStage N ρ).subgroup (soleckiStage N ρ).topology 2
    {x | (x : s.Ambient α H) ∈ N.subgroup}
  rw [hStage]
  let e : B.subgroup ≃ₜ s.NonarchBefore H α := s.beforeProjectiveHomeomorph
  have hs := (s.isSigma_two_nonarchRelativeStage hα eH heInv he).preimage e.continuous
  exact hs

/-- The exact Solecki rank puts the first-column subgroup strictly below
the intrinsic stage at the predecessor. -/
theorem soleckiStage_ne_nonarchStage [Nontrivial G]
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    soleckiStage (s.nonarchStage hα eH heInv) ρ ≠ s.nonarchStage hα eH heInv := by
  intro h
  have hLe := soleckiRank_le_of_stage_eq _ _ h
  rw [s.soleckiRank_nonarchStage hα ρ hIndex eH he heInv] at hLe
  exact (not_le_of_gt (lt_add_one _)) hLe

/-- At a zero or limit predecessor, the first-column example has exact
ambient additive complexity. -/
theorem exactSigma_ambient_nonarchStage [Nontrivial G]
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (hρ : ρ.val = 0 ∨ IsSuccLimit ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    let N := s.nonarchStage hα eH heInv
    IsSigma (s.Ambient α H) (1 + ρ.val + 1) (N.subgroup : Set (s.Ambient α H)) ∧
      ¬ IsPi (s.Ambient α H) (1 + ρ.val + 1) (N.subgroup : Set (s.Ambient α H)) :=
  isSigma_and_not_isPi_ambient_of_relative_sigmaTwo _ ρ hρ
    (s.isSigma_two_nonarchStage_in_soleckiStage hα ρ hIndex eH he heInv)
    (s.soleckiStage_ne_nonarchStage hα ρ hIndex eH he heInv)

end FirstColumn

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
