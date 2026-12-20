module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.TPropositionSoleckiSubgroupsP0
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceNonarchSummableSandwich
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationRootExact
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergentRowsBinaryReduction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology BorelHierarchy
open scoped Ordinal

variable {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  (s : CofinalSystem) {α : CountableOrdinal}

/-- At the root index, the actual stage is the literal strict-before group. -/
theorem soleckiStage_eq_exactBefore_of_root_sandwich
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (N : PolishSubgroup (s.Ambient α H))
    (hSN : (s.summableRootPolishSubgroup (G := H) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup α.val) :
    soleckiStage N ρ = s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α) := by
  have hLe : 1 + ρ.val ≤ α.val := hIndex.ge
  have hStage := s.soleckiStage_eq_before_of_summable_sandwich hα N hSN hNb ρ hLe
  have hOrd : (⟨1 + ρ.val, hLe.trans_lt α.property⟩ : CountableOrdinal) = α :=
    Subtype.ext hIndex.symm
  rwa [hOrd] at hStage

/-- The top inclusive stage contains the actual summable subgroup. -/
theorem summableRoot_subgroup_le_final_stage (hα : α.val ≠ 0) :
    (s.summableRootPolishSubgroup (G := H) hα).subgroup ≤ s.stageSubgroup α.val := by
  intro x hx
  change x ∈ ((s.summableRootPolishSubgroup (G := H) hα).subgroup : Set (s.Ambient α H)) at hx
  rw [s.summableRootPolishSubgroup_carrier] at hx
  exact (s.mem_stageSubgroup _ _).2 hx.1

/-- The last root comparison gives an exact successor rank when the
relative subgroup is Pi₃ and is proper in the intrinsic before group. -/
theorem soleckiRank_eq_succ_of_root_sandwich
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (N : PolishSubgroup (s.Ambient α H))
    (hSN : (s.summableRootPolishSubgroup (G := H) hα).subgroup ≤ N.subgroup)
    (hNb : N.subgroup ≤ s.beforeSubgroup α.val)
    (hPi : let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
      @IsPi B.subgroup B.topology 3 {x : B.subgroup | (x : s.Ambient α H) ∈ N.subgroup})
    (hProper : N.subgroup ≠ s.beforeSubgroup α.val) :
    soleckiRank N = ρ.val + 1 := by
  have hStage := s.soleckiStage_eq_exactBefore_of_root_sandwich hα ρ hIndex N hSN hNb
  apply soleckiRank_eq_succ_of_stage_eq_of_stage_ne N ρ
  · apply soleckiStage_succ_eq_of_relative_isPi_three
    rw [hStage]
    exact hPi
  · intro he
    exact hProper (congrArg PolishSubgroup.subgroup (he.symm.trans hStage))

section Nonarch

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  [Nontrivial G]

/-- The actual first-column subgroup has exact rank one above the
last strict-before stage. -/
theorem soleckiRank_nonarchStage
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    soleckiRank (s.nonarchStage hα eH heInv) = ρ.val + 1 := by
  let N := s.nonarchStage hα eH heInv
  let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
  let _ : TopologicalSpace B.subgroup := B.topology
  let e : B.subgroup ≃ₜ s.NonarchBefore H α := s.beforeProjectiveHomeomorph
  have hSigma := (s.isSigma_two_nonarchRelativeStage hα eH heInv he).preimage e.continuous
  have heq : e ⁻¹' (s.nonarchRelativeStage hα eH heInv : Set (s.NonarchBefore H α)) =
      {x : B.subgroup | (x : s.Ambient α H) ∈ N.subgroup} := rfl
  rw [heq] at hSigma
  have hPi : IsPi B.subgroup 3 {x : B.subgroup | (x : s.Ambient α H) ∈ N.subgroup} := by
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
      IsSigma.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num) hSigma
  apply s.soleckiRank_eq_succ_of_root_sandwich hα ρ hIndex N
    (s.summableRoot_subgroup_le_nonarchStage hα eH heInv he)
    (s.nonarchStage_subgroup_le_final_before hα eH heInv) hPi
  intro hEq
  apply s.nonarchRelativeStage_ne_top hα eH heInv
  apply top_unique
  intro x _
  change s.beforeProjection x ∈ N.subgroup
  rw [hEq]
  apply (s.mem_beforeSubgroup _ α.val).2
  rw [← s.range_beforeProjection (G := H) (α := α) (γ := α)]
  exact ⟨x, rfl⟩

omit [Countable G] in
/-- The full convergent-row subgroup has the same exact successor rank.
Its strictness uses the non-Sigma₃ root obstruction checked for this base. -/
theorem soleckiRank_exactStage_on_nonarch_product
    (hα : α.val ≠ 0) (ρ : CountableOrdinal) (hIndex : α.val = 1 + ρ.val)
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm) :
    soleckiRank (s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)) =
      ρ.val + 1 := by
  let F := s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)
  apply s.soleckiRank_eq_succ_of_root_sandwich hα ρ hIndex F
    (s.summableRoot_subgroup_le_final_stage hα)
    s.stage_subgroup_le_before s.isPi_three_stage_in_exactBefore
  intro hEq
  apply s.not_isSigma_three_nonarchRelativeConvergentStage hα eH he heInv
  have hAll : {x : s.NonarchBefore H α | s.beforeProjection x ∈ s.stageCarrier α.val} = univ := by
    apply eq_univ_of_forall
    intro x
    apply (s.mem_stageSubgroup _ _).1
    change s.beforeProjection x ∈ F.subgroup
    rw [hEq]
    apply (s.mem_beforeSubgroup _ α.val).2
    rw [← s.range_beforeProjection (G := H) (α := α) (γ := α)]
    exact ⟨x, rfl⟩
  rw [hAll]
  exact IsSigma.univ_of_pos (by norm_num)

end Nonarch

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
