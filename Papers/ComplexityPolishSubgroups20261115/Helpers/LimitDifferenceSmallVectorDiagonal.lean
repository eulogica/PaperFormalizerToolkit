module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitSmallVectorLifting

/-! # The diagonal choice and limit convergence in the small-vector argument -/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Set TopologicalSpace Topology
open scoped ENNReal Ordinal

noncomputable section

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance smallVectorDiagonalAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance smallVectorDiagonalStageTopology (γ : CountableOrdinal) :
    TopologicalSpace (A.stage γ).subgroup := (A.stage γ).topology

/-- The actual image of a supported domain vector in a stage of the weighted assembly. -/
noncomputable def smallVectorStagePoint (γ : CountableOrdinal) (n : ℕ) (x : A.sourceBlock n) :
    (A.stage γ).subgroup :=
  ⟨Multiplicative.ofAdd (A.operator (lp.single 1 n x)),
    soleckiStage_contains A.polishRange γ (by
      change Multiplicative.ofAdd (A.operator (lp.single 1 n x)) ∈
        (A.polishRange.subgroup : Set (Multiplicative A.Ambient))
      rw [A.polishRange_carrier]
      exact mem_range_self (lp.single 1 n x))⟩

@[simp] theorem coe_smallVectorStagePoint (γ : CountableOrdinal) (n : ℕ) (x : A.sourceBlock n) :
    (A.smallVectorStagePoint γ n x).val =
      Multiplicative.ofAdd (A.operator (lp.single 1 n x)) := rfl

@[simp] theorem smallVectorStagePoint_zero (γ : CountableOrdinal) (n : ℕ) :
    A.smallVectorStagePoint γ n 0 = 1 := by
  apply Subtype.ext
  change Multiplicative.ofAdd (A.operator (lp.single 1 n 0)) = Multiplicative.ofAdd 0
  rw [← lp.singleContinuousLinearMap_apply (𝕜 := ℝ), map_zero, map_zero]

private theorem tendsto_soleckiStage_limit_of_predecessors
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (H : PolishSubgroup G) (a : CountableOrdinal) (ha : Order.IsSuccLimit a.val)
    (v : ℕ → (soleckiStage H a).subgroup)
    (hv : ∀ b : {β : CountableOrdinal // β.val < a.val},
      Tendsto (fun n ↦ PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
        (v n)) atTop (@nhds _ (soleckiStage H b.val).topology 1)) :
    Tendsto v atTop (@nhds _ (soleckiStage H a).topology 1) := by
  rw [soleckiStage_limit_topology H a ha]
  change Tendsto v atTop (@nhds _
    (⨅ b : {β : CountableOrdinal // β.val < a.val},
      induced (PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le))
        (soleckiStage H b.val).topology) 1)
  rw [nhds_iInf, tendsto_iInf]
  intro b
  let : TopologicalSpace (soleckiStage H b.val).subgroup := (soleckiStage H b.val).topology
  rw [nhds_induced, tendsto_comap_iff]
  let i := PolishSubgroup.inclusion (soleckiStage_antitone H b.val a b.property.le)
  change Tendsto (fun n ↦ i (v n)) atTop (𝓝 (i 1))
  rw [i.map_one]
  exact hv b

/-- Convergence in the chosen cofinal stages implies convergence in each earlier
stage and, for a limit ordinal, in the actual projective limit stage. -/
theorem tendsto_smallVectorStagePoint_of_cofinal (hLim : Order.IsSuccLimit limit.val)
    (u : ∀ n, A.sourceBlock n)
    (hu : ∀ j, Tendsto (fun n ↦ A.smallVectorStagePoint (A.predecessor j).succ n (u n))
      atTop (@nhds _ (A.stage (A.predecessor j).succ).topology 1)) :
    (∀ γ : CountableOrdinal, γ.val < limit.val →
      Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
        (@nhds _ (A.stage γ).topology 1)) ∧
    Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
      (@nhds _ (A.stage limit).topology 1) := by
  have hEarlier (γ : CountableOrdinal) (hγ : γ.val < limit.val) :
      Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
        (@nhds _ (A.stage γ).topology 1) := by
    obtain ⟨j, hj⟩ := A.cofinal γ hγ
    let hIncl := soleckiStage_antitone A.polishRange γ (A.predecessor j).succ hj
    let i := PolishSubgroup.inclusion hIncl
    have hi : @Continuous _ _ (A.stage (A.predecessor j).succ).topology
        (A.stage γ).topology i := PolishSubgroup.continuous_subgroup_inclusion hIncl
    have hComm (n : ℕ) : i (A.smallVectorStagePoint (A.predecessor j).succ n (u n)) =
        A.smallVectorStagePoint γ n (u n) := rfl
    have hLimit : Tendsto (fun n ↦ i (A.smallVectorStagePoint (A.predecessor j).succ n (u n)))
        atTop (@nhds _ (A.stage γ).topology (i 1)) :=
      (hi.continuousAt (x := 1)).tendsto.comp (hu j)
    rw [i.map_one] at hLimit
    exact hLimit.congr hComm
  refine ⟨hEarlier, ?_⟩
  apply tendsto_soleckiStage_limit_of_predecessors A.polishRange limit hLim
  intro γ
  exact hEarlier γ.val γ.property

private theorem tendsto_weight : Tendsto weight atTop (𝓝 0) := by
  unfold weight
  simpa only [pow_succ, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (1 / 2)

/-- Choose unit block vectors by pulling the finitely many cofinal-stage norms
back along the supplied linear lifts. Convergence uses the actual stages of
the weighted operator, including the limit stage. -/
theorem exists_smallVectorDiagonal (hLim : Order.IsSuccLimit limit.val)
    {S V : ℕ → Type*}
    [∀ n, AddCommGroup (S n)] [∀ n, Module ℝ (S n)] [∀ n, TopologicalSpace (S n)]
    [∀ n, IsTopologicalAddGroup (S n)] [∀ n, FirstCountableTopology (S n)]
    [∀ n, T2Space (S n)] [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (T : ∀ n, A.sourceBlock n →L[ℝ] S n)
    (hDense : ∀ n, DenseRange (T n)) (hProper : ∀ n, ¬ Function.Surjective (T n))
    (e : ∀ j, @Homeomorph (V j) (A.stage (A.predecessor j).succ).subgroup
      inferInstance (A.stage (A.predecessor j).succ).topology)
    (P : ∀ n (j : Fin (n + 1)), S n →L[ℝ] V j)
    (hComm : ∀ n (j : Fin (n + 1)) (x : A.sourceBlock n),
      e j (P n j (T n x)) = A.smallVectorStagePoint (A.predecessor j).succ n x) :
    ∃ u : ∀ n, A.sourceBlock n,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖lp.single 1 n (u n)‖ = 1) ∧
      (∀ n (j : Fin (n + 1)),
        ‖(e j).symm (A.smallVectorStagePoint (A.predecessor j).succ n (u n))‖ < weight n) ∧
      (∀ γ : CountableOrdinal, γ.val < limit.val →
        Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
          (@nhds _ (A.stage γ).topology 1)) ∧
      Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
        (@nhds _ (A.stage limit).topology 1) := by
  have hExists (n : ℕ) : ∃ x : A.sourceBlock n, ‖x‖ = 1 ∧
      ∀ j : Fin (n + 1), ‖(e j).symm (A.smallVectorStagePoint (A.predecessor j).succ n x)‖ <
        weight n := by
    let p (j : Fin (n + 1)) : Seminorm ℝ (S n) :=
      (normSeminorm ℝ (V j)).comp (P n j).toLinearMap
    have hp (j : Fin (n + 1)) : Continuous (p j) := continuous_norm.comp (P n j).continuous
    obtain ⟨x, hx, hSmall⟩ := LimSmallVectorLifting.exists_unit_small_for_finite_seminorms
      (T n) (hDense n) (hProper n) p hp (weight_pos n)
    refine ⟨x, hx, fun j ↦ ?_⟩
    rw [← hComm n j x, Homeomorph.symm_apply_apply]
    exact hSmall j
  choose u hu hSmall using hExists
  refine ⟨u, hu, fun n ↦ (lp.norm_single (by norm_num) n (u n)).trans (hu n), hSmall, ?_⟩
  apply A.tendsto_smallVectorStagePoint_of_cofinal hLim u
  intro j
  let h (n : ℕ) := (e j).symm (A.smallVectorStagePoint (A.predecessor j).succ n (u n))
  have hBound : ∀ᶠ n in atTop, ‖h n‖ ≤ weight n := by
    filter_upwards [eventually_ge_atTop j] with n hn
    simpa only [h, Fin.val_mk] using (hSmall n ⟨j, Nat.lt_succ_of_le hn⟩).le
  have hTendsto : Tendsto h atTop (𝓝 0) :=
    squeeze_zero_norm' hBound tendsto_weight
  have heZero : e j 0 = 1 := by
    have he := hComm j ⟨j, Nat.lt_succ_self j⟩ 0
    simpa only [map_zero, smallVectorStagePoint_zero] using he
  simpa only [Function.comp_def, h, Homeomorph.apply_symm_apply, heZero] using
    ((e j).continuous.continuousAt (x := 0)).tendsto.comp hTendsto

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
