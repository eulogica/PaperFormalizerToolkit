module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugeStage
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSoleckiFrechet

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace

section Range

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]
  (R : E →L[ℝ] X) (hR : Function.Injective R)

/-- The original range with the topology transported from the Banach domain. -/
noncomputable abbrev operatorPolishRange : PolishSubgroup (Multiplicative X) :=
  PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hR

/-- Each original range vector, viewed in any containing intrinsic real stage. -/
noncomputable def operatorInIntermediate (B : PolishSubgroup (Multiplicative X))
    (stable : RealScalarStable B.subgroup) (hAB : (operatorPolishRange R hR).subgroup ≤ B.subgroup) :
    letI := B.intrinsicRealTopology stable
    E →L[ℝ] realSubmoduleOfStable B.subgroup stable := by
  let A := operatorPolishRange R hR
  let F := realSubmoduleOfStable B.subgroup stable
  let : TopologicalSpace F := B.intrinsicRealTopology stable
  let : TopologicalSpace A.subgroup := A.topology
  let : TopologicalSpace B.subgroup := B.topology
  let : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let fm : Multiplicative E →* Multiplicative X := R.toLinearMap.toAddMonoidHom.toMultiplicative
  let e : Multiplicative E ≃ₜ A.subgroup := PolishSubgroup.rangeHomeomorph fm R.continuous hR
  let L : E →ₗ[ℝ] F := R.toLinearMap.codRestrict F (fun x ↦ hAB ⟨x, rfl⟩)
  refine ⟨L, ?_⟩
  have he (x : E) : PolishSubgroup.inclusion hAB (e (Multiplicative.ofAdd x)) = L x := by
    apply Subtype.ext
    exact PolishSubgroup.coe_rangeHomeomorph_apply fm R.continuous hR (Multiplicative.ofAdd x)
  have h := (PolishSubgroup.continuous_subgroup_inclusion hAB).comp e.continuous
  exact h.congr he

@[simp]
theorem coe_operatorInIntermediate (B : PolishSubgroup (Multiplicative X))
    (stable : RealScalarStable B.subgroup) (hAB : (operatorPolishRange R hR).subgroup ≤ B.subgroup)
    (x : E) :
    ((operatorInIntermediate R hR B stable hAB x : realSubmoduleOfStable B.subgroup stable) : X) =
      R x := rfl

theorem operatorInIntermediate_injective (B : PolishSubgroup (Multiplicative X))
    (stable : RealScalarStable B.subgroup) (hAB : (operatorPolishRange R hR).subgroup ≤ B.subgroup) :
    Function.Injective (operatorInIntermediate R hR B stable hAB) :=
  fun _ _ h ↦ hR (congrArg Subtype.val h)

theorem operatorInIntermediate_polishRange (B : PolishSubgroup (Multiplicative X))
    (stable : RealScalarStable B.subgroup) (hAB : (operatorPolishRange R hR).subgroup ≤ B.subgroup) :
    letI := B.intrinsicRealTopology stable
    letI := B.intrinsicRealTopology_addGroup stable
    letI : PolishSpace (Multiplicative ↥(realSubmoduleOfStable B.subgroup stable)) :=
      B.intrinsicRealTopology_polish stable
    operatorPolishRange (operatorInIntermediate R hR B stable hAB)
        (operatorInIntermediate_injective R hR B stable hAB) =
      (operatorPolishRange R hR).inIntermediate B hAB := by
  let := B.intrinsicRealTopology stable
  let := B.intrinsicRealTopology_addGroup stable
  let : PolishSpace (Multiplicative ↥(realSubmoduleOfStable B.subgroup stable)) :=
    B.intrinsicRealTopology_polish stable
  apply PolishSubgroup.eq_of_subgroup_eq
  ext y
  exact (show (∃ x : E, operatorInIntermediate R hR B stable hAB x = y) ↔
    ∃ x : E, R x = y.val from
      ⟨fun ⟨x, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩, fun ⟨x, h⟩ ↦ ⟨x, Subtype.ext h⟩⟩).trans
    (PolishSubgroup.mem_inIntermediate (operatorPolishRange R hR) B hAB y).symm

theorem operatorInIntermediate_comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] [SeparableSpace D]
    (S : D →L[ℝ] E) (hS : Function.Injective S)
    (B : PolishSubgroup (Multiplicative X)) (stable : RealScalarStable B.subgroup)
    (hAB : (operatorPolishRange R hR).subgroup ≤ B.subgroup)
    (hSB : (operatorPolishRange (R.comp S) (hR.comp hS)).subgroup ≤ B.subgroup) :
    letI := B.intrinsicRealTopology stable
    operatorInIntermediate (R.comp S) (hR.comp hS) B stable hSB =
      (operatorInIntermediate R hR B stable hAB).comp S := by
  let := B.intrinsicRealTopology stable
  exact ContinuousLinearMap.ext fun x ↦ Subtype.ext rfl

end Range

section Stage

noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
  [LocallyConvexSpace ℝ X] [IsTopologicalGroup (Multiplicative X)]
  [PolishSpace (Multiplicative X)] (R : E →L[ℝ] X) (hR : Function.Injective R)

/-- The canonical stage associated to the original Banach range. -/
noncomputable abbrev operatorStage (a : CountableOrdinal) : PolishSubgroup (Multiplicative X) :=
  soleckiStage (operatorPolishRange R hR) a

theorem operatorStage_isIntrinsicFrechet (a : CountableOrdinal) :
    (operatorStage R hR a).IsIntrinsicFrechet :=
  isIntrinsicFrechet_soleckiStage (operatorPolishRange R hR)
    (PolishSubgroup.ofContinuousInjectiveLinearMap_isIntrinsicFrechet R.toLinearMap R.continuous hR) a

theorem operatorStageScalarStable (a : CountableOrdinal) :
    RealScalarStable (operatorStage R hR a).subgroup :=
  (operatorStage_isIntrinsicFrechet R hR a).choose

/-- The actual real submodule making up the canonical stage's carrier. -/
noncomputable abbrev operatorStageSpace (a : CountableOrdinal) : Type _ :=
  ↥(realSubmoduleOfStable (operatorStage R hR a).subgroup (operatorStageScalarStable R hR a))

noncomputable abbrev operatorStageTopology (a : CountableOrdinal) :
    TopologicalSpace (operatorStageSpace R hR a) :=
  (operatorStage R hR a).intrinsicRealTopology (operatorStageScalarStable R hR a)

noncomputable abbrev operatorStageUniformity (a : CountableOrdinal) :
    UniformSpace (operatorStageSpace R hR a) :=
  (operatorStage R hR a).intrinsicRealUniformity (operatorStageScalarStable R hR a)

theorem operatorStageFrechet (a : CountableOrdinal) :
    letI := operatorStageUniformity R hR a
    BanachTree.FrechetSpace (operatorStageSpace R hR a) :=
  (operatorStage_isIntrinsicFrechet R hR a).choose_spec

theorem operatorStagePolish (a : CountableOrdinal) :
    letI := operatorStageTopology R hR a
    PolishSpace (operatorStageSpace R hR a) :=
  (operatorStage R hR a).intrinsicRealTopology_polish (operatorStageScalarStable R hR a)

/-- The original injection into the exact topology of an arbitrary stage. -/
noncomputable abbrev operatorInStage (a : CountableOrdinal) :
    letI := operatorStageTopology R hR a
    E →L[ℝ] operatorStageSpace R hR a :=
  operatorInIntermediate R hR (operatorStage R hR a) (operatorStageScalarStable R hR a)
    (soleckiStage_contains (operatorPolishRange R hR) a)

@[simp]
theorem coe_operatorInStage (a : CountableOrdinal) (x : E) :
    (operatorInStage R hR a x : X) = R x := rfl

theorem operatorInStage_injective (a : CountableOrdinal) :
    Function.Injective (operatorInStage R hR a) :=
  fun _ _ h ↦ hR (congrArg Subtype.val h)

noncomputable def operatorStageInclusion (a : CountableOrdinal) :
    letI := operatorStageTopology R hR a
    operatorStageSpace R hR a →L[ℝ] X := by
  let := operatorStageTopology R hR a
  exact ⟨(realSubmoduleOfStable (operatorStage R hR a).subgroup
    (operatorStageScalarStable R hR a)).subtype, (operatorStage R hR a).continuous_inclusion⟩

variable (a : CountableOrdinal)

local instance : UniformSpace (operatorStageSpace R hR a) :=
  operatorStageUniformity R hR a

local instance : TopologicalSpace (operatorStageSpace R hR a) :=
  operatorStageTopology R hR a

local instance : BanachTree.FrechetSpace (operatorStageSpace R hR a) :=
  operatorStageFrechet R hR a

local instance : PolishSpace (operatorStageSpace R hR a) :=
  operatorStagePolish R hR a

local instance : PolishSpace (Multiplicative (operatorStageSpace R hR a)) :=
  operatorStagePolish R hR a

/-- The Banach model of a successor stage is the closure in the actual
finite gauge of the original range in its preceding stage. -/
noncomputable def operatorSuccessorModel : Type _ :=
  ↥(operatorGaugeClosure (operatorInStage R hR a))

noncomputable abbrev operatorSuccessorModelNormedGroup :
    NormedAddCommGroup (operatorSuccessorModel R hR a) :=
  letI := operatorGaugeNormedAddCommGroup (operatorInStage R hR a)
  inferInstanceAs (NormedAddCommGroup ↥(operatorGaugeClosure (operatorInStage R hR a)))

noncomputable abbrev operatorSuccessorModelNormedSpace :
    letI := operatorSuccessorModelNormedGroup R hR a
    NormedSpace ℝ (operatorSuccessorModel R hR a) :=
  letI := operatorGaugeNormedAddCommGroup (operatorInStage R hR a)
  letI := operatorGaugeNormedSpace (operatorInStage R hR a)
  inferInstanceAs (NormedSpace ℝ ↥(operatorGaugeClosure (operatorInStage R hR a)))

theorem operatorSuccessorModel_complete :
    letI := operatorSuccessorModelNormedGroup R hR a
    CompleteSpace (operatorSuccessorModel R hR a) :=
  operatorGaugeClosure_completeSpace (operatorInStage R hR a)

theorem operatorSuccessorModel_separable :
    letI := operatorSuccessorModelNormedGroup R hR a
    SeparableSpace (operatorSuccessorModel R hR a) :=
  operatorGaugeClosure_separableSpace (operatorInStage R hR a)

/-- The canonical model's literal evaluation in the original ambient space. -/
noncomputable def operatorSuccessorModelInclusion :
    letI := operatorSuccessorModelNormedGroup R hR a
    letI := operatorSuccessorModelNormedSpace R hR a
    operatorSuccessorModel R hR a →L[ℝ] X := by
  let := operatorSuccessorModelNormedGroup R hR a
  let := operatorSuccessorModelNormedSpace R hR a
  let S := operatorInStage R hR a
  let := operatorGaugeTopology S
  let _ : TopologicalSpace ↥(operatorGaugeClosure S) :=
    (operatorSuccessorModelNormedGroup R hR a).toMetricSpace.toUniformSpace.toTopologicalSpace
  exact (operatorStageInclusion R hR a).comp (operatorGaugeClosureInclusion S)

theorem operatorSuccessorModelInclusion_injective :
    Function.Injective (operatorSuccessorModelInclusion R hR a) := by
  intro x y h
  unfold operatorSuccessorModel at x y
  exact Subtype.ext (Subtype.ext (Subtype.ext h))

theorem operatorSuccessorModel_range :
    letI := operatorSuccessorModelNormedGroup R hR a
    letI := operatorSuccessorModelNormedSpace R hR a
    letI := operatorSuccessorModel_complete R hR a
    letI := operatorSuccessorModel_separable R hR a
    operatorPolishRange (operatorSuccessorModelInclusion R hR a)
      (operatorSuccessorModelInclusion_injective R hR a) = operatorStage R hR a.succ := by
  let := operatorSuccessorModelNormedGroup R hR a
  let := operatorSuccessorModelNormedSpace R hR a
  let := operatorSuccessorModel_complete R hR a
  let := operatorSuccessorModel_separable R hR a
  let A := operatorPolishRange R hR
  let B := operatorStage R hR a
  let : TopologicalSpace B.subgroup := B.topology
  let : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let : PolishSpace B.subgroup := B.polish
  let hAB : A.subgroup ≤ B.subgroup := soleckiStage_contains A a
  let S := operatorInStage R hR a
  have hFirst :
      soleckiFirstPolishSubgroup (A.inIntermediate B hAB) =
        operatorGaugeClosurePolishSubgroup S := by
    rw [← operatorInIntermediate_polishRange R hR B (operatorStageScalarStable R hR a) hAB]
    exact (lim_lem_gauge S (operatorInStage_injective R hR a)).2.2.1
  apply PolishSubgroup.eq_of_subgroup_eq
  rw [soleckiStage_succ_subgroup_eq_firstInIntermediate A a hAB]
  change _ = (soleckiFirstPolishSubgroup (A.inIntermediate B hAB)).subgroup.map B.subgroup.subtype
  rw [hFirst]
  ext z
  change (∃ x : operatorSuccessorModel R hR a, operatorSuccessorModelInclusion R hR a x = z) ↔
    ∃ y : B.subgroup, (∃ x : operatorSuccessorModel R hR a, operatorGaugeClosureInclusion S x = y)
      ∧ y.val = z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨operatorGaugeClosureInclusion S x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

theorem exists_operatorSuccessorModelHomeomorph :
    letI := operatorSuccessorModelNormedGroup R hR a
    letI : TopologicalSpace (operatorStage R hR a.succ).subgroup :=
      (operatorStage R hR a.succ).topology
    ∃ e : operatorSuccessorModel R hR a ≃ₜ (operatorStage R hR a.succ).subgroup,
      ∀ z, (e z).val = Multiplicative.ofAdd (operatorSuccessorModelInclusion R hR a z) := by
  let := operatorSuccessorModelNormedGroup R hR a
  let := operatorSuccessorModelNormedSpace R hR a
  let := operatorSuccessorModel_complete R hR a
  let := operatorSuccessorModel_separable R hR a
  let S := operatorSuccessorModelInclusion R hR a
  let hS := operatorSuccessorModelInclusion_injective R hR a
  let : PolishSpace (Multiplicative (operatorSuccessorModel R hR a)) :=
    inferInstanceAs (PolishSpace (operatorSuccessorModel R hR a))
  rw [← operatorSuccessorModel_range R hR a]
  let f := S.toLinearMap.toAddMonoidHom.toMultiplicative
  exact ⟨PolishSubgroup.rangeHomeomorph f S.continuous hS,
    PolishSubgroup.coe_rangeHomeomorph_apply f S.continuous hS⟩

/-- The actual successor subgroup has the complete norm topology of its gauge closure. -/
noncomputable def operatorSuccessorModelHomeomorph :
    letI := operatorSuccessorModelNormedGroup R hR a
    letI : TopologicalSpace (operatorStage R hR a.succ).subgroup :=
      (operatorStage R hR a.succ).topology
    operatorSuccessorModel R hR a ≃ₜ (operatorStage R hR a.succ).subgroup :=
  (exists_operatorSuccessorModelHomeomorph R hR a).choose

@[simp]
theorem coe_operatorSuccessorModelHomeomorph (z : operatorSuccessorModel R hR a) :
    (operatorSuccessorModelHomeomorph R hR a z).val =
      Multiplicative.ofAdd (operatorSuccessorModelInclusion R hR a z) :=
  (exists_operatorSuccessorModelHomeomorph R hR a).choose_spec z

/-- Each original vector belongs to the closure of its lifted range in the gauge. -/
noncomputable def operatorIntoSuccessorModel (x : E) : operatorSuccessorModel R hR a := by
  let S := operatorInStage R hR a
  let := operatorGaugeNormedAddCommGroup S
  let := operatorGaugeNormedSpace S
  let := operatorGaugeTopology S
  exact ⟨operatorIntoGauge S x,
    (operatorIntoGauge S).toLinearMap.range.le_topologicalClosure ⟨x, rfl⟩⟩

@[simp]
theorem operatorSuccessorModelHomeomorph_operatorInto (x : E) :
    operatorSuccessorModelHomeomorph R hR a (operatorIntoSuccessorModel R hR a x) =
      operatorInStage R hR a.succ x := by
  apply Subtype.ext
  rw [coe_operatorSuccessorModelHomeomorph]
  rfl

/-- Convergence in an actual successor stage implies convergence of the same
original directions in the finite gauge on its predecessor. -/
theorem tendsto_operatorIntoGauge_of_stageSucc (v : ℕ → E)
    (hv : letI := operatorStageTopology R hR a.succ
      Tendsto (fun n ↦ operatorInStage R hR a.succ (v n)) atTop (𝓝 0)) :
    letI := operatorGaugeTopology (operatorInStage R hR a)
    Tendsto (fun n ↦ operatorIntoGauge (operatorInStage R hR a) (v n)) atTop (𝓝 0) := by
  let S := operatorInStage R hR a
  let := operatorGaugeTopology S
  let := operatorSuccessorModelNormedGroup R hR a
  let := operatorStageTopology R hR a.succ
  let : TopologicalSpace (operatorStage R hR a.succ).subgroup :=
    (operatorStage R hR a.succ).topology
  let e := operatorSuccessorModelHomeomorph R hR a
  have h0 : e 0 = (0 : operatorStageSpace R hR a.succ) := by
    apply Subtype.ext
    rw [coe_operatorSuccessorModelHomeomorph, map_zero]
    rfl
  have h : Tendsto (fun n ↦ e.symm (operatorInStage R hR a.succ (v n))) atTop (𝓝 0) := by
    rw [← e.symm_apply_apply 0, h0]
    exact (e.symm.continuous.tendsto _).comp hv
  have hVal : Continuous (fun x : operatorSuccessorModel R hR a ↦
      (show operatorGaugeSubmodule S from (show ↥(operatorGaugeClosure S) from x).val)) :=
    continuous_subtype_val
  have hT := (hVal.tendsto 0).comp h
  apply hT.congr
  intro n
  change (e.symm (operatorInStage R hR a.succ (v n)) : ↥(operatorGaugeClosure S)).val =
      operatorIntoGauge S (v n)
  rw [← operatorSuccessorModelHomeomorph_operatorInto R hR a (v n), e.symm_apply_apply]
  rfl

end

end Stage

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
