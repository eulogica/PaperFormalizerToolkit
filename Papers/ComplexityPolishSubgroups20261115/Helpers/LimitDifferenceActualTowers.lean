module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceTowerInduction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace
open scoped Ordinal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
  [LocallyConvexSpace ℝ X] [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]

/-- The equality of the canonical towers follows from convergence of the
unit directions in the actual earlier stages. -/
theorem soleckiStages_eq_of_hyperplaneSmallDirections
    (R : E →L[ℝ] X) (hR : Function.Injective R) (hDense : DenseRange R)
    (limit : CountableOrdinal) (hLim : Order.IsSuccLimit limit.val)
    (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1)
    (hSmall : ∀ a : CountableOrdinal, a.val < limit.val →
      letI := operatorStageTopology R hR a
      Tendsto (fun n ↦ operatorInStage R hR a (v n)) atTop (𝓝 0))
    (γ : CountableOrdinal) (hγ : γ.val ≤ limit.val) :
    letI : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
    soleckiStage (operatorPolishRange (R.comp f.ker.subtypeL)
      (hR.comp Subtype.val_injective)) γ = operatorStage R hR γ := by
  letI : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
  let T := R.comp f.ker.subtypeL
  have hT : Function.Injective T := fun _ _ h ↦ Subtype.ext (hR h)
  let A := operatorPolishRange R hR
  let N := operatorPolishRange T hT
  change soleckiStage N γ = soleckiStage A γ
  apply soleckiStage_eq_of_intermediate_first_eq N A limit _ _ γ hγ
  · have hAmbient : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0) := by
      have hl : 0 < limit.val :=
        pos_iff_ne_zero.mpr fun he ↦ Ordinal.not_isSuccLimit_zero (he ▸ hLim)
      let zero : CountableOrdinal := ⟨0, hl.trans limit.property⟩
      let B := operatorStage R hR zero
      let : TopologicalSpace B.subgroup := B.topology
      have hInc : Continuous (fun z : B.subgroup ↦ Multiplicative.toAdd z.val) :=
        B.continuous_inclusion
      have h := (hInc.tendsto (1 : B.subgroup)).comp
        (hSmall zero hl)
      exact h
    have hNDense := denseRange_hyperplane_of_small_directions R hDense f hf v hvNorm hvEval hAmbient
    change closure (range T) = closure (range R)
    rw [hNDense.closure_eq, hDense.closure_eq]
  · intro a ha he
    let B := operatorStage R hR a
    let : TopologicalSpace B.subgroup := B.topology
    let : IsTopologicalGroup B.subgroup := B.topologicalGroup
    let : PolishSpace B.subgroup := B.polish
    let stable := operatorStageScalarStable R hR a
    let F := operatorStageSpace R hR a
    let : UniformSpace F := operatorStageUniformity R hR a
    let : TopologicalSpace F := operatorStageTopology R hR a
    let hF := operatorStageFrechet R hR a
    let : IsUniformAddGroup F := hF.toIsUniformAddGroup
    let : ContinuousSMul ℝ F := hF.toContinuousSMul
    let : PolishSpace (Multiplicative F) := operatorStagePolish R hR a
    let : IsTopologicalGroup (Multiplicative F) := B.topologicalGroup
    let hAB : A.subgroup ≤ B.subgroup := soleckiStage_contains A a
    have hNB : N.subgroup ≤ B.subgroup := by
      change N.subgroup ≤ (soleckiStage A a).subgroup
      exact he ▸ soleckiStage_contains N a
    let S := operatorInStage R hR a
    have hS : Function.Injective S := operatorInStage_injective R hR a
    let U := S.comp f.ker.subtypeL
    have hU : Function.Injective U := fun _ _ h ↦ Subtype.ext (hS h)
    have hAS : operatorPolishRange S hS = A.inIntermediate B hAB :=
      operatorInIntermediate_polishRange R hR B stable hAB
    have hNS : operatorPolishRange U hU = N.inIntermediate B hNB := by
      apply PolishSubgroup.eq_of_subgroup_eq
      refine Subgroup.ext fun y ↦ Iff.trans ?_ (N.mem_inIntermediate B hNB y).symm
      change (∃ x : f.ker, U x = y) ↔ ∃ x : f.ker, T x = y.val
      exact ⟨fun ⟨x, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩, fun ⟨x, h⟩ ↦ ⟨x, Subtype.ext h⟩⟩
    have hSucc : a.succ.val < limit.val := hLim.succ_lt ha
    have hGauge := tendsto_operatorIntoGauge_of_stageSucc R hR a v (hSmall a.succ hSucc)
    have hCompare : soleckiFirstPolishSubgroup (operatorPolishRange U hU) =
        soleckiFirstPolishSubgroup (operatorPolishRange S hS) :=
      soleckiFirstPolishSubgroup_eq_hyperplane S hS f hf v hvNorm hvEval hGauge
    let push := fun L : PolishSubgroup (Multiplicative F) ↦
      L.subgroup.map B.subgroup.subtype
    exact (congrArg (fun L ↦ push (soleckiFirstPolishSubgroup L)) hNS.symm).trans
      ((congrArg push hCompare).trans
        (congrArg (fun L ↦ push (soleckiFirstPolishSubgroup L)) hAS))

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
