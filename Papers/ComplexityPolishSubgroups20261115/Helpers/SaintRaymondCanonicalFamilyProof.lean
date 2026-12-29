module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTowerDuals

/-!
# Saint-Raymond's canonical family for a Banach domain

For a continuous linear bijection from a separable Banach space onto a metrizable locally
convex space, the Solecki stages of the image in the completion satisfy Theorem 31, Theorem 36
and the successor clause of Theorem 38 of Saint-Raymond (1976).
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace CanonicalModels
open scoped Uniformity

universe u

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

/-- **Saint-Raymond's canonical family for a Banach domain.** -/
theorem saintRaymondCanonicalFamily_proof (E V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [MetrizableSpace V] [LocallyConvexSpace ℝ V]
    [BanachTree.FrechetSpace E] (f : E →L[ℝ] V) (hf : Function.Bijective f) :
    Nonempty (SaintRaymondSourcePackage f hf) := by
  let : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have : UniformContinuousConstSMul ℝ V := uniformContinuousConstSMul_of_continuousConstSMul ℝ V
  have : (𝓤 V).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : SeparableSpace V := hf.2.denseRange.separableSpace f.continuous
  have : BanachTree.FrechetSpace (UniformSpace.Completion V) := completion_frechetSpace V
  let j : V →L[ℝ] UniformSpace.Completion V :=
    { toFun := (↑)
      map_add' := UniformSpace.Completion.coe_add
      map_smul' := UniformSpace.Completion.coe_smul
      cont := UniformSpace.Completion.continuous_coe V }
  let A : E →L[ℝ] UniformSpace.Completion V := j.comp f
  have hj : Function.Injective j := UniformSpace.Completion.coe_injective V
  have hA : Function.Injective A := hj.comp hf.1
  have hdense : DenseRange A :=
    UniformSpace.Completion.denseRange_coe.comp hf.2.denseRange
      (UniformSpace.Completion.continuous_coe V)
  have hzero : ModelTransposeRange (SoleckiTower.model A hA CountableOrdinal.zero)
      (SoleckiTower.toModel A hA CountableOrdinal.zero) =
        WeakStarDerivative.sourceContinuousDualPullback f := by
    let e := SoleckiTower.zeroEquiv A hA hdense
    ext φ
    constructor
    · rintro ⟨ψ, hψ⟩
      exact ⟨(ψ.comp e.symm.toContinuousLinearMap).comp j, ContinuousLinearMap.ext fun x ↦ hψ x⟩
    · rintro ⟨g, hg⟩
      refine ⟨g.fromCompletion.comp e.toContinuousLinearMap, fun x ↦ ?_⟩
      have h := ContinuousLinearMap.fromCompletion_apply_coe g (f x)
      exact h.trans (DFunLike.congr_fun hg x)
  have hL (a : CountableOrdinal) : saintRaymondL f a =
      WeakStarDerivative.transfinite (WeakStarDerivative.sourceContinuousDualPullback f) a :=
    (WeakStarDerivative.sourceLinearClassHierarchy_pullbackImage_eq f hf.2 a).trans
      (WeakStarDerivative.sourceStyleTransfinite_eq_transfinite _ a)
  exact ⟨{ model31 :=
             { N := SoleckiTower.model A hA
               r := SoleckiTower.toModel A hA
               r_injective := SoleckiTower.toModel_injective A hA
               r_dense := SoleckiTower.toModel_denseRange A hA
               v := SoleckiTower.transition A hA
               v_injective := SoleckiTower.transition_injective A hA
               v_comp := fun _ _ _ _ _ _ _ ↦ rfl
               v_r := fun _ _ _ _ ↦ rfl
               n0_equiv := SoleckiTower.zeroEquiv A hA hdense
               n0_r := fun _ ↦ rfl
               transpose_range := fun a ↦ by
                 rw [SoleckiTower.transposeRange_eq_transfinite, hzero, hL] }
           model36 := SoleckiTower.inverse_baireClass A hA
           model38_successor_banach := SoleckiTower.succ_banach A hA }⟩

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.saintRaymondCanonicalFamily_proof
