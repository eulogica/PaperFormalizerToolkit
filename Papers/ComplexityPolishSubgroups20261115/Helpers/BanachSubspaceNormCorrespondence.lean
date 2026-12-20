module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SuccessorBanachRange

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

open TopologicalSpace

universe u

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A separable Banach norm on the given submodule's operations, with continuous inclusion. -/
structure IntrinsicBanachNorm (X : Submodule ℝ F) where
  norm : Norm X
  core : letI : Norm X := norm; NormedSpace.Core ℝ X
  complete :
    letI : Norm X := norm
    @CompleteSpace X (NormedAddCommGroup.ofCore core).toMetricSpace.toUniformSpace
  separable :
    letI : Norm X := norm
    @SeparableSpace X
      (NormedAddCommGroup.ofCore core).toMetricSpace.toUniformSpace.toTopologicalSpace
  continuousInclusion :
    letI : Norm X := norm
    @Continuous X F
      (NormedAddCommGroup.ofCore core).toMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance (fun x : X ↦ (x : F))

/-- An injective Banach range presentation is equivalent to an intrinsic Banach norm. -/
theorem banachRangePresentation_iff_intrinsicBanachNorm (X : Submodule ℝ F) :
    Nonempty (BanachRangePresentation F (X : Set F)) ↔ Nonempty (IntrinsicBanachNorm X) := by
  constructor
  · rintro ⟨P⟩
    let : NormedAddCommGroup P.Carrier := P.instNormedAddCommGroup
    let : NormedSpace ℝ P.Carrier := P.instNormedSpace
    let : CompleteSpace P.Carrier := P.instCompleteSpace
    let : SeparableSpace P.Carrier := P.instSeparableSpace
    let T : P.Carrier →ₗ[ℝ] X := P.embed.toLinearMap.codRestrict X fun z ↦
      (congrArg (fun S : Set F ↦ P.embed z ∈ S) P.range_eq).mp (Set.mem_range_self z)
    have hT : Function.Bijective T := by
      refine ⟨fun _ _ h ↦ P.injective (congrArg Subtype.val h), ?_⟩
      intro x
      obtain ⟨z, hz⟩ := show (x : F) ∈ Set.range P.embed from P.range_eq.symm ▸ x.property
      exact ⟨z, Subtype.ext hz⟩
    let e : P.Carrier ≃ₗ[ℝ] X := LinearEquiv.ofBijective T hT
    let normX : Norm X := ⟨fun x ↦ ‖e.symm x‖⟩
    let : Norm X := normX
    let core : NormedSpace.Core ℝ X :=
      { norm_nonneg := fun x ↦ norm_nonneg (e.symm x)
        norm_smul := fun c x ↦ show ‖e.symm (c • x)‖ = ‖c‖ * ‖e.symm x‖ by
          rw [map_smul, norm_smul]
        norm_triangle := fun x y ↦ show ‖e.symm (x + y)‖ ≤ ‖e.symm x‖ + ‖e.symm y‖ by
          rw [map_add]
          exact norm_add_le _ _
        norm_eq_zero_iff := fun x ↦ show ‖e.symm x‖ = 0 ↔ x = 0 by simp }
    let n := NormedAddCommGroup.ofCore core
    let : NormedAddCommGroup X := n
    let : UniformSpace X := n.toMetricSpace.toUniformSpace
    let : TopologicalSpace X := n.toMetricSpace.toUniformSpace.toTopologicalSpace
    have he : Isometry e.symm := by
      apply isometry_iff_dist_eq.mpr
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      change ‖e.symm x - e.symm y‖ = ‖e.symm (x - y)‖
      rw [map_sub]
    let E : X ≃ᵢ P.Carrier := ⟨e.symm.toEquiv, he⟩
    refine ⟨⟨normX, core,
      (he.isUniformInducing.completeSpace_congr e.symm.surjective).2 inferInstance,
      E.symm.toHomeomorph.isDenseEmbedding.separableSpace, ?_⟩⟩
    exact (P.embed.continuous.comp he.continuous).congr fun x ↦
      congrArg Subtype.val (e.apply_symm_apply x)
  · rintro ⟨B⟩
    let : Norm X := B.norm
    let n := NormedAddCommGroup.ofCore B.core
    let : NormedAddCommGroup X := n
    let : NormedSpace ℝ X := NormedSpace.ofCore B.core
    let : UniformSpace X := n.toMetricSpace.toUniformSpace
    let : TopologicalSpace X := n.toMetricSpace.toUniformSpace.toTopologicalSpace
    let : CompleteSpace X := B.complete
    let : SeparableSpace X := B.separable
    let T : X →L[ℝ] F := ⟨X.subtype, B.continuousInclusion⟩
    refine ⟨⟨X, T, Subtype.val_injective, ?_⟩⟩
    change Set.range (Subtype.val : X → F) = (X : Set F)
    exact Subtype.range_val

#check banachRangePresentation_iff_intrinsicBanachNorm
#print axioms banachRangePresentation_iff_intrinsicBanachNorm

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels
