module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualAdjointKernel
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The actual domain of the manuscript’s quotient before factoring by the
kernel, for a strong evaluation map supplied by the target. -/
noncomputable def operatorExtensionDomain (r : E →L[ℝ] F) (e : F →L[ℝ] StrongBidual F) :
    Submodule ℝ (StrongBidual E) :=
  e.range.comap (strongBidualAdjoint r).toLinearMap

theorem isClosed_operatorExtensionDomain (r : E →L[ℝ] F) (e : F →L[ℝ] StrongBidual F)
    (he : IsClosed (range e)) :
    IsClosed (operatorExtensionDomain r e : Set (StrongBidual E)) :=
  he.preimage (strongBidualAdjoint r).continuous

theorem strongBidualAdjoint_ker_le_extensionDomain (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) : (strongBidualAdjoint r).ker ≤ operatorExtensionDomain r e := by
  intro z hz
  change strongBidualAdjoint r z ∈ e.range
  rw [show strongBidualAdjoint r z = 0 from hz]
  exact e.range.zero_mem

/-- The literal second adjoint sends an evaluated source vector to the
evaluation of its image in the model. -/
theorem strongBidualAdjoint_inclusion_eq_evaluation (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : ∀ y φ, e y φ = φ y) (x : E) :
    strongBidualAdjoint r (NormedSpace.inclusionInDoubleDual ℝ E x) = e (r x) := by
  ext φ
  rw [strongBidualAdjoint_canonical_apply, he]

/-- The canonical evaluation of the source with codomain restricted to the
literal preimage used in the extension. -/
noncomputable def operatorExtensionDomainInclusion (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : ∀ y φ, e y φ = φ y) :
    E →L[ℝ] operatorExtensionDomain r e :=
  (NormedSpace.inclusionInDoubleDual ℝ E).codRestrict _ fun x ↦
    ⟨r x, (strongBidualAdjoint_inclusion_eq_evaluation r e he x).symm⟩

@[simp] theorem coe_operatorExtensionDomainInclusion (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : ∀ y φ, e y φ = φ y) (x : E) :
    (operatorExtensionDomainInclusion r e he x : StrongBidual E) =
      NormedSpace.inclusionInDoubleDual ℝ E x := rfl

/-- The evaluation embedding is a linear homeomorphism onto its actual range. -/
noncomputable def evaluationRangeEquivOfEmbedding (e : F →L[ℝ] StrongBidual F)
    (he : IsEmbedding e) : F ≃L[ℝ] e.range := by
  let l := LinearEquiv.ofInjective e.toLinearMap he.injective
  refine ⟨l, e.continuous.subtype_mk _, ?_⟩
  apply he.isInducing.continuous_iff.mpr
  have hEq : (fun y : e.range ↦ e (l.symm y)) = Subtype.val := by
    funext y
    exact congrArg Subtype.val (l.apply_symm_apply y)
  change Continuous (fun y : e.range ↦ e (l.symm y))
  rw [hEq]
  exact continuous_subtype_val

/-- The restriction of the second adjoint to the literal preimage of the target
copy, regarded as a map into the original model with its original topology. -/
noncomputable def operatorExtensionRestricted (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : IsEmbedding e) : operatorExtensionDomain r e →L[ℝ] F :=
  (evaluationRangeEquivOfEmbedding e he).symm.toContinuousLinearMap.comp
    (((strongBidualAdjoint r).comp (operatorExtensionDomain r e).subtypeL).codRestrict
      e.range fun z ↦ z.property)

theorem eval_operatorExtensionRestricted (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : IsEmbedding e) (z : operatorExtensionDomain r e) :
    e (operatorExtensionRestricted r e he z) = strongBidualAdjoint r (z : StrongBidual E) := by
  let l := evaluationRangeEquivOfEmbedding e he
  let w : e.range := ⟨strongBidualAdjoint r (z : StrongBidual E), z.property⟩
  change e (l.symm w) = w.val
  exact congrArg Subtype.val (l.apply_symm_apply w)

/-- The kernel in the restricted domain is exactly the ambient second-adjoint kernel
viewed as a submodule of the preimage. -/
theorem operatorExtensionRestricted_ker (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : IsEmbedding e) :
    (operatorExtensionRestricted r e he).ker =
      (strongBidualAdjoint r).ker.comap (operatorExtensionDomain r e).subtype := by
  ext z
  change operatorExtensionRestricted r e he z = 0 ↔ strongBidualAdjoint r (z : StrongBidual E) = 0
  rw [← eval_operatorExtensionRestricted r e he, ← e.map_zero]
  exact he.injective.eq_iff.symm

theorem range_operatorExtensionRestricted (r : E →L[ℝ] F)
    (e : F →L[ℝ] StrongBidual F) (he : IsEmbedding e) :
    range (operatorExtensionRestricted r e he) = e ⁻¹' range (strongBidualAdjoint r) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (eval_operatorExtensionRestricted r e he z).symm⟩
  · rintro ⟨z, hz⟩
    have hzDomain : z ∈ operatorExtensionDomain r e := ⟨y, hz.symm⟩
    refine ⟨⟨z, hzDomain⟩, he.injective ?_⟩
    exact (eval_operatorExtensionRestricted r e he ⟨z, hzDomain⟩).trans hz

end Papers.ComplexityPolishSubgroups20261115.BidualImages
