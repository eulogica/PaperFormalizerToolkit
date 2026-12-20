module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

/-! # Completion of a subspace inside a complete real locally convex space -/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.CanonicalModels

noncomputable section

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [IsUniformAddGroup F] [ContinuousSMul ℝ F] [CompleteSpace F] [T2Space F]

local instance (S : Submodule ℝ F) : IsUniformAddGroup S :=
  IsUniformAddGroup.comap S.toAddSubgroup.subtype

local instance (S : Submodule ℝ F) : UniformContinuousConstSMul ℝ S :=
  uniformContinuousConstSMul_of_continuousConstSMul ℝ S

/-- The inherited uniform structure on the closed subspace gives a completion of the original
subspace. The inclusion is the unit map of this completion. -/
def subspaceClosureCompletion (S : Submodule ℝ F) : AbstractCompletion S where
  space := S.topologicalClosure
  coe := rangeIntoClosure S
  uniformStruct := inferInstance
  complete := S.isClosed_topologicalClosure.completeSpace_coe
  separation := inferInstance
  isUniformInducing := by
    change IsUniformInducing (Set.inclusion (Submodule.le_topologicalClosure S))
    exact (isUniformEmbedding_set_inclusion (Submodule.le_topologicalClosure S)).isUniformInducing
  dense := rangeIntoClosure_denseRange S

/-- The completion of the inherited subspace uniformity is linearly homeomorphic to the closed
subspace. The same equivalence restricts to the actual inclusion on the original subspace. -/
theorem subspace_completion_equiv (S : Submodule ℝ F) :
    ∃ e : UniformSpace.Completion S ≃L[ℝ] S.topologicalClosure,
      ∀ x : S, e (x : UniformSpace.Completion S) = rangeIntoClosure S x := by
  let : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  let pkg := subspaceClosureCompletion S
  let cPkg := UniformSpace.Completion.cPkg (α := S)
  let ce : UniformSpace.Completion S ≃ᵤ S.topologicalClosure := cPkg.compareEquiv pkg
  let f : UniformSpace.Completion S →L[ℝ] S.topologicalClosure :=
    (rangeIntoClosure S).fromCompletion
  have hf (x : S) : f (x : UniformSpace.Completion S) = rangeIntoClosure S x :=
    ContinuousLinearMap.fromCompletion_apply_coe _ _
  have hfun : (f : UniformSpace.Completion S → S.topologicalClosure) = ce := by
    apply cPkg.funext f.continuous ce.uniformContinuous_toFun.continuous
    intro x
    exact (hf x).trans (cPkg.compare_coe pkg x).symm
  have hbij : Function.Bijective f := by
    change Function.Bijective (f : UniformSpace.Completion S → S.topologicalClosure)
    rw [hfun]
    exact ce.bijective
  let lin : UniformSpace.Completion S ≃ₗ[ℝ] S.topologicalClosure :=
    LinearEquiv.ofBijective f.toLinearMap hbij
  have hsymm : (lin.symm : S.topologicalClosure → UniformSpace.Completion S) = ce.symm := by
    funext y
    apply hbij.1
    calc
      f (lin.symm y) = y := lin.apply_symm_apply y
      _ = ce (ce.symm y) := (ce.apply_symm_apply y).symm
      _ = f (ce.symm y) := by rw [← hfun]
  have hhomeo : IsHomeomorph lin := by
    rw [LinearEquiv.isHomeomorph_iff]
    constructor
    · exact f.continuous
    · rw [hsymm]
      exact ce.uniformContinuous_invFun.continuous
  exact ⟨ContinuousLinearEquiv.ofIsHomeomorph lin hhomeo, hf⟩

end

end Papers.ComplexityPolishSubgroups20261115.CanonicalModels

#print axioms Papers.ComplexityPolishSubgroups20261115.CanonicalModels.subspace_completion_equiv
