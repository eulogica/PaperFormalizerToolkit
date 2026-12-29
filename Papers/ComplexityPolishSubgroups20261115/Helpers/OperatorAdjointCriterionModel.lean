module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FullAdjointRange
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels WeakStarDerivative

universe u

private theorem inverseBorelClassLE_of_model_equiv {E X F : Type u}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace F]
    {A : E → F} (hA : Function.Injective A) {v : X → F} (e : E ≃ₜ X)
    (hFactor : ∀ x, v (e x) = A x) (a : CountableOrdinal)
    (hBound : InverseBorelClassLE (modelRangeInverse v) a) :
    InverseBorelClassLE (modelRangeInverse A) a := by
  have hIncl : range A ⊆ range v := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, hFactor x⟩
  let i : range A → range v := inclusion hIncl
  have hInv : modelRangeInverse A = e.symm ∘ modelRangeInverse v ∘ i := by
    symm
    apply modelRangeInverse_unique A hA
    intro y
    change A (e.symm (modelRangeInverse v (i y))) = y.val
    rw [← hFactor, e.apply_symm_apply]
    exact modelRangeInverse_apply_spec v (i y)
  intro C hC
  have h := hBound (e.symm ⁻¹' C) (hC.preimage e.continuous_symm)
  rw [hInv]
  exact h.preimage (continuous_inclusion hIncl)

attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

private theorem model_equiv_of_full_transpose {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) (hr : Function.Injective r)
    (hDense : ModelDenseRange X r) (hFull : ModelTransposeRange X r = univ) :
    ∃ e : ModelLinearEquiv X (Y := E), ∀ x, e.symm x = r x := by
  rcases X with @⟨V, iAdd, iModule, iUniform, _, iFrechet, _, _⟩
  subst_vars
  let _ : AddCommGroup V := iAdd
  let _ : Module ℝ V := iModule
  let _ : UniformSpace V := iUniform
  let _ : BanachTree.FrechetSpace V := iFrechet
  have hEvery φ : ∃ ψ : StrongDual ℝ V, ∀ x, ψ (r x) = (φ : StrongDual ℝ E) x := by
    have hm : StrongDual.toWeakDual φ ∈ ModelTransposeRange _ r := by
      rw [hFull]
      exact mem_univ _
    simpa only [ModelTransposeRange, mem_setOf_eq, StrongDual.toStrongDual_toWeakDual] using hm
  obtain ⟨e, he⟩ := continuousLinearEquiv_of_full_adjoint_range r hr hDense hEvery
  exact ⟨e.symm, he⟩

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [TopologicalSpace.SeparableSpace F] [PolynormableSpace ℝ F]

local instance operatorAdjoint_range_metrizable (A : E →L[ℝ] F) :
    MetrizableSpace (LinearMap.range A.toLinearMap) :=
  MetrizableSpace.subtype (LinearMap.range A.toLinearMap : Set F)

/-- Full adjoint-derived space implies the inverse bound for the actual operator. The
proof uses the existing single-family inputs from Saint-Raymond's Theorems 31 and 36. -/
theorem inverse_of_full_adjointDerived_via_canonical_model
    (A : E →L[ℝ] F) (hA : Function.Injective A) (a : CountableOrdinal)
    (hDerived : transfinite (adjointImage A) a = univ) :
    InverseBorelClassLE (modelRangeInverse (A : E → F)) a := by
  let _ : BanachTree.FrechetSpace E := realBanachFrechet E
  let M := canonicalModel A hA
  let X := M.model31.N a
  let r := M.model31.r a
  let v := operatorModelToAmbient A hA M a
  have hRange : ModelTransposeRange X r = univ :=
    (operatorModelTransposeRange_eq_adjointDerived A hA M a).trans hDerived
  obtain ⟨e, he⟩ := model_equiv_of_full_transpose X r (M.model31.r_injective a)
    (M.model31.r_dense a) hRange
  apply inverseBorelClassLE_of_model_equiv hA e.symm.toHomeomorph _ a
    (operatorModelToAmbient_inverseBorelClassLE A hA M a)
  intro x
  change v (e.symm x) = A x
  rw [he]
  exact operatorModelToAmbient_factorization_apply A hA M a x

end Papers.ComplexityPolishSubgroups20261115
