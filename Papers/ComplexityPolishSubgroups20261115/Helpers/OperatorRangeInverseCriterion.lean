module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiLimitReduction
public import Papers.ComplexityPolishSubgroups20261115.TThmSaintRaymondRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy CanonicalModels
open scoped Ordinal

universe u

private theorem openTrace_iff_relative_inverse {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : Set Y) (i : Z ≃ S) (e : X ≃ₜ Z) (r : Ordinal.{0}) :
    OpenHasTrace (fun z ↦ (i z : Y)) r ↔
      ∀ C : Set X, IsClosed C → IsPi S r ((e.symm ∘ i.symm) ⁻¹' C) := by
  constructor
  · intro h C hC
    obtain ⟨B, hB, hEq⟩ := exists_isPi_preimage_of_isClosed h (hC.preimage e.continuous_symm)
    have hSame : Subtype.val ⁻¹' B = (e.symm ∘ i.symm) ⁻¹' C := by
      ext x
      have hx := Set.ext_iff.mp hEq (i.symm x)
      simpa only [mem_preimage, Function.comp_apply, i.apply_symm_apply] using hx
    rw [← hSame]
    exact hB.preimage continuous_subtype_val
  · intro h U hU
    have hOpen := hU.preimage e.continuous
    have hRel := h (e ⁻¹' U)ᶜ hOpen.isClosed_compl
    have hSigma : IsSigma S r ((e.symm ∘ i.symm) ⁻¹' (e ⁻¹' U)) := by
      simpa only [IsPi, preimage_compl, compl_compl] using hRel
    obtain ⟨B, hB, hEq⟩ := hSigma.exists_ambient
    refine ⟨B, hB, ?_⟩
    ext z
    have hz := Set.ext_iff.mp hEq (i z)
    simpa only [mem_preimage, Function.comp_apply, i.symm_apply_apply, e.apply_symm_apply] using hz

variable {E F : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolishSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [PolishSpace F]

/-- The range and inverse conditions of the criterion on the literal operator
range. The inverse has the inherited ambient subspace topology on its domain. -/
theorem operator_range_inverse_criterion (A : E →L[ℝ] F) (hA : Function.Injective A)
    (a : CountableOrdinal) :
    (IsPi F (1 + a.val + 1) (range A) ↔
      InverseBorelClassLE (modelRangeInverse (A : E → F)) a) ∧
    (a.val = 0 ∨ Order.IsSuccLimit a.val →
      IsPi F (1 + a.val + 1) (range A) → IsPi F (1 + a.val) (range A)) := by
  let : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let : PolishSpace (Multiplicative F) := inferInstanceAs (PolishSpace F)
  let f : Multiplicative E →* Multiplicative F := A.toLinearMap.toAddMonoidHom.toMultiplicative
  let H := PolishSubgroup.ofContinuousInjectiveHom f A.continuous hA
  let e : @Homeomorph (Multiplicative E) H.subgroup
      (inferInstanceAs (TopologicalSpace E)) H.topology :=
    PolishSubgroup.rangeHomeomorph f A.continuous hA
  let i : H.subgroup ≃ range A :=
    { toFun := fun z ↦ ⟨z.val, z.property⟩
      invFun := fun z ↦ ⟨z.val, z.property⟩
      left_inv := fun z ↦ Subtype.ext rfl
      right_inv := fun z ↦ Subtype.ext rfl }
  let eEquiv : Multiplicative E ≃ H.subgroup :=
    @Homeomorph.toEquiv (Multiplicative E) H.subgroup
      (inferInstanceAs (TopologicalSpace E)) H.topology e
  let eqRange : Multiplicative E ≃* f.range := MonoidHom.ofInjective hA
  have hInv : eEquiv.symm ∘ i.symm = modelRangeInverse (A : E → F) := by
    funext x
    apply hA
    change f (eqRange.symm (⟨x.val, x.property⟩ : f.range)) =
      A (modelRangeInverse (A : E → F) x)
    exact (MonoidHom.apply_ofInjective_symm hA (⟨x.val, x.property⟩ : f.range)).trans
      (modelRangeInverse_apply_spec (A : E → F) x).symm
  have hTrace : sourceHasOpenTrace H a ↔
      InverseBorelClassLE (modelRangeInverse (A : E → F)) a := by
    have h := @openTrace_iff_relative_inverse (Multiplicative E) F H.subgroup
      (inferInstanceAs (TopologicalSpace E)) inferInstance H.topology (range A) i e (1 + a.val)
    change sourceHasOpenTrace H a ↔
      ∀ C : Set E, IsClosed C → IsPi (range A) (1 + a.val) ((eEquiv.symm ∘ i.symm) ⁻¹' C) at h
    rw [hInv] at h
    exact h
  have hStage : IsPi F (1 + a.val + 1) (range A) ↔ soleckiStage H a = H := by
    constructor
    · intro h
      apply PolishSubgroup.eq_of_subgroup_eq
      exact le_antisymm ((theorem_characterize_solecki H a).2.2 ⟨le_rfl, h⟩)
        (soleckiStage_contains H a)
    · intro h
      have hPi := (theorem_characterize_solecki H a).2.1.2
      rwa [h] at hPi
  have hEquiv := hStage.trans ((sourceHasOpenTrace_iff_stage_eq H a).symm.trans hTrace)
  exact ⟨hEquiv,
    fun ha h ↦ farahSoleckiLimitReduction_checked H a ha h⟩

end Papers.ComplexityPolishSubgroups20261115
