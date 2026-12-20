module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialExactnessTransport

/-!
# Exactness is invariant under star algebra equivalence

The algebraic tensor map determines the map on the completed spatial
tensor product. Its identity and composition laws give commuting
equivalences of the three terms in the exactness test.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

universe u v w

variable {A B C D E F : Type*}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra F]

local notation "ι" => cstarTensorNormToCompletion
local notation "p" => minimalCStarTensorNorm

theorem continuous_minimalCStarTensorMap (f : A →⋆ₙₐ[ℂ] B) (g : D →⋆ₙₐ[ℂ] E) :
    Continuous (minimalCStarTensorMap f g) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := (p A D).toAddGroupNorm.toNormedAddCommGroup
  letI : NormedAddCommGroup (B ⊗[ℂ] E) := (p B E).toAddGroupNorm.toNormedAddCommGroup
  letI : NormedSpace ℂ (A ⊗[ℂ] D) :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm A D).1.1 c x).le }
  letI : NormedSpace ℂ (B ⊗[ℂ] E) :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm B E).1.1 c x).le }
  let F := (TensorProduct.map (f : A →ₗ[ℂ] B) (g : D →ₗ[ℂ] E)).mkContinuous 1
    (fun x => by
      rw [one_mul]
      exact murphy1990_theorem_6_5_1_minimal_tensor_map_contractive f g x)
  change Continuous (fun x : UniformSpace.Completion (A ⊗[ℂ] D) => F.completion x)
  exact F.completion.continuous

@[simp]
theorem minimalCStarTensorMap_coe (f : A →⋆ₙₐ[ℂ] B) (g : D →⋆ₙₐ[ℂ] E)
    (x : A ⊗[ℂ] D) :
    minimalCStarTensorMap f g (ι (p A D) x) =
      ι (p B E) (TensorProduct.map (f : A →ₗ[ℂ] B) (g : D →ₗ[ℂ] E) x) := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := (p A D).toAddGroupNorm.toNormedAddCommGroup
  letI : NormedAddCommGroup (B ⊗[ℂ] E) := (p B E).toAddGroupNorm.toNormedAddCommGroup
  letI : NormedSpace ℂ (A ⊗[ℂ] D) :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm A D).1.1 c x).le }
  letI : NormedSpace ℂ (B ⊗[ℂ] E) :=
    { toModule := inferInstance
      norm_smul_le := fun c x => ((isLeast_minimalCStarTensorNorm B E).1.1 c x).le }
  unfold minimalCStarTensorMap cstarTensorNormToCompletion
  exact ContinuousLinearMap.completion_apply_coe _ _

@[simp]
theorem cstarTensorNormToCompletion_zero_minimal :
    ι (p A D) 0 = 0 := by
  letI : NormedAddCommGroup (A ⊗[ℂ] D) := (p A D).toAddGroupNorm.toNormedAddCommGroup
  change ((0 : A ⊗[ℂ] D) : UniformSpace.Completion (A ⊗[ℂ] D)) = 0
  exact UniformSpace.Completion.coe_zero

@[simp]
theorem minimalCStarTensorMap_zero (f : A →⋆ₙₐ[ℂ] B) (g : D →⋆ₙₐ[ℂ] E) :
    minimalCStarTensorMap f g 0 = 0 := by
  simpa only [map_zero, cstarTensorNormToCompletion_zero_minimal] using
    minimalCStarTensorMap_coe f g 0

theorem minimalCStarTensorMap_comp
    (f₂ : B →⋆ₙₐ[ℂ] C) (g₂ : E →⋆ₙₐ[ℂ] F)
    (f₁ : A →⋆ₙₐ[ℂ] B) (g₁ : D →⋆ₙₐ[ℂ] E) :
    minimalCStarTensorMap (f₂.comp f₁) (g₂.comp g₁) =
      minimalCStarTensorMap f₂ g₂ ∘ minimalCStarTensorMap f₁ g₁ := by
  apply (denseRange_cstarTensorNormToCompletion (p A D)).equalizer
    (continuous_minimalCStarTensorMap _ _)
    ((continuous_minimalCStarTensorMap f₂ g₂).comp (continuous_minimalCStarTensorMap f₁ g₁))
  funext x
  simp only [Function.comp_apply, minimalCStarTensorMap_coe]
  exact congrArg (ι (p C F))
    (TensorProduct.map_map (f₂ : B →ₗ[ℂ] C) (g₂ : E →ₗ[ℂ] F)
      (f₁ : A →ₗ[ℂ] B) (g₁ : D →ₗ[ℂ] E) x).symm

theorem minimalCStarTensorMap_id :
    minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ D) = id := by
  apply (denseRange_cstarTensorNormToCompletion (p A D)).equalizer
    (continuous_minimalCStarTensorMap _ _) continuous_id
  funext x
  simp only [Function.comp_apply, minimalCStarTensorMap_coe, id_eq]
  change ι (p A D) (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A)
    (LinearMap.id : D →ₗ[ℂ] D) x) = ι (p A D) x
  rw [TensorProduct.map_id, LinearMap.id_apply]

/-- A star algebra equivalence in the left factor gives an equivalence
on the spatial completions with the right factor fixed. -/
def minimalCStarTensorEquivLeft (e : A ≃⋆ₐ[ℂ] B) (D : Type*) [NonUnitalCStarAlgebra D] :
    MinimalCStarTensor A D ≃ MinimalCStarTensor B D where
  toFun := minimalCStarTensorMap e.toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ D)
  invFun := minimalCStarTensorMap e.symm.toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ D)
  left_inv x := by
    have h : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ A := by
      ext a
      exact e.symm_apply_apply a
    have hD : (NonUnitalStarAlgHom.id ℂ D).comp (NonUnitalStarAlgHom.id ℂ D) =
        NonUnitalStarAlgHom.id ℂ D := rfl
    simpa only [h, hD, minimalCStarTensorMap_id, Function.comp_apply, id_eq] using
      (congrFun (minimalCStarTensorMap_comp e.symm.toNonUnitalStarAlgHom
        (NonUnitalStarAlgHom.id ℂ D) e.toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ D)) x).symm
  right_inv x := by
    have h : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom =
        NonUnitalStarAlgHom.id ℂ B := by
      ext b
      exact e.apply_symm_apply b
    have hD : (NonUnitalStarAlgHom.id ℂ D).comp (NonUnitalStarAlgHom.id ℂ D) =
        NonUnitalStarAlgHom.id ℂ D := rfl
    simpa only [h, hD, minimalCStarTensorMap_id, Function.comp_apply, id_eq] using
      (congrFun (minimalCStarTensorMap_comp e.toNonUnitalStarAlgHom
        (NonUnitalStarAlgHom.id ℂ D) e.symm.toNonUnitalStarAlgHom (NonUnitalStarAlgHom.id ℂ D)) x).symm

theorem minimalCStarTensorEquivLeft_natural (e : A ≃⋆ₐ[ℂ] B) (g : D →⋆ₙₐ[ℂ] E)
    (x : MinimalCStarTensor A D) :
    minimalCStarTensorEquivLeft e E (minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ A) g x) =
      minimalCStarTensorMap (NonUnitalStarAlgHom.id ℂ B) g (minimalCStarTensorEquivLeft e D x) := by
  let f := e.toNonUnitalStarAlgHom
  have h₁ := congrFun (minimalCStarTensorMap_comp f (NonUnitalStarAlgHom.id ℂ E)
    (NonUnitalStarAlgHom.id ℂ A) g) x
  have h₂ := congrFun (minimalCStarTensorMap_comp (NonUnitalStarAlgHom.id ℂ B) g
    f (NonUnitalStarAlgHom.id ℂ D)) x
  rw [NonUnitalStarAlgHom.comp_id, NonUnitalStarAlgHom.id_comp] at h₁
  rw [NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id] at h₂
  exact h₁.symm.trans h₂

/-- Exactness of the source algebra transports across a star algebra equivalence. -/
theorem CStarExact.of_starAlgEquiv
    {A : Type u} {B : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (hA : CStarExact.{u, v} A) (e : A ≃⋆ₐ[ℂ] B) : CStarExact.{w, v} B := by
  intro I D Q _ _ _ i q hexact
  exact (hA I D Q i q hexact).of_commuting_equivalences
    (minimalCStarTensorEquivLeft e I) (minimalCStarTensorEquivLeft e D)
    (minimalCStarTensorEquivLeft e Q) (minimalCStarTensorMap_zero _ _)
    (minimalCStarTensorEquivLeft_natural e i) (minimalCStarTensorEquivLeft_natural e q)

#print axioms CStarExact.of_starAlgEquiv

end Papers.DixmierSpectra260926319v2.Certificate
