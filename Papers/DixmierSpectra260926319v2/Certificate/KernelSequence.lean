module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialExactSequence
public import Toolkit.Foundations.Operator.TensorDensity
public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealQuotient

/-!
# Functionals on tensor products with an exact C*-algebra

Let A be an exact C*-algebra and L a *-homomorphism of a C*-algebra D into W. A linear functional on
A ⊗ D which is bounded by the least C*-norm and vanishes on A ⊗ ker(L) is bounded by the least
C*-norm of the image in A ⊗ W. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra TensorProduct

universe u v w

section Kernel

variable {D : Type v} {W : Type w} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra W]

/-- The kernel of a *-homomorphism, as a C*-subalgebra. -/
def kernelSubalgebra (L : D →⋆ₙₐ[ℂ] W) : NonUnitalStarSubalgebra ℂ D where
  carrier := {d | L d = 0}
  add_mem' {a b} ha hb := by
    change L (a + b) = 0
    rw [map_add, show L a = 0 from ha, show L b = 0 from hb, add_zero]
  zero_mem' := map_zero L
  mul_mem' {a b} ha _ := by
    change L (a * b) = 0
    rw [map_mul, show L a = 0 from ha, zero_mul]
  smul_mem' c a ha := by
    change L (c • a) = 0
    rw [map_smul, show L a = 0 from ha, smul_zero]
  star_mem' {a} ha := by
    change L (star a) = 0
    rw [map_star, show L a = 0 from ha, star_zero]

instance (L : D →⋆ₙₐ[ℂ] W) : IsClosed (kernelSubalgebra L : Set D) :=
  isClosed_eq (map_continuous L) continuous_const

/-- **The exact sequence of a *-homomorphism**: a *-homomorphism of D is the composition of the
quotient map of an exact sequence and an injective *-homomorphism. -/
theorem exists_kernel_shortExact (L : D →⋆ₙₐ[ℂ] W) :
    ∃ (I Q : Type v) (_ : NonUnitalCStarAlgebra I) (_ : NonUnitalCStarAlgebra Q) (i : I →⋆ₙₐ[ℂ] D)
      (q : D →⋆ₙₐ[ℂ] Q) (L' : Q →⋆ₙₐ[ℂ] W), CStarShortExactPair i q ∧ Function.Injective L' ∧
        (∀ d, L' (q d) = L d) ∧ ∀ x, L (i x) = 0 := by
  let J : TwoSidedIdeal D := TwoSidedIdeal.ker L
  have hJ (d : D) : d ∈ J ↔ L d = 0 := TwoSidedIdeal.mem_ker L
  have hJc : IsClosed (J : Set D) := by
    have h1 : (J : Set D) = {d | L d = 0} := Set.ext hJ
    rw [h1]
    exact isClosed_eq (map_continuous L) continuous_const
  let q := closedIdealQuotientMap J hJc
  have hq (d : D) : q d = 0 ↔ L d = 0 := by
    rw [← hJ]
    exact Submodule.Quotient.mk_eq_zero (closedIdealSubmodule J hJc)
  have hqs : Function.Surjective q := Submodule.Quotient.mk_surjective _
  let F : ClosedIdealQuotient J hJc →ₗ[ℂ] W :=
    (closedIdealSubmodule J hJc).liftQ (L : D →ₗ[ℂ] W) fun d hd ↦ (hJ d).mp hd
  have hF (d : D) : F (q d) = L d := rfl
  let L' : ClosedIdealQuotient J hJc →⋆ₙₐ[ℂ] W :=
    { toFun := F
      map_smul' := F.map_smul
      map_zero' := F.map_zero
      map_add' := F.map_add
      map_mul' := fun x y ↦ by
        obtain ⟨x, rfl⟩ := hqs x
        obtain ⟨y, rfl⟩ := hqs y
        rw [← map_mul, hF, hF, hF, map_mul]
      map_star' := fun x ↦ by
        obtain ⟨x, rfl⟩ := hqs x
        rw [← map_star, hF, hF, map_star] }
  refine ⟨kernelSubalgebra L, ClosedIdealQuotient J hJc, inferInstance, inferInstance,
    NonUnitalStarSubalgebraClass.subtype _, q, L', ⟨Subtype.val_injective, hqs, fun d ↦ ?_⟩, ?_,
    hF, fun x ↦ x.2⟩
  · rw [hq]
    exact ⟨fun h ↦ ⟨⟨d, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  · refine (injective_iff_map_eq_zero L').mpr fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := hqs x
    exact (hq x).mpr hx

end Kernel

section Functional

variable {A : Type u} {D : Type v} {W : Type w} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra W]

/-- Elements of the least tensor product have lifts whose norm is almost the norm of the image. -/
lemma exists_minimalNorm_sub_lt {I Q : Type v} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra Q]
    {i : I →⋆ₙₐ[ℂ] D} {q : D →⋆ₙₐ[ℂ] Q} (h : CStarShortExactPair i q) (hl : HasBoundedLifts A q)
    (y : A ⊗[ℂ] D) {δ : ℝ} (hδ : 0 < δ) : ∃ w : A ⊗[ℂ] I,
      minimalCStarTensorNorm A D (y - LinearMap.lTensor A (i : I →ₗ[ℂ] D) w) <
        minimalCStarTensorNorm A Q (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) y) + δ := by
  obtain ⟨⟨HA, πA⟩, hA⟩ := exists_faithful_hilbertRepresentation A
  obtain ⟨⟨HI, πI⟩, hI⟩ := exists_faithful_hilbertRepresentation I
  obtain ⟨⟨HD, πD⟩, hD⟩ := exists_faithful_hilbertRepresentation D
  obtain ⟨⟨HQ, πQ⟩, hQ⟩ := exists_faithful_hilbertRepresentation Q
  obtain ⟨-, -, hker⟩ := spatial_shortExact hA hI hD hQ h hl
  obtain ⟨w, hw⟩ := exists_norm_sub_apply_lt (fun x hx ↦ (hker x).mp hx)
    (SpatialAlgebra.denseRange_of πA πI) (SpatialAlgebra.of πA πD y) hδ
  refine ⟨w, ?_⟩
  rw [← norm_spatial_of hA hD, ← norm_spatial_of hA hQ, map_sub]
  rw [spatialTensorRight_of, spatialTensorRight_of] at hw
  exact hw

/-- **Functionals which vanish on the kernel**: let A be exact and L a *-homomorphism of D. A linear
functional on A ⊗ D which is bounded by the least C*-norm and vanishes on the elementary tensors a ⊗
d with L(d) = 0 is bounded by the least C*-norm of the image under L. -/
theorem norm_apply_le_of_exact (hA : CStarExact.{u, v} A) (L : D →⋆ₙₐ[ℂ] W) (ψ : A ⊗[ℂ] D →ₗ[ℂ] ℂ)
    (hψ : ∀ y, ‖ψ y‖ ≤ minimalCStarTensorNorm A D y) (hψL : ∀ a d, L d = 0 → ψ (a ⊗ₜ d) = 0)
    (y : A ⊗[ℂ] D) :
    ‖ψ y‖ ≤ minimalCStarTensorNorm A W (LinearMap.lTensor A (L : D →ₗ[ℂ] W) y) := by
  obtain ⟨I, Q, _, _, i, q, L', h, hL', hLq, hLi⟩ := exists_kernel_shortExact L
  have hl := (cstarExact_iff_hasBoundedLifts A).mp hA I D Q i q h
  have h1 (w : A ⊗[ℂ] I) : ψ (LinearMap.lTensor A (i : I →ₗ[ℂ] D) w) = 0 := by
    induction w with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul a x => exact hψL a (i x) (hLi x)
  have h2 : LinearMap.lTensor A (L : D →ₗ[ℂ] W) y =
      LinearMap.lTensor A (L' : Q →ₗ[ℂ] W) (LinearMap.lTensor A (q : D →ₗ[ℂ] Q) y) := by
    rw [← LinearMap.lTensor_comp_apply]
    exact congrArg (fun F ↦ LinearMap.lTensor A F y) (LinearMap.ext fun d ↦ (hLq d).symm)
  rw [h2]
  refine le_of_le_of_eq ?_ (IsLeastCStarTensorNorm.map_eq (isLeast_minimalCStarTensorNorm A Q)
    (isLeast_minimalCStarTensorNorm A W) (φ := NonUnitalStarAlgHom.id ℂ A) (ψ := L')
    Function.injective_id hL' _).symm
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨w, hw⟩ := exists_minimalNorm_sub_lt h hl y hδ
  refine lt_of_le_of_lt ?_ hw
  have h3 := hψ (y - LinearMap.lTensor A (i : I →ₗ[ℂ] D) w)
  rwa [map_sub, h1, sub_zero] at h3

/-- A linear functional which is bounded by the least C*-norm on the tensors of the elements of
dense subspaces, and bounded on the elementary tensors, is bounded by the least C*-norm. -/
theorem norm_apply_le_of_dense {S : Submodule ℂ A} {T : Submodule ℂ D} (hS : Dense (S : Set A))
    (hT : Dense (T : Set D)) (ψ : A ⊗[ℂ] D →ₗ[ℂ] ℂ) (hψ1 : ∀ a d, ‖ψ (a ⊗ₜ d)‖ ≤ ‖a‖ * ‖d‖)
    (hψ : ∀ y ∈ Submodule.map₂ (TensorProduct.mk ℂ A D) S T,
      ‖ψ y‖ ≤ minimalCStarTensorNorm A D y) (y : A ⊗[ℂ] D) :
    ‖ψ y‖ ≤ minimalCStarTensorNorm A D y := by
  let N := minimalCStarTensorNorm A D
  let p : AddGroupSeminorm (A ⊗[ℂ] D) :=
    { toFun := fun x ↦ ‖ψ x‖ + N x
      map_zero' := by rw [map_zero, map_zero, norm_zero, add_zero]
      add_le' := fun x y ↦ by
        rw [map_add]
        linarith [norm_add_le (ψ x) (ψ y), map_add_le_add N x y]
      neg' := fun x ↦ by rw [map_neg, norm_neg, map_neg_eq_map] }
  have hp (a : A) (d : D) : p (a ⊗ₜ d) ≤ 2 * (‖a‖ * ‖d‖) := by
    have h1 : N (a ⊗ₜ d) ≤ ‖a‖ * ‖d‖ :=
      (isLeast_minimalCStarTensorNorm A D).1.isCStarSeminorm.tmul_le a d
    change ‖ψ (a ⊗ₜ d)‖ + N (a ⊗ₜ d) ≤ _
    linarith [hψ1 a d]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  obtain ⟨y', hy', h1⟩ := exists_mem_map₂_sub_lt_of_bounded zero_le_two hp hS hT y (half_pos hδ)
  have h2 : ‖ψ (y - y')‖ + N (y - y') < δ / 2 := h1
  have h3 : ‖ψ y‖ ≤ ‖ψ (y - y')‖ + ‖ψ y'‖ := by
    have h4 := norm_add_le (ψ (y - y')) (ψ y')
    rwa [← map_add, sub_add_cancel] at h4
  have h5 : N y' ≤ N (y - y') + N y := by
    have h6 := map_sub_le_add N y (y - y')
    rw [sub_sub_cancel] at h6
    linarith
  have h7 : ‖ψ y'‖ ≤ N y' := hψ y' hy'
  change _ < N y + δ
  linarith [norm_nonneg (ψ (y - y')), apply_nonneg N (y - y')]

end Functional

end Papers.DixmierSpectra260926319v2.Certificate
