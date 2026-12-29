module

public import Papers.DixmierSpectra260926319v2.Certificate.ExactnessLifting
public import Papers.DixmierSpectra260926319v2.Certificate.FaithfulRegularSystem
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedRegularGroupUnitary
public import Toolkit.Foundations.Operator.RegularAbsorption
public import Toolkit.Staging.CStarTensorNorms.FaithfulRepresentation

/-!
# The comultiplication of a reduced crossed product

Let Γ act on D, and let u(g) and λ(g) denote the unitaries in the reduced crossed product and in the
reduced group algebra. The map Σ a(g) u(g) ↦ Σ λ(g) ⊗ a(g) u(g) does not increase norms, and neither
does the map Σ λ(h) ⊗ c(h, g) u(g) ↦ Σ c(g, g) u(g). The first statement holds in the stronger form
in which the second factor is mapped to another C*-algebra by a *-homomorphism vanishing on the
coefficients in an invariant ideal I of D, and the norm on the left is that of the crossed product
of D/I. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct

variable {Γ D Q W : Type*} [Group Γ] [DecidableEq Γ] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra Q] [NonUnitalCStarAlgebra W]

local notation "G" => ReducedRegularGroupAlgebra Γ

omit [DecidableEq Γ] in
/-- The value at s of the operator λ(h) ⊗ x at a vector. -/
lemma tensorValue_tensorAction_tmul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ : W →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (h s : Γ) (x : W)
    (F : CrossedPointL2 Γ ⊗[ℂ] K) :
    tensorValue s (tensorAction ((reducedRegularGroupSubalgebra Γ).subtype :
      G →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) σ
        ((reducedRegularGroupUnitary Γ h : G) ⊗ₜ x) F) = σ x (tensorValue (h⁻¹ * s) F) := by
  induction F with
  | zero => simp only [map_zero]
  | add F F' h h' => simp only [map_add, h, h']
  | tmul f k =>
    rw [tensorAction_tmul_tmul, tensorValue_tmul, tensorValue_tmul, map_smul]
    rfl

omit [DecidableEq Γ] in
/-- The least norm on the tensor product with the reduced group algebra, computed in a faithful
representation of the other factor. -/
lemma minimalNorm_eq_norm_tensorAction {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {σ : W →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hσ : Function.Injective σ) (z : G ⊗[ℂ] W) :
    minimalCStarTensorNorm G W z = ‖tensorAction ((reducedRegularGroupSubalgebra Γ).subtype :
      G →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) σ z‖ :=
  DFunLike.congr_fun (eq_of_isLeastCStarTensorNorm (isLeast_minimalCStarTensorNorm G W)
    (isLeast_spatialNorm Subtype.val_injective hσ)) z

/-- Monomials in a C*-algebra W which satisfy the relations of the products a u(g) in a crossed
product by the action α: linear maps a ↦ a u(g), for g in the group. -/
structure CovariantMonomials (α : Γ →* (D →⋆ₙₐ[ℂ] D)) (W : Type*) [NonUnitalCStarAlgebra W] where
  toLinear : Γ → D →ₗ[ℂ] W
  mul_eq : ∀ g h a b, toLinear g a * toLinear h b = toLinear (g * h) (a * α g b)
  star_eq : ∀ g a, star (toLinear g a) = toLinear g⁻¹ (α g⁻¹ (star a))

namespace CovariantMonomials

variable {α : Γ →* (D →⋆ₙₐ[ℂ] D)} (m : CovariantMonomials α W)

omit [DecidableEq Γ] in
lemma action_mul_apply (g h : Γ) (d : D) : α (g * h) d = α g (α h d) := by
  rw [map_mul]
  rfl

/-- The image of covariant monomials under a *-homomorphism. -/
def map {V : Type*} [NonUnitalCStarAlgebra V] (Φ : W →⋆ₙₐ[ℂ] V) : CovariantMonomials α V where
  toLinear g := (Φ : W →ₗ[ℂ] V).comp (m.toLinear g)
  mul_eq g h a b := by
    change Φ (m.toLinear g a) * Φ (m.toLinear h b) = Φ (m.toLinear (g * h) (a * α g b))
    rw [← map_mul, m.mul_eq]
  star_eq g a := by
    change star (Φ (m.toLinear g a)) = Φ (m.toLinear g⁻¹ (α g⁻¹ (star a)))
    rw [← map_star, m.star_eq]

omit [DecidableEq Γ] in
lemma map_toLinear {V : Type*} [NonUnitalCStarAlgebra V] (Φ : W →⋆ₙₐ[ℂ] V) (g : Γ) (d : D) :
    (m.map Φ).toLinear g d = Φ (m.toLinear g d) := rfl

/-- The *-homomorphism of matrices which takes (d(s, t)) to (α(s)(d(s, t)) u(s t⁻¹)). -/
def covariantSection (K : Finset Γ) : CStarMatrix K K D →⋆ₙₐ[ℂ] CStarMatrix K K W where
  toFun M := CStarMatrix.ofMatrix fun x y ↦ m.toLinear ((x : Γ) * (y : Γ)⁻¹) (α x (M x y))
  map_smul' c M := CStarMatrix.ext fun x y ↦ by
    change m.toLinear _ (α x (c • M x y)) = c • m.toLinear _ (α x (M x y))
    rw [map_smul, map_smul]
  map_zero' := CStarMatrix.ext fun x y ↦ by
    change m.toLinear _ (α x 0) = 0
    rw [map_zero, map_zero]
  map_add' M N := CStarMatrix.ext fun x y ↦ by
    change m.toLinear _ (α x (M x y + N x y)) =
      m.toLinear _ (α x (M x y)) + m.toLinear _ (α x (N x y))
    rw [map_add, map_add]
  map_mul' M N := CStarMatrix.ext fun x y ↦ by
    change m.toLinear _ (α x ((M * N) x y)) = ∑ z : K, m.toLinear ((x : Γ) * (z : Γ)⁻¹)
      (α x (M x z)) * m.toLinear ((z : Γ) * (y : Γ)⁻¹) (α z (N z y))
    rw [CStarMatrix.mul_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [m.mul_eq, ← action_mul_apply, inv_mul_cancel_right, map_mul, mul_assoc,
      inv_mul_cancel_left]
  map_star' M := CStarMatrix.ext fun x y ↦ by
    change m.toLinear _ (α x (star (M y x))) = star (m.toLinear _ (α y (M y x)))
    rw [m.star_eq, ← map_star, ← action_mul_apply, mul_inv_rev, inv_inv, inv_mul_cancel_right]

omit [DecidableEq Γ] in
lemma covariantSection_apply (K : Finset Γ) (M : CStarMatrix K K D) (x y : K) :
    m.covariantSection K M x y = m.toLinear ((x : Γ) * (y : Γ)⁻¹) (α x (M x y)) := rfl

/-- The map Σ a(g) u(g) ↦ Σ λ(g) ⊗ a(g) u(g) on finitely supported functions. -/
def comultiplication : (Γ →₀ D) →ₗ[ℂ] G ⊗[ℂ] W :=
  Finsupp.lsum ℂ fun g ↦ (TensorProduct.mk ℂ G W (reducedRegularGroupUnitary Γ g : G)).comp
    (m.toLinear g)

omit [DecidableEq Γ] in
lemma comultiplication_apply (a : Γ →₀ D) :
    m.comultiplication a = ∑ g ∈ a.support,
      (reducedRegularGroupUnitary Γ g : G) ⊗ₜ m.toLinear g (a g) := by
  rw [comultiplication, Finsupp.lsum_apply]
  rfl

/-- **The comultiplication is contractive**: let q be a surjective equivariant *-homomorphism of the
coefficients, and suppose that the monomials vanish at the kernel of q. Then the norm of
Σ λ(g) ⊗ a(g) u(g) is at most the norm of Σ q(a(g)) u(g) in the reduced crossed product. -/
theorem minimalNorm_comultiplication_le {q : D →⋆ₙₐ[ℂ] Q} (hq : Function.Surjective q)
    (t : FaithfulRegularSystem Γ Q) (hqe : ∀ g d, q (α g d) = t.action g (q d))
    (hm : ∀ g d, q d = 0 → m.toLinear g d = 0) (a : Γ →₀ D) :
    minimalCStarTensorNorm G W (m.comultiplication a) ≤
      ‖t.finite (a.mapRange q (map_zero q))‖ := by
  let _ := CStarAlgebra.spectralOrder D
  let _ := CStarAlgebra.spectralOrderedRing D
  let _ := CStarAlgebra.spectralOrder Q
  let _ := CStarAlgebra.spectralOrderedRing Q
  let _ := CStarAlgebra.spectralOrder W
  let _ := CStarAlgebra.spectralOrderedRing W
  obtain ⟨σ, hσ⟩ := exists_faithful_hilbertRepresentation W
  rw [minimalNorm_eq_norm_tensorAction hσ]
  let w : Γ → W := fun g ↦ m.toLinear g (a g)
  have hT (F : CrossedPointL2 Γ ⊗[ℂ] σ.H) (x : Γ) :
      tensorValue x (tensorAction ((reducedRegularGroupSubalgebra Γ).subtype :
        G →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) σ.hom (m.comultiplication a) F) =
        ∑ g ∈ a.support, σ.hom (w g) (tensorValue (g⁻¹ * x) F) := by
    rw [comultiplication_apply, map_sum, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ tensorValue_tensorAction_tmul σ.hom g x _ F
  have hw (x : Γ) (g : Γ) (hg : g ∉ a.support) : σ.hom (w g) = 0 := by
    change σ.hom (m.toLinear g (a g)) = 0
    rw [Finsupp.notMem_support_iff.mp hg, map_zero, map_zero]
  refine norm_le_of_sectionMatrix (val := tensorValue) (b := fun _ g ↦ σ.hom (w g))
    hasSum_norm_tensorValue hw hT (norm_nonneg _) fun K ↦ ?_
  have h1 : ‖matrixOperatorFun (sectionMatrix (fun _ g ↦ σ.hom (w g)) K)‖ =
      ‖sectionMatrix (fun _ g ↦ w g) K‖ :=
    norm_matrixOperatorFun_map hσ (sectionMatrix (fun _ g ↦ w g) K)
  let Ψ := m.covariantSection K
  have h2 : sectionMatrix (fun _ g ↦ w g) K = Ψ (coefficientSection α a K) := by
    refine CStarMatrix.ext fun x y ↦ ?_
    change m.toLinear _ (a _) = m.toLinear _ (α x (α (x : Γ)⁻¹ (a _)))
    rw [← action_mul_apply, mul_inv_cancel, map_one]
    rfl
  let qK : CStarMatrix K K D →⋆ₙₐ[ℂ] CStarMatrix K K Q := CStarMatrix.mapₙₐ q
  have hqK : Function.Surjective qK := fun M ↦
    ⟨CStarMatrix.ofMatrix fun x y ↦ Function.surjInv hq (M x y),
      CStarMatrix.ext fun x y ↦ Function.surjInv_eq hq (M x y)⟩
  have h3 (M : CStarMatrix K K D) (hM : qK M = 0) : Ψ M = 0 := by
    refine CStarMatrix.ext fun x y ↦ ?_
    have h4 : q (M x y) = 0 := congrFun (congrFun hM x) y
    exact hm _ _ (by rw [hqe, h4, map_zero])
  rw [h1, h2]
  refine (norm_apply_le_of_ker_le hqK Ψ h3 _).trans ?_
  have h5 : qK (coefficientSection α a K) =
      coefficientSection t.action (a.mapRange q (map_zero q)) K :=
    (coefficientSection_map α hqe a K).symm
  rw [h5]
  exact norm_coefficientSection_le t.action t.faithful _ K

end CovariantMonomials

end Papers.DixmierSpectra260926319v2.Certificate
