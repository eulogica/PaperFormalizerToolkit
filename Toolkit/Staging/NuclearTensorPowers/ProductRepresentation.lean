module

public import Toolkit.Foundations.Operator.Intertwiners
public import Toolkit.Staging.NuclearTensorPowers.Absorption

/-!
# Tensor products of irreducible representations

Let π and ρ be irreducible representations of unital C*-algebras B and N on H and K. An operator on
the tensor product of H and K that commutes with π(b) ⊗ 1 and with 1 ⊗ ρ(c) for all b and c is a
scalar: by Schur's lemma, its slices with respect to vectors of K are scalars, and so are those with
respect to vectors of H. If a unitary intertwines the representations b ↦ π(b) ⊗ 1 and b ↦ π'(b) ⊗
1, then one of its slices is a nonzero intertwiner of π and π'. So π and π' are equivalent. -/

@[expose] public section

noncomputable section

namespace Toolkit.Staging.NuclearTensorPowers

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity UniformSpace
open scoped CStarAlgebra TensorProduct InnerProductSpace

variable {B N : Type*} [CStarAlgebra B] [CStarAlgebra N]
  {H H' K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Elementary tensors -/

/-- [The vector ξ ⊗ η in the completed tensor product](goal). -/
def vec (ξ : H) (η : K) : Completion (H ⊗[ℂ] K) := ((ξ ⊗ₜ[ℂ] η : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K))

omit [CompleteSpace H] [CompleteSpace K] in
lemma inner_vec (ξ ξ' : H) (η η' : K) : ⟪vec ξ η, vec ξ' η'⟫_ℂ = ⟪ξ, ξ'⟫_ℂ * ⟪η, η'⟫_ℂ := by
  rw [vec, vec, Completion.inner_coe, TensorProduct.inner_tmul]

omit [CompleteSpace H] [CompleteSpace K] in
lemma norm_vec (ξ : H) (η : K) : ‖vec ξ η‖ = ‖ξ‖ * ‖η‖ := by
  rw [vec, Completion.norm_coe, TensorProduct.norm_tmul]

omit [CompleteSpace H] [CompleteSpace K] in
/-- [Operators which agree on the elementary tensors](hyp:h) are [equal](goal). -/
lemma ext_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S T : Completion (H ⊗[ℂ] K) →L[ℂ] F} (h : ∀ ξ η, S (vec ξ η) = T (vec ξ η)) : S = T := by
  refine completion_operator_ext fun x ↦ ?_
  induction x with
  | zero => rw [Completion.coe_zero, map_zero, map_zero]
  | add x y hx hy => rw [Completion.coe_add, map_add, map_add, hx, hy]
  | tmul ξ η => exact h ξ η

omit [CompleteSpace H] [CompleteSpace K] in
/-- [Vectors with the same inner products with the elementary tensors](hyp:h) are [equal](goal). -/
lemma ext_inner_vec {x y : Completion (H ⊗[ℂ] K)}
    (h : ∀ ξ η, ⟪vec ξ η, x⟫_ℂ = ⟪vec ξ η, y⟫_ℂ) : x = y := by
  have h1 : (innerSL ℂ x : Completion (H ⊗[ℂ] K) →L[ℂ] ℂ) = innerSL ℂ y := by
    refine ext_vec fun ξ η ↦ ?_
    change ⟪x, vec ξ η⟫_ℂ = ⟪y, vec ξ η⟫_ℂ
    rw [← inner_conj_symm, h, inner_conj_symm]
  exact ext_inner_right ℂ fun z ↦ DFunLike.congr_fun h1 z

lemma pairRepresentation_vec (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) (c : N)
    (ξ : H) (η : K) : pairRepresentation π ρ (b ⊗ₜ c) (vec ξ η) = vec (π b ξ) (ρ c η) := by
  change (tensorAction _ _ _).completion ((ξ ⊗ₜ[ℂ] η : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

lemma leftFactor_vec (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (b : B) (ξ : H)
    (η : K) : leftFactor π ρ b (vec ξ η) = vec (π b ξ) η := by
  refine (pairRepresentation_vec π ρ b 1 ξ η).trans ?_
  rw [map_one]
  rfl

lemma rightFactor_vec (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (c : N) (ξ : H)
    (η : K) : rightFactor π ρ c (vec ξ η) = vec ξ (ρ c η) := by
  refine (pairRepresentation_vec π ρ 1 c ξ η).trans ?_
  rw [map_one]
  rfl

/-! ### Slices -/

/-- [The map ξ ↦ ξ ⊗ η](goal). -/
def leftVec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (η : K) :
    H →L[ℂ] Completion (H ⊗[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ vec ξ η
      map_add' := fun ξ ξ' ↦ by rw [vec, TensorProduct.add_tmul, Completion.coe_add]; rfl
      map_smul' := fun c ξ ↦ by rw [vec, ← TensorProduct.smul_tmul', Completion.coe_smul]; rfl }
    ‖η‖ fun ξ ↦ ((norm_vec ξ η).trans (mul_comm _ _)).le

/-- [The map η ↦ ξ ⊗ η](goal). -/
def rightVec (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (ξ : H) :
    K →L[ℂ] Completion (H ⊗[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ vec ξ η
      map_add' := fun η η' ↦ by rw [vec, TensorProduct.tmul_add, Completion.coe_add]; rfl
      map_smul' := fun c η ↦ by rw [vec, TensorProduct.tmul_smul, Completion.coe_smul]; rfl }
    ‖ξ‖ fun η ↦ (norm_vec ξ η).le

/-- [The slice of an operator T with respect to two vectors of K](goal). -/
def leftSlice (T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H' ⊗[ℂ] K)) (η η' : K) : H →L[ℂ] H' :=
  (ContinuousLinearMap.adjoint (leftVec H' η')).comp (T.comp (leftVec H η))

omit [CompleteSpace H] [CompleteSpace K] in
lemma inner_leftSlice (T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H' ⊗[ℂ] K)) (η η' : K) (ξ : H)
    (ξ' : H') : ⟪ξ', leftSlice T η η' ξ⟫_ℂ = ⟪vec ξ' η', T (vec ξ η)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

/-- [The slice of an operator T with respect to two vectors of H](goal). -/
def rightSlice (T : TensorOperators H K) (ξ ξ' : H) : K →L[ℂ] K :=
  (ContinuousLinearMap.adjoint (rightVec K ξ')).comp (T.comp (rightVec K ξ))

omit [CompleteSpace H] in
lemma inner_rightSlice (T : TensorOperators H K) (ξ ξ' : H) (η η' : K) :
    ⟪η', rightSlice T ξ ξ' η⟫_ℂ = ⟪vec ξ' η', T (vec ξ η)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

variable {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {π' : B →⋆ₐ[ℂ] (H' →L[ℂ] H')} {ρ : N →⋆ₐ[ℂ] (K →L[ℂ] K)}

lemma inner_apply_star {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (θ : B →⋆ₐ[ℂ] (F →L[ℂ] F)) (b : B) (x y : F) : ⟪x, θ b y⟫_ℂ = ⟪θ (star b) x, y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- [The slices of an intertwiner of π ⊗ 1 and π' ⊗ 1](hyp:hT) [intertwine π and π'](goal). -/
lemma intertwines_leftSlice {T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H' ⊗[ℂ] K)}
    (hT : ∀ b x, T (leftFactor π ρ b x) = leftFactor π' ρ b (T x)) (η η' : K) :
    Intertwines π.toNonUnitalStarAlgHom π'.toNonUnitalStarAlgHom (leftSlice T η η') := by
  intro b ξ
  refine ext_inner_left ℂ fun ξ' ↦ ?_
  change ⟪ξ', leftSlice T η η' (π b ξ)⟫_ℂ = ⟪ξ', π' b (leftSlice T η η' ξ)⟫_ℂ
  rw [inner_leftSlice, ← leftFactor_vec π ρ, hT, inner_apply_star, inner_apply_star, leftFactor_vec,
    inner_leftSlice]

/-- [The slices of an operator that commutes with 1 ⊗ ρ](hyp:hT) [commute with ρ](goal). -/
lemma intertwines_rightSlice {T : TensorOperators H K}
    (hT : ∀ c x, T (rightFactor π ρ c x) = rightFactor π ρ c (T x)) (ξ ξ' : H) :
    Intertwines ρ.toNonUnitalStarAlgHom ρ.toNonUnitalStarAlgHom (rightSlice T ξ ξ') := by
  intro c η
  refine ext_inner_left ℂ fun η' ↦ ?_
  change ⟪η', rightSlice T ξ ξ' (ρ c η)⟫_ℂ = ⟪η', ρ c (rightSlice T ξ ξ' η)⟫_ℂ
  rw [inner_rightSlice, ← rightFactor_vec π ρ, hT, inner_apply_star, inner_apply_star,
    rightFactor_vec, inner_rightSlice]

/-- **Tensor products of irreducible representations**: if [π and ρ are
irreducible](hyp:hπ,hρ), then [an operator that commutes with π ⊗ 1 and 1 ⊗ ρ](hyp:hl,hr) [is a
scalar](goal). -/
theorem exists_eq_smul_one_of_commute_factors
    (hπ : IsIrreducibleAction π.toNonUnitalStarAlgHom)
    (hρ : IsIrreducibleAction ρ.toNonUnitalStarAlgHom) {T : TensorOperators H K}
    (hl : ∀ b x, T (leftFactor π ρ b x) = leftFactor π ρ b (T x))
    (hr : ∀ c x, T (rightFactor π ρ c x) = rightFactor π ρ c (T x)) :
    ∃ c : ℂ, T = c • (1 : TensorOperators H K) := by
  have := hπ.nontrivial
  obtain ⟨ξ₀, hξ₀⟩ := exists_norm_eq H zero_le_one
  have h0 : ⟪ξ₀, ξ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ₀]
    norm_num
  obtain ⟨c, hc⟩ := hρ.exists_eq_smul_one (intertwines_rightSlice hr ξ₀ ξ₀)
  refine ⟨c, ext_vec fun ξ η ↦ ext_inner_vec fun ξ' η' ↦ ?_⟩
  obtain ⟨d, hd⟩ := hπ.exists_eq_smul_one (intertwines_leftSlice (π' := π) hl η η')
  have h1 (ξ ξ' : H) : ⟪vec ξ' η', T (vec ξ η)⟫_ℂ = d * ⟪ξ', ξ⟫_ℂ := by
    rw [← inner_leftSlice, hd]
    exact inner_smul_right _ _ _
  have h2 : ⟪vec ξ₀ η', T (vec ξ₀ η)⟫_ℂ = c * ⟪η', η⟫_ℂ := by
    rw [← inner_rightSlice, hc]
    exact inner_smul_right _ _ _
  rw [h1, h0, mul_one] at h2
  rw [h1, h2]
  change _ = ⟪vec ξ' η', c • vec ξ η⟫_ℂ
  rw [inner_smul_right, inner_vec]
  ring

/-- If [π and π' are irreducible](hyp:hπ,hπ') and [a unitary intertwines π ⊗ 1 and π' ⊗
1](hyp:hU), then [π and π' are equivalent](goal). -/
theorem exists_unitary_of_leftFactor (hπ : IsIrreducibleAction π.toNonUnitalStarAlgHom)
    (hπ' : IsIrreducibleAction π'.toNonUnitalStarAlgHom) [Nontrivial K]
    (U : Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] Completion (H' ⊗[ℂ] K))
    (hU : ∀ b x, U (leftFactor π ρ b x) = leftFactor π' ρ b (U x)) :
    ∃ V : H ≃ₗᵢ[ℂ] H', ∀ b ξ, V (π b ξ) = π' b (V ξ) := by
  let T : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H' ⊗[ℂ] K) :=
    (U.toContinuousLinearEquiv : _ →L[ℂ] _)
  have := hπ.nontrivial
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  obtain ⟨η, hη⟩ := exists_ne (0 : K)
  obtain ⟨η', hη'⟩ : ∃ η', leftSlice T η η' ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : U (vec ξ η) = 0 := ext_inner_vec fun ξ' η' ↦ by
      have h2 := inner_leftSlice T η η' ξ ξ'
      rw [h η', zero_apply, inner_zero_right] at h2
      rw [inner_zero_right]
      exact h2.symm
    have h2 : ‖vec ξ η‖ = 0 := by rw [← U.norm_map, h1, norm_zero]
    rw [norm_vec, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h2
    exact h2.elim hξ hη
  have h1 := intertwines_leftSlice (T := T) (π' := π') hU η η'
  obtain ⟨V, hV⟩ := hπ.exists_unitary_intertwiner hπ' h1 hη'
  exact ⟨V, (hV (V.toContinuousLinearEquiv : H →L[ℂ] H')).mpr ⟨1, (one_smul _ _).symm⟩⟩

end Toolkit.Staging.NuclearTensorPowers
