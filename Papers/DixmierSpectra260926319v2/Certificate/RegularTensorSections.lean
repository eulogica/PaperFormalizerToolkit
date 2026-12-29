module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularFiniteSections
public import Toolkit.Staging.CStarTensorNorms.SpatialAlgebra
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Regular operators and spatial tensor products

Let Γ act on A, and let A and D be represented on Hilbert spaces H and K. An algebraic tensor of
finitely supported functions on Γ with values in A and elements of D is a finitely supported
function with values in A ⊗ D. It acts on ℓ²(Γ, H) ⊗ K, and on ℓ²(Γ, E) for the completion E of H ⊗
K. The norms of the two operators agree, since both are determined by the same finite matrices. So
the least norm on the tensor product of a reduced crossed product by Γ with D is the reduced norm of
the crossed product of the tensor product of A and D. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity UniformSpace
open scoped CStarAlgebra TensorProduct InnerProductSpace

variable {Γ : Type*} {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Evaluation

/-- The value at t of a vector of ℓ²(Γ, H) ⊗ K, in the completion of H ⊗ K. -/
def tensorEval (t : Γ) : RegularHilbertL2 Γ H ⊗[ℂ] K →ₗ[ℂ] Completion (H ⊗[ℂ] K) :=
  (Completion.toComplL (𝕜 := ℂ) (E := H ⊗[ℂ] K)).toLinearMap ∘ₗ
    LinearMap.rTensor K (regularEval t)

omit [CompleteSpace H] [CompleteSpace K] in
lemma tensorEval_tmul (t : Γ) (f : RegularHilbertL2 Γ H) (k : K) :
    tensorEval t (f ⊗ₜ[ℂ] k) = ((regularEval t f ⊗ₜ[ℂ] k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
lemma hasSum_inner_tensorEval (F G : RegularHilbertL2 Γ H ⊗[ℂ] K) :
    HasSum (fun t ↦ ⟪tensorEval t F, tensorEval t G⟫_ℂ) ⟪F, G⟫_ℂ := by
  induction F with
  | zero => simpa only [map_zero, inner_zero_left] using hasSum_zero
  | add F F' h h' => simpa only [map_add, inner_add_left] using h.add h'
  | tmul f k =>
    induction G with
    | zero => simpa only [map_zero, inner_zero_right] using hasSum_zero
    | add G G' h h' => simpa only [map_add, inner_add_right] using h.add h'
    | tmul g l =>
      have h1 (t : Γ) : ⟪tensorEval t (f ⊗ₜ[ℂ] k), tensorEval t (g ⊗ₜ[ℂ] l)⟫_ℂ =
          ⟪f t, g t⟫_ℂ * ⟪k, l⟫_ℂ := by
        rw [tensorEval_tmul, tensorEval_tmul, Completion.inner_coe, TensorProduct.inner_tmul]
        rfl
      have h2 := (lp.hasSum_inner (𝕜 := ℂ) f g).mul_right ⟪k, l⟫_ℂ
      rw [TensorProduct.inner_tmul]
      simp only [h1]
      exact h2

omit [CompleteSpace H] in
lemma reCLM_inner_self (x : H) : Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace H] [CompleteSpace K] in
lemma hasSum_norm_tensorEval (F : RegularHilbertL2 Γ H ⊗[ℂ] K) :
    HasSum (fun t ↦ ‖tensorEval t F‖ ^ 2) (‖F‖ ^ 2) := by
  have h1 := (hasSum_inner_tensorEval F F).mapL Complex.reCLM
  simpa only [reCLM_inner_self] using h1

omit [CompleteSpace H] [CompleteSpace K] in
/-- Finitely many values can be prescribed approximately. -/
lemma exists_tensorEval_approx (S : Finset Γ) (x : Γ → Completion (H ⊗[ℂ] K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : RegularHilbertL2 Γ H ⊗[ℂ] K, (∀ t ∉ S, tensorEval t F = 0) ∧
      ∀ t ∈ S, ‖tensorEval t F - x t‖ < ε := by
  classical
  have h1 (t : Γ) : ∃ y : H ⊗[ℂ] K, ‖(y : Completion (H ⊗[ℂ] K)) - x t‖ < ε := by
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := Metric.mem_closure_iff.mp
      (Completion.denseRange_coe (α := H ⊗[ℂ] K) (x t)) ε hε
    exact ⟨y, by rwa [← dist_eq_norm, dist_comm]⟩
  choose y hy using h1
  let e (t : Γ) : H →ₗ[ℂ] RegularHilbertL2 Γ H := lp.lsingle (E := fun _ : Γ ↦ H) 2 t
  have he (s t : Γ) (z : H ⊗[ℂ] K) : tensorEval s (LinearMap.rTensor K (e t) z) =
      if s = t then (z : Completion (H ⊗[ℂ] K)) else 0 := by
    have h2 : regularEval s ∘ₗ e t = if s = t then LinearMap.id else 0 := by
      refine LinearMap.ext fun v ↦ ?_
      change (lp.single 2 t v : RegularHilbertL2 Γ H) s = _
      by_cases hst : s = t
      · subst hst
        rw [if_pos rfl, lp.single_apply_self]
        rfl
      · rw [if_neg hst, lp.single_apply_ne _ _ _ hst]
        rfl
    change ((LinearMap.rTensor K (regularEval s) (LinearMap.rTensor K (e t) z) : H ⊗[ℂ] K) :
      Completion (H ⊗[ℂ] K)) = _
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h2]
    split_ifs
    · rw [LinearMap.rTensor_id, LinearMap.id_apply]
    · rw [LinearMap.rTensor_zero, LinearMap.zero_apply, Completion.coe_zero]
  refine ⟨∑ t ∈ S, LinearMap.rTensor K (e t) (y t), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [he]
    exact if_neg fun h : s = t ↦ hs (h ▸ ht)
  · rw [map_sum]
    simp only [he]
    rw [Finset.sum_ite_eq, if_pos hs]
    exact hy s

end Evaluation

section Norm

variable [Group Γ] [DecidableEq Γ] {B : Type*} [NonUnitalCStarAlgebra B]
  (α : Γ →* (A →⋆ₙₐ[ℂ] A)) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))
  {σ : B →⋆ₙₐ[ℂ] (RegularHilbertL2 Γ H →L[ℂ] RegularHilbertL2 Γ H)} {e : (Γ →₀ A) →ₗ[ℂ] B}

/-- A tensor of finitely supported functions and elements of D, as a function with values in the
tensor product. -/
def tensorCoefficients : (Γ →₀ A) ⊗[ℂ] D →ₗ[ℂ] Γ →₀ A ⊗[ℂ] D :=
  (TensorProduct.finsuppLeft ℂ ℂ A D Γ).toLinearMap

omit [Group Γ] in
lemma tensorCoefficients_single_tmul (g : Γ) (a : A) (d : D) :
    tensorCoefficients (Finsupp.single g a ⊗ₜ[ℂ] d) = Finsupp.single g (a ⊗ₜ[ℂ] d) := by
  refine Finsupp.ext fun h ↦ ?_
  refine (TensorProduct.finsuppLeft_apply_tmul_apply _ _ _).trans ?_
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rfl
  · rw [TensorProduct.zero_tmul]

/-- The action of an element of A ⊗ D on the value at a point. -/
def tensorEntry (s : Γ) : A ⊗[ℂ] D →ₗ[ℂ] (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)) :=
  (spatialRepresentation π ρ : A ⊗[ℂ] D →ₗ[ℂ] _) ∘ₗ LinearMap.rTensor D (α s⁻¹ : A →ₗ[ℂ] A)

omit [DecidableEq Γ] in
lemma tensorEntry_tmul (s t : Γ) (a : A) (d : D) (f : RegularHilbertL2 Γ H) (k : K) :
    tensorEntry α π ρ s (a ⊗ₜ[ℂ] d) (tensorEval t (f ⊗ₜ[ℂ] k)) =
      ((π (α s⁻¹ a) (regularEval t f) ⊗ₜ[ℂ] ρ d k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) := by
  rw [tensorEval_tmul]
  change (tensorAction π ρ (α s⁻¹ a ⊗ₜ[ℂ] d)).completion _ = _
  rw [ContinuousLinearMap.completion_apply_coe, tensorAction_tmul_tmul]

variable {α π}

/-- The operator of a tensor, evaluated at a point. -/
lemma tensorEval_tensorAction (he : ∀ a, σ (e a) = regularHilbertFiniteOperator α π a)
    (z : (Γ →₀ A) ⊗[ℂ] D) (F : RegularHilbertL2 Γ H ⊗[ℂ] K) (s : Γ) :
    tensorEval s (tensorAction σ ρ (LinearMap.rTensor D e z) F) =
      (tensorCoefficients z).sum fun g x ↦ tensorEntry α π ρ s x (tensorEval (g⁻¹ * s) F) := by
  have h0 (g : Γ) : tensorEntry α π ρ s 0 (tensorEval (g⁻¹ * s) F) = 0 := by
    rw [map_zero, zero_apply]
  have hadd (g : Γ) (x y : A ⊗[ℂ] D) : tensorEntry α π ρ s (x + y) (tensorEval (g⁻¹ * s) F) =
      tensorEntry α π ρ s x (tensorEval (g⁻¹ * s) F) +
        tensorEntry α π ρ s y (tensorEval (g⁻¹ * s) F) := by
    rw [map_add, add_apply]
  induction z with
  | zero => simp only [map_zero, zero_apply, Finsupp.sum_zero_index]
  | add y z hy hz =>
    rw [map_add, map_add, map_add, add_apply, map_add, hy, hz, Finsupp.sum_add_index' h0 hadd]
  | tmul a d =>
    induction a using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_apply, Finsupp.sum_zero_index]
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_apply, map_add, ha, hb,
        Finsupp.sum_add_index' h0 hadd]
    | single g a =>
      rw [tensorCoefficients_single_tmul, Finsupp.sum_single_index (h0 g)]
      clear h0 hadd
      induction F with
      | zero => simp only [map_zero]
      | add F G hF hG => simp only [map_add, hF, hG]
      | tmul f k =>
        rw [tensorEntry_tmul, LinearMap.rTensor_tmul, tensorAction_tmul_tmul, tensorEval_tmul, he,
          regularHilbertFiniteOperator_eval]
        change ((((Finsupp.single g a).sum fun g x ↦ π (α s⁻¹ x) (regularEval (g⁻¹ * s) f)) ⊗ₜ[ℂ]
          ρ d k : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) = _
        rw [Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_apply])]

variable {T : Type*} [NonUnitalCStarAlgebra T] {β : Γ →* (T →⋆ₙₐ[ℂ] T)}
  {τ : T →⋆ₙₐ[ℂ] (Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K))}

/-- **The norm of a tensor of regular operators** is the norm of the regular operator with the
coefficients in the spatial tensor product. -/
theorem norm_tensorAction_eq_norm_regular
    (he : ∀ a, σ (e a) = regularHilbertFiniteOperator α π a) (z : (Γ →₀ A) ⊗[ℂ] D) (c : Γ →₀ T)
    (hc : ∀ s g, τ (β s⁻¹ (c g)) = tensorEntry α π ρ s (tensorCoefficients z g)) :
    ‖tensorAction σ ρ (LinearMap.rTensor D e z)‖ = ‖regularHilbertFiniteOperator β τ c‖ := by
  have hb (s g : Γ) (hg : g ∉ (tensorCoefficients z).support) : regularEntry β τ c s g = 0 := by
    rw [regularEntry, hc, Finsupp.notMem_support_iff.mp hg, map_zero]
  have h1 (F : RegularHilbertL2 Γ H ⊗[ℂ] K) (s : Γ) :
      tensorEval s (tensorAction σ ρ (LinearMap.rTensor D e z) F) =
        ∑ g ∈ (tensorCoefficients z).support,
          regularEntry β τ c s g (tensorEval (g⁻¹ * s) F) := by
    rw [tensorEval_tensorAction ρ he, Finsupp.sum]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [regularEntry, hc]
  have h2 := regularHilbertFiniteOperator_eval β τ c
  have hb' := regularEntry_eq_zero β τ c
  generalize regularHilbertFiniteOperator β τ c = R at h2 ⊢
  generalize tensorAction σ ρ (LinearMap.rTensor D e z) = L at h1 ⊢
  refine le_antisymm ?_ ?_
  · refine norm_le_of_sectionMatrix (V := RegularHilbertL2 Γ H ⊗[ℂ] K) (val := tensorEval) (T := L)
      (S := (tensorCoefficients z).support) (b := regularEntry β τ c)
      hasSum_norm_tensorEval hb h1 (norm_nonneg _) fun K' ↦ ?_
    exact norm_sectionMatrix_le (V := RegularHilbertL2 Γ (Completion (H ⊗[ℂ] K)))
      (val := regularEval) (T := R) (S := c.support) (b := regularEntry β τ c)
      hasSum_norm_regularEval hb' h2 exists_regularEval_eq K'
  · refine norm_le_of_sectionMatrix (V := RegularHilbertL2 Γ (Completion (H ⊗[ℂ] K)))
      (val := regularEval) (T := R) (S := c.support) (b := regularEntry β τ c)
      hasSum_norm_regularEval hb' h2 (norm_nonneg _) fun K' ↦ ?_
    exact norm_sectionMatrix_le_of_approx (V := RegularHilbertL2 Γ H ⊗[ℂ] K) (val := tensorEval)
      (T := L) (S := (tensorCoefficients z).support) (b := regularEntry β τ c)
      hasSum_norm_tensorEval hb h1 exists_tensorEval_approx K'

end Norm

end Papers.DixmierSpectra260926319v2.Certificate
