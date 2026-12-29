module

public import Papers.DixmierSpectra260926319v2.Certificate.RegularComultiplication

/-!
# The diagonal part of a tensor in the reduced algebras

Let λ(h) denote the unitaries of the reduced group algebra and a u(g) the monomials of the reduced
crossed product of D by Γ. The map Σ λ(h) ⊗ c(h, g) u(g) ↦ Σ c(g, g) u(g) does not increase norms.
Indeed the isometry which takes δ(t) ⊗ ξ to δ(t) ⊗ δ(t) ⊗ ξ compresses the first operator to the
second. -/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra TensorProduct ENNReal

variable {Γ D W : Type*} [Group Γ] [DecidableEq Γ] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra W]

local notation "G" => ReducedRegularGroupAlgebra Γ

namespace CovariantMonomials

variable {α : Γ →* (D →⋆ₙₐ[ℂ] D)} (m : CovariantMonomials α W)

/-- The tensor Σ λ(h) ⊗ c(h, g) u(g) of a finitely supported function c. -/
def pairTensor : (Γ × Γ →₀ D) →ₗ[ℂ] G ⊗[ℂ] W :=
  Finsupp.lsum ℂ fun p ↦ (TensorProduct.mk ℂ G W (reducedRegularGroupUnitary Γ p.1 : G)).comp
    (m.toLinear p.2)

omit [DecidableEq Γ] in
lemma pairTensor_single (p : Γ × Γ) (d : D) : m.pairTensor (Finsupp.single p d) =
    (reducedRegularGroupUnitary Γ p.1 : G) ⊗ₜ m.toLinear p.2 d := by
  rw [pairTensor, Finsupp.lsum_single]
  rfl

omit [DecidableEq Γ] in
lemma pairTensor_apply (c : Γ × Γ →₀ D) : m.pairTensor c = ∑ p ∈ c.support,
    (reducedRegularGroupUnitary Γ p.1 : G) ⊗ₜ m.toLinear p.2 (c p) := by
  rw [pairTensor, Finsupp.lsum_apply]
  rfl

/-- The diagonal part Σ c(g, g) u(g) of a finitely supported function c. -/
def diagonalPart : (Γ × Γ →₀ D) →ₗ[ℂ] W :=
  Finsupp.lsum ℂ fun p ↦ if p.1 = p.2 then m.toLinear p.2 else 0

lemma diagonalPart_single (p : Γ × Γ) (d : D) : m.diagonalPart (Finsupp.single p d) =
    if p.1 = p.2 then m.toLinear p.2 d else 0 := by
  rw [diagonalPart, Finsupp.lsum_single]
  split_ifs <;> rfl

lemma diagonalPart_apply (c : Γ × Γ →₀ D) : m.diagonalPart c = ∑ p ∈ c.support,
    if p.1 = p.2 then m.toLinear p.2 (c p) else 0 := by
  rw [diagonalPart, Finsupp.lsum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (if p.1 = p.2 then m.toLinear p.2 else 0) (c p) = _
  split_ifs <;> rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {σ : W →⋆ₙₐ[ℂ] (RegularHilbertL2 Γ H →L[ℂ] RegularHilbertL2 Γ H)}

/-- **The diagonal part is contractive**: suppose that a faithful representation σ takes the
monomials to the regular operators. Then the norm of Σ c(g, g) u(g) is at most the norm of Σ λ(h) ⊗
c(h, g) u(g). -/
theorem norm_diagonalPart_le (hσ : Function.Injective σ)
    (hm : ∀ g d F t, σ (m.toLinear g d) F t = π (α t⁻¹ d) (F (g⁻¹ * t))) (c : Γ × Γ →₀ D) :
    ‖m.diagonalPart c‖ ≤ minimalCStarTensorNorm G W (m.pairTensor c) := by
  rw [minimalNorm_eq_norm_tensorAction hσ, ← NonUnitalStarAlgHom.norm_map σ hσ]
  set T := tensorAction ((reducedRegularGroupSubalgebra Γ).subtype :
    G →⋆ₙₐ[ℂ] (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) σ (m.pairTensor c) with hTdef
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  refine le_of_tendsto (hasSum_norm_regularEval (σ (m.diagonalPart c) F))
    (Filter.Eventually.of_forall fun K ↦ ?_)
  let K' := c.support.biUnion fun p ↦ K.image fun x ↦ p.2⁻¹ * x
  let V : CrossedPointL2 Γ ⊗[ℂ] RegularHilbertL2 Γ H :=
    ∑ t ∈ K', (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) ⊗ₜ lp.single 2 t (F t)
  have hV (t : Γ) : tensorValue t V = if t ∈ K' then lp.single 2 t (F t) else 0 := by
    rw [map_sum]
    have h1 (x : Γ) : tensorValue t ((lp.single 2 x (1 : ℂ) : CrossedPointL2 Γ) ⊗ₜ[ℂ]
        (lp.single 2 x (F x) : RegularHilbertL2 Γ H)) =
        if x = t then lp.single 2 t (F t) else 0 := by
      rw [tensorValue_tmul]
      split_ifs with h
      · subst h
        rw [lp.single_apply_self, one_smul]
      · rw [lp.single_apply_ne _ _ _ (Ne.symm h), zero_smul]
    simp only [h1]
    exact Finset.sum_ite_eq' K' t _
  have hVnorm : ‖V‖ ^ 2 ≤ ‖F‖ ^ 2 := by
    refine hasSum_le (fun t ↦ ?_) (hasSum_norm_tensorValue V) (hasSum_norm_regularEval F)
    rw [hV]
    split_ifs
    · rw [lp.norm_single (by norm_num)]
      rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hval (x : Γ) (hx : x ∈ K) :
      (tensorValue x (T V) : RegularHilbertL2 Γ H) x = σ (m.diagonalPart c) F x := by
    have h1 (V : CrossedPointL2 Γ ⊗[ℂ] RegularHilbertL2 Γ H) :
        tensorValue x (T V) = ∑ p ∈ c.support,
          σ (m.toLinear p.2 (c p)) (tensorValue (p.1⁻¹ * x) V) := by
      rw [hTdef, pairTensor_apply, map_sum, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ tensorValue_tensorAction_tmul σ p.1 x _ V
    have h2 : σ (m.diagonalPart c) F = ∑ p ∈ c.support,
        if p.1 = p.2 then σ (m.toLinear p.2 (c p)) F else 0 := by
      rw [diagonalPart_apply, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs
      · rfl
      · rw [map_zero, zero_apply]
    rw [h1, h2]
    change regularEval x _ = regularEval x _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    change σ (m.toLinear p.2 (c p)) (tensorValue (p.1⁻¹ * x) V) x = regularEval x _
    rw [hm, hV]
    by_cases h : p.1 = p.2
    · have h3 : p.2⁻¹ * x ∈ K' := Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hx⟩
      rw [if_pos h, h, if_pos h3, lp.single_apply_self]
      exact (hm _ _ _ _).symm
    · have h4 : p.2⁻¹ * x ≠ p.1⁻¹ * x := fun h' ↦ h (inv_injective (mul_right_cancel h')).symm
      rw [if_neg h, map_zero]
      split_ifs
      · rw [lp.single_apply_ne _ _ _ h4, map_zero]
      · exact map_zero _
  calc ∑ x ∈ K, ‖regularEval x (σ (m.diagonalPart c) F)‖ ^ 2
      ≤ ∑ x ∈ K, ‖tensorValue x (T V)‖ ^ 2 := by
        refine Finset.sum_le_sum fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖σ (m.diagonalPart c) F x‖ ≤ _
        rw [← hval x hx]
        exact lp.norm_apply_le_norm two_ne_zero _ _
    _ ≤ ‖T V‖ ^ 2 := sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (hasSum_norm_tensorValue (T V))
    _ ≤ (‖T‖ * ‖V‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm V) 2
    _ ≤ (‖T‖ * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow]
        gcongr

end CovariantMonomials

end Papers.DixmierSpectra260926319v2.Certificate
