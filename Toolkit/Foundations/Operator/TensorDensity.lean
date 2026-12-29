module

public import Toolkit.Foundations.Operator.CStarCrossNorm

/-!
# Dense subspaces of tensor products

If S and T are dense subspaces of two C*-algebras, then the algebraic tensor product of S and T is
dense in the tensor product of the algebras for each C*-seminorm, and for each seminorm which is
bounded on the elementary tensors by a multiple of the product of the norms. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped CStarAlgebra TensorProduct

variable {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- For [a seminorm on A ⊗ D](hyp:p) which is [bounded on the elementary tensors by a multiple of
the product of the norms](hyp:hp) and [dense subspaces S of A and T of D](hyp:hS,hT), [the tensors
of elements of S and T span a dense subspace of A ⊗ D](goal). -/
theorem exists_mem_map₂_sub_lt_of_bounded {p : AddGroupSeminorm (A ⊗[ℂ] D)} {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ a d, p (a ⊗ₜ d) ≤ C * (‖a‖ * ‖d‖)) {S : Submodule ℂ A} {T : Submodule ℂ D}
    (hS : Dense (S : Set A)) (hT : Dense (T : Set D)) (w : A ⊗[ℂ] D) : ∀ {ε : ℝ}, 0 < ε →
      ∃ w' ∈ Submodule.map₂ (TensorProduct.mk ℂ A D) S T, p (w - w') < ε := by
  induction w with
  | zero => exact fun hε ↦ ⟨0, zero_mem _, by rwa [sub_zero, map_zero]⟩
  | add x y hx hy =>
    intro ε hε
    obtain ⟨x', hx', h1⟩ := hx (half_pos hε)
    obtain ⟨y', hy', h2⟩ := hy (half_pos hε)
    refine ⟨x' + y', add_mem hx' hy', ?_⟩
    rw [add_sub_add_comm]
    exact (map_add_le_add p _ _).trans_lt (by linarith)
  | tmul a d =>
    intro ε hε
    have hM : 0 < (C + 1) * (‖a‖ + ‖d‖ + 1) := by positivity
    have hδ : 0 < min 1 (ε / ((C + 1) * (‖a‖ + ‖d‖ + 1))) := lt_min one_pos (div_pos hε hM)
    obtain ⟨s, hs, h1⟩ := Metric.mem_closure_iff.mp (hS a) _ hδ
    obtain ⟨t, ht, h2⟩ := Metric.mem_closure_iff.mp (hT d) _ hδ
    rw [dist_eq_norm] at h1 h2
    refine ⟨s ⊗ₜ t, Submodule.apply_mem_map₂ _ hs ht, ?_⟩
    have h3 : a ⊗ₜ[ℂ] d - s ⊗ₜ t = (a - s) ⊗ₜ d + s ⊗ₜ (d - t) := by
      rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    have h4 : ‖s‖ ≤ ‖a‖ + 1 := by
      have h5 : ‖s‖ ≤ ‖a‖ + ‖a - s‖ := by
        rw [norm_sub_rev]
        exact norm_le_norm_add_norm_sub' s a |>.trans (by rw [norm_sub_rev])
      linarith [h1.trans_le (min_le_left _ _)]
    have h5 := h1.trans_le (min_le_right _ _)
    have h6 := h2.trans_le (min_le_right _ _)
    rw [h3]
    calc p ((a - s) ⊗ₜ d + s ⊗ₜ (d - t)) ≤ C * (‖a - s‖ * ‖d‖) + C * (‖s‖ * ‖d - t‖) :=
          (map_add_le_add p _ _).trans (add_le_add (hp _ _) (hp _ _))
      _ ≤ (C + 1) * (‖a - s‖ * ‖d‖ + (‖a‖ + 1) * ‖d - t‖) := by
          rw [← mul_add]
          gcongr
          linarith
      _ < (C + 1) * (ε / ((C + 1) * (‖a‖ + ‖d‖ + 1)) * ‖d‖ +
            (‖a‖ + 1) * (ε / ((C + 1) * (‖a‖ + ‖d‖ + 1)))) := by
          gcongr ?_ * ?_
          refine add_lt_add_of_le_of_lt ?_ ?_
          · gcongr
          · gcongr
      _ = ε := by
          field_simp
          ring

/-- For [a C*-seminorm on A ⊗ D](hyp:hp) and [dense subspaces S of A and T of D](hyp:hS,hT), [the
tensors of elements of S and T span a dense subspace of A ⊗ D](goal). -/
theorem exists_mem_map₂_sub_lt {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    {S : Submodule ℂ A} {T : Submodule ℂ D} (hS : Dense (S : Set A)) (hT : Dense (T : Set D))
    (w : A ⊗[ℂ] D) : ∀ {ε : ℝ}, 0 < ε →
      ∃ w' ∈ Submodule.map₂ (TensorProduct.mk ℂ A D) S T, p (w - w') < ε := by
  let q : AddGroupSeminorm (A ⊗[ℂ] D) :=
    { toFun := p
      map_zero' := map_zero p
      add_le' := map_add_le_add p
      neg' := map_neg_eq_map p }
  exact fun {_} hε ↦ exists_mem_map₂_sub_lt_of_bounded (p := q) zero_le_one
    (fun a d ↦ (hp.tmul_le a d).trans_eq (one_mul _).symm) hS hT w hε

end Toolkit.Foundations.Operator.Nuclearity
