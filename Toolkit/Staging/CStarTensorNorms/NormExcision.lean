module

public import Toolkit.Foundations.Operator.PureStateExcision
public import Toolkit.Foundations.Operator.CStarCrossNorm
public import Toolkit.Foundations.Operator.SpatialTensorNorm
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.NormAttainingState

/-!
# Excision in norm and C*-norms on tensor products

The excision of vector functionals of irreducible representations is put in the form of Akemann,
Anderson and Pedersen: there is a self-adjoint element e of norm one such that e x e is close to
φ(x) e² in norm, for x in a given finite set. Together with the cross-norm property, this shows that
the product of two such functionals is bounded for each C*-norm on the tensor product. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed
open scoped TensorProduct InnerProductSpace

universe u v w x

/-- [An operator whose numerical radius is at most C](hyp:h) [has norm at most 2C](goal). -/
lemma opNorm_le_two_mul_of_inner_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) {C : ℝ} (hC : 0 ≤ C) (h : ∀ η, ‖⟪T η, η⟫_ℂ‖ ≤ C * ‖η‖ ^ 2) : ‖T‖ ≤ 2 * C := by
  -- The sesquilinear form.
  have h1 (x y : K) : ‖⟪T y, x⟫_ℂ‖ ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h2 := inner_map_polarization (T : K →ₗ[ℂ] K) x y
    have h3 : ‖⟪T y, x⟫_ℂ‖ * 4 ≤ C * (4 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      have h4 : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      have h5 := parallelogram_law_with_norm ℂ x y
      have h6 := parallelogram_law_with_norm ℂ x (Complex.I • y)
      rw [h4] at h6
      have h7 : ⟪T y, x⟫_ℂ * 4 = ⟪T (x + y), x + y⟫_ℂ - ⟪T (x - y), x - y⟫_ℂ +
          Complex.I * ⟪T (x + Complex.I • y), x + Complex.I • y⟫_ℂ -
          Complex.I * ⟪T (x - Complex.I • y), x - Complex.I • y⟫_ℂ := by
        rw [eq_div_iff (by norm_num)] at h2
        exact h2
      have h8 : ‖⟪T y, x⟫_ℂ‖ * 4 = ‖⟪T y, x⟫_ℂ * 4‖ := by
        rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      rw [h8, h7]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
        ((add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_))
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
      have h9 := h (x + y)
      have h10 := h (x - y)
      have h11 := h (x + Complex.I • y)
      have h12 := h (x - Complex.I • y)
      calc _ ≤ C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 + C * ‖x + Complex.I • y‖ ^ 2 +
            C * ‖x - Complex.I • y‖ ^ 2 := by gcongr
        _ = C * (4 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by linear_combination C * h5 + C * h6
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  by_cases h0 : T η = 0
  · rw [h0, norm_zero]
    positivity
  by_cases hη : η = 0
  · exact absurd (by rw [hη, map_zero]) h0
  have hT : 0 < ‖T η‖ := norm_pos_iff.mpr h0
  have hη0 : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have h2 := h1 (((‖η‖ / ‖T η‖ : ℝ) : ℂ) • T η) η
  have h3 : ‖((‖η‖ / ‖T η‖ : ℝ) : ℂ) • T η‖ = ‖η‖ := by
    rw [norm_smul, Complex.norm_real, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hT.ne']
  rw [h3, inner_smul_right, norm_mul, Complex.norm_real, inner_self_eq_norm_sq_to_K, norm_div,
    norm_norm, norm_norm, norm_pow] at h2
  have h4 : ‖((‖T η‖ : ℝ) : ℂ)‖ = ‖T η‖ := by rw [Complex.norm_real, norm_norm]
  have h5 : ‖η‖ / ‖T η‖ * ‖T η‖ ^ 2 = ‖η‖ * ‖T η‖ := by field_simp
  have h6 : ‖η‖ * ‖T η‖ ≤ ‖η‖ * (2 * C * ‖η‖) := by
    rw [← h5]
    refine (le_of_eq ?_).trans (h2.trans_eq (by ring))
    congr 2
    exact h4.symm
  exact le_of_mul_le_mul_left h6 hη0

/-- **Excision in norm**: for [a unit vector ξ of an irreducible representation ρ](hyp:hρ,hξ) and
[a finite set F](hyp:F), there is [a self-adjoint element e of norm one such that e x e is within ε
of φ(x) e² for x in F](goal), where φ(x) = ⟨ξ, ρ(x)ξ⟩. -/
theorem exists_norm_excision {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : IsIrreducibleAction ρ) {ξ : H} (hξ : ‖ξ‖ = 1) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : A, ‖e‖ = 1 ∧ IsSelfAdjoint e ∧
      ∀ x ∈ F, ‖e * x * e - ⟪ξ, ρ x ξ⟫_ℂ • (e * e)‖ ≤ ε := by
  obtain ⟨b, hb, hF⟩ := hρ.exists_excision.{u, v, u} hξ F (half_pos hε)
  have hc : ‖star b * b‖ ≠ 0 := fun h ↦ hb (by rw [norm_eq_zero.mp h, map_zero])
  have hc0 : 0 < ‖star b * b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
  let e : A := ((‖star b * b‖⁻¹ : ℝ) : ℂ) • (star b * b)
  have he1 : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hc]
  have he : IsSelfAdjoint e := by
    rw [IsSelfAdjoint, star_smul, (IsSelfAdjoint.star_mul_self b).star_eq, Complex.star_def,
      Complex.conj_ofReal]
  refine ⟨e, he1, he, fun x hx ↦ ?_⟩
  let T : A := e * x * e - ⟪ξ, ρ x ξ⟫_ℂ • (e * e)
  change ‖T‖ ≤ ε
  obtain ⟨f, hf, hfT⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm T
  obtain ⟨σ, v, hv, hvf, -⟩ := exists_cyclicRepresentation_of_quasiState f hf
  have hv1 : ‖v‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg v), hv]
    exact hf.2
  -- The numerical radius of the image of T.
  have hrad (η : σ.H) : ‖⟪σ.hom T η, η⟫_ℂ‖ ≤ ε / 2 * ‖η‖ ^ 2 := by
    let w : σ.H := σ.hom e η
    have hself (y : A) (ζ : σ.H) : ⟪σ.hom (e * y) η, ζ⟫_ℂ = ⟪σ.hom y η, σ.hom e ζ⟫_ℂ := by
      rw [map_mul, mul_apply_eq_comp]
      conv_lhs => rw [← he.star_eq, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪σ.hom T η, η⟫_ℂ = ⟪σ.hom x w, w⟫_ℂ - (starRingEnd ℂ) ⟪ξ, ρ x ξ⟫_ℂ * ⟪w, w⟫_ℂ := by
      have h2 : σ.hom T η = σ.hom (e * (x * e)) η - ⟪ξ, ρ x ξ⟫_ℂ • σ.hom (e * e) η := by
        change σ.hom (e * x * e - ⟪ξ, ρ x ξ⟫_ℂ • (e * e)) η = _
        rw [map_sub, map_smul, sub_apply, smul_apply, mul_assoc]
      rw [h2, inner_sub_left, inner_smul_left, hself, hself, map_mul, mul_apply_eq_comp]
    have hw1 : ‖w‖ ≤ ‖η‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le σ.hom e)
        (norm_nonneg η)).trans ?_
      rw [he1, one_mul]
    by_cases hw : w = 0
    · rw [h1, hw, map_zero, inner_zero_left, mul_zero, sub_zero, norm_zero]
      positivity
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v' : σ.H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv' : ‖v'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    have hmem : v' ∈ (LinearMap.range (σ.hom (star b * b)).toLinearMap).topologicalClosure := by
      refine Submodule.le_topologicalClosure _ (Submodule.smul_mem _ _ ?_)
      refine ⟨((‖star b * b‖⁻¹ : ℝ) : ℂ) • η, ?_⟩
      change σ.hom (star b * b) (((‖star b * b‖⁻¹ : ℝ) : ℂ) • η) =
        σ.hom (((‖star b * b‖⁻¹ : ℝ) : ℂ) • (star b * b)) η
      rw [map_smul, map_smul, smul_apply]
    have h2 := (hF σ.H σ.hom v' hv' hmem x hx).le
    have h3 : ⟪v', σ.hom x v'⟫_ℂ = ((‖w‖ ^ 2)⁻¹ : ℝ) * ⟪w, σ.hom x w⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, sq, mul_inv]
    have h4 : ‖⟪σ.hom T η, η⟫_ℂ‖ =
        ‖w‖ ^ 2 * ‖⟪ξ, ρ x ξ⟫_ℂ - ⟪v', σ.hom x v'⟫_ℂ‖ := by
      have h5 : ⟪σ.hom T η, η⟫_ℂ = -(starRingEnd ℂ) (((‖w‖ ^ 2 : ℝ) : ℂ) *
          (⟪ξ, ρ x ξ⟫_ℂ - ⟪v', σ.hom x v'⟫_ℂ)) := by
        rw [h1, h3, mul_sub, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (pow_pos hw0 2).ne', Complex.ofReal_one, one_mul, map_sub,
          map_mul, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          ← inner_conj_symm (σ.hom x w) w, neg_sub, mul_comm (starRingEnd ℂ _),
          Complex.ofReal_pow]
        rfl
      rw [h5, norm_neg, RCLike.norm_conj, norm_mul, Complex.norm_real, norm_pow, norm_norm]
    rw [h4]
    calc ‖w‖ ^ 2 * ‖⟪ξ, ρ x ξ⟫_ℂ - ⟪v', σ.hom x v'⟫_ℂ‖ ≤ ‖η‖ ^ 2 * (ε / 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1 2) h2 (norm_nonneg _) (by positivity)
      _ = ε / 2 * ‖η‖ ^ 2 := mul_comm _ _
  have h1 : ‖σ.hom T‖ ≤ ε :=
    (opNorm_le_two_mul_of_inner_le _ (half_pos hε).le hrad).trans_eq (by ring)
  have h2 : ‖T‖ ^ 2 = ‖σ.hom T v‖ ^ 2 := by
    have h3 : ((‖T‖ ^ 2 : ℝ) : ℂ) = ((‖σ.hom T v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← hfT, ← hvf, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ _).symm
    exact_mod_cast h3
  have h3 : ‖T‖ = ‖σ.hom T v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  rw [h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  calc ‖σ.hom T‖ * ‖v‖ ≤ ε * 1 := mul_le_mul h1 hv1 (norm_nonneg _) hε.le
    _ = ε := mul_one ε

end Toolkit.Foundations.Operator.Nuclearity
