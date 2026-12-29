module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Toolkit.Foundations.Operator.IrreducibleDensity
public import Toolkit.Foundations.Operator.SchurLemma

/-!
# Intertwiners of representations of C\*-algebras

* Cyclic representations with the same vector functional are unitarily equivalent, by a unitary that
  carries one cyclic vector to the other. This is the uniqueness in the GNS theorem.
* The intertwiners of two irreducible representations are zero, or they are the multiples of one
  unitary. This is Schur's lemma.

See J. Dereziński and C. Gérard, *Mathematics of Quantization and Quantum Fields* (2013),
Theorems 6.36 and 6.29.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Toolkit.Foundations.Operator

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Uniqueness of cyclic representations**: if [two cyclic vectors](hyp:hξ,hη) of
[representations](hyp:π,ρ) have [the same vector functional](hyp:h), then [a unitary intertwiner
carries one to the other](goal). -/
theorem exists_unitary_of_cyclic (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    {ξ : H} {η : K} (hξ : Dense (Set.range fun a ↦ π a ξ)) (hη : Dense (Set.range fun a ↦ ρ a η))
    (h : ∀ a, ⟪ξ, π a ξ⟫_ℂ = ⟪η, ρ a η⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] K, U ξ = η ∧ ∀ a x, U (π a x) = ρ a (U x) := by
  classical
  let f : A →ₗ[ℂ] H :=
    { toFun := fun a ↦ π a ξ
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let g : A →ₗ[ℂ] K :=
    { toFun := fun a ↦ ρ a η
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hip (a b : A) : ⟪f a, f b⟫_ℂ = ⟪g a, g b⟫_ℂ := by
    simpa only [f, g, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      using h (star a * b)
  have hn (a : A) : ‖f a‖ = ‖g a‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hip]
  have hk : f.ker = g.ker := by
    ext a
    simp only [LinearMap.mem_ker]
    exact (norm_eq_zero.symm.trans ((hn a).congr_left)).trans norm_eq_zero
  let e : f.range ≃ₗ[ℂ] g.range :=
    f.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans g.quotKerEquivRange)
  have he (a : A) : (e ⟨f a, LinearMap.mem_range_self f a⟩ : K) = g a := by
    simp [e, LinearMap.quotKerEquivRange_symm_apply_image,
      LinearMap.quotKerEquivRange_apply_mk]
  have hd₁ : DenseRange f.range.subtype := by
    have h1 : Dense (f.range : Set H) := hξ
    exact h1.denseRange_val
  have hd₂ : DenseRange g.range.subtype := by
    have h1 : Dense (g.range : Set K) := hη
    exact h1.denseRange_val
  have hen : ∀ x : f.range, ‖g.range.subtype (e x)‖ = ‖f.range.subtype x‖ := by
    rintro ⟨x, a, rfl⟩
    exact (he a ▸ hn a).symm
  let U := e.extendOfIsometry f.range.subtype g.range.subtype hd₁ hd₂ hen
  have hU (a : A) : U (f a) = g a := by
    change U (f.range.subtype ⟨f a, LinearMap.mem_range_self f a⟩) = g a
    rw [LinearEquiv.extendOfIsometry_eq]
    exact he a
  have hint (a : A) (x : H) : U (π a x) = ρ a (U x) := by
    have h1 : (fun x ↦ U (π a x)) = fun x ↦ ρ a (U x) := by
      refine Continuous.ext_on hξ (by fun_prop) (by fun_prop) ?_
      rintro _ ⟨b, rfl⟩
      have h2 : π a (f b) = f (a * b) := by simp [f]
      change U (π a (f b)) = ρ a (U (f b))
      rw [h2, hU, hU]
      simp [g]
    exact congrFun h1 x
  have horth (a : A) : ⟪U ξ - η, ρ a η⟫_ℂ = 0 := by
    have h3 : ⟪U ξ, ρ a η⟫_ℂ = ⟪ξ, π a ξ⟫_ℂ := by
      have h4 : ρ a η = U (π a ξ) := (hU a).symm
      rw [h4, LinearIsometryEquiv.inner_map_map]
    rw [inner_sub_left, h3, h a, sub_self]
  refine ⟨U, ?_, hint⟩
  rw [← sub_eq_zero]
  have hz : ∀ y : K, ⟪U ξ - η, y⟫_ℂ = 0 := by
    have h1 : (fun y : K ↦ ⟪U ξ - η, y⟫_ℂ) = fun _ ↦ 0 := by
      refine Continuous.ext_on hη (by fun_prop) continuous_const ?_
      rintro _ ⟨a, rfl⟩
      exact horth a
    exact congrFun h1
  exact inner_self_eq_zero.mp (hz _)

/-- [An operator T](hyp:T) between the spaces of [two representations](hyp:π,ρ) [intertwines
them](goal). -/
def Intertwines (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (T : H →L[ℂ] K) : Prop :=
  ∀ a x, T (π a x) = ρ a (T x)

/-- [The adjoint of an intertwiner](hyp:hT) [intertwines in the opposite direction](goal). -/
lemma Intertwines.adjoint {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)} {T : H →L[ℂ] K}
    (hT : Intertwines π ρ T) : Intertwines ρ π (ContinuousLinearMap.adjoint T) := by
  intro a y
  refine ext_inner_right ℂ fun x ↦ ?_
  have h1 := hT (star a) x
  rw [map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint] at h1
  rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right (ρ a), ← h1,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right (π a)]

/-- For [an irreducible representation](hyp:hπ) and [an operator that intertwines it with
itself](hyp:hT), [the operator is a scalar](goal). -/
lemma IsIrreducibleAction.exists_eq_smul_one {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hπ : IsIrreducibleAction π)
    {T : H →L[ℂ] H} (hT : Intertwines π π T) : ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  have := hπ.nontrivial
  exact exists_eq_smul_one_of_commute π hπ.2 (fun a ↦ ⟨star a, (map_star π a).symm⟩) T
    fun a ↦ ContinuousLinearMap.ext fun x ↦ hT a x

/-- **Schur's lemma**: if [two irreducible representations](hyp:hπ,hρ) have [a nonzero
intertwiner](hyp:hT,h0), then [the intertwiners are the multiples of one unitary](goal). -/
theorem IsIrreducibleAction.exists_unitary_intertwiner {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    {ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hπ : IsIrreducibleAction π) (hρ : IsIrreducibleAction ρ)
    {T : H →L[ℂ] K} (hT : Intertwines π ρ T) (h0 : T ≠ 0) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ R : H →L[ℂ] K, Intertwines π ρ R ↔
      ∃ c : ℂ, R = c • (U.toContinuousLinearEquiv : H →L[ℂ] K) := by
  let S := ContinuousLinearMap.adjoint T
  have hS : Intertwines ρ π S := hT.adjoint
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (T := S.comp T) fun a x ↦ by
    simp only [ContinuousLinearMap.comp_apply, hT a, hS a]
  obtain ⟨d, hd⟩ := hρ.exists_eq_smul_one (T := T.comp S) fun a x ↦ by
    simp only [ContinuousLinearMap.comp_apply, hT a, hS a]
  have hc' (x : H) : S (T x) = c • x := by simpa using congrArg (fun R : H →L[ℂ] H ↦ R x) hc
  have hd' (y : K) : T (S y) = d • y := by simpa using congrArg (fun R : K →L[ℂ] K ↦ R y) hd
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (ContinuousLinearMap.ext h)
  have hnorm (x : H) : ((‖T x‖ ^ 2 : ℝ) : ℂ) = c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪x, S (T x)⟫_ℂ = ⟪T x, T x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T x (T x)
    rw [hc', inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    push_cast
    exact h1.symm
  have hx₀' : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀ (map_zero T)
  have hcr : c = ((‖T x₀‖ ^ 2 / ‖x₀‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ((‖x₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀')
    rw [Complex.ofReal_div, eq_div_iff h1, ← hnorm]
  let r : ℝ := ‖T x₀‖ / ‖x₀‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hx₀) (norm_pos_iff.mpr hx₀')
  have hcr' : c = ((r ^ 2 : ℝ) : ℂ) := by rw [hcr, div_pow]
  have hTn (x : H) : ‖T x‖ = r * ‖x‖ := by
    have h1 := hnorm x
    rw [hcr'] at h1
    have h2 : ‖T x‖ ^ 2 = (r * ‖x‖) ^ 2 := by rw [mul_pow]; exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 := hd' (T x₀)
    rw [hc', map_smul, zero_smul, hcr'] at h1
    exact (smul_ne_zero (by exact_mod_cast (pow_pos hr 2).ne') hx₀) h1
  have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let U₀ : H →ₗᵢ[ℂ] K :=
    { toLinearMap := (((r : ℝ) : ℂ)⁻¹ • T : H →L[ℂ] K).toLinearMap
      norm_map' := fun x ↦ by
        change ‖((r : ℝ) : ℂ)⁻¹ • T x‖ = ‖x‖
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hTn,
          inv_mul_cancel_left₀ hr.ne'] }
  have hU₀ (x : H) : U₀ x = ((r : ℝ) : ℂ)⁻¹ • T x := rfl
  let U : H ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective U₀ fun y ↦
    ⟨(((r : ℝ) : ℂ) * d⁻¹) • S y, by
      rw [hU₀, map_smul, hd', smul_smul, smul_smul]
      rw [show ((r : ℝ) : ℂ)⁻¹ * (((r : ℝ) : ℂ) * d⁻¹) * d = 1 by field_simp, one_smul]⟩
  have hU (x : H) : U x = ((r : ℝ) : ℂ)⁻¹ • T x := rfl
  have hUint (a : A) (x : H) : U (π a x) = ρ a (U x) := by rw [hU, hU, hT a, map_smul]
  refine ⟨U, fun R ↦ ⟨fun hR ↦ ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := hπ.exists_eq_smul_one
      (T := (U.symm.toContinuousLinearEquiv : K →L[ℂ] H).comp R) fun a x ↦ by
        change U.symm (R (π a x)) = π a (U.symm (R x))
        rw [hR a, LinearIsometryEquiv.symm_apply_eq, hUint, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨e, ContinuousLinearMap.ext fun x ↦ ?_⟩
    have h1 : U.symm (R x) = e • x := by
      simpa using congrArg (fun R : H →L[ℂ] H ↦ R x) he
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul] at h1
    exact h1
  · rintro ⟨e, rfl⟩ a x
    change e • U (π a x) = ρ a (e • U x)
    rw [hUint, map_smul]

end Toolkit.Foundations.Operator
