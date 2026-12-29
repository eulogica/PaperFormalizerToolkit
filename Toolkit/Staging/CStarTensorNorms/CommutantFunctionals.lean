module

public import Toolkit.Staging.CStarTensorNorms.PositiveFunctional
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Functionals and the commutant of a cyclic representation

Let π be the cyclic representation of a quasi-state ω, with cyclic vector ξ. A quasi-state f which
is at most a multiple of ω has the form f(a) = ⟨ξ, y π(a) ξ⟩ for an operator y in the commutant of
π(A). Consequently, finitely many continuous functionals on a C*-algebra have this form for one
cyclic representation. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u w x

variable {A : Type u} [NonUnitalCStarAlgebra A]

section Dominated

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [The squared norm of π(a)ξ](goal) as a value of the vector functional of ξ. -/
lemma inner_star_mul_self (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    ⟪ξ, π (star a * a) ξ⟫_ℂ = ((‖π a ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

/-- **Functionals dominated by a vector functional**: let [ξ be a cyclic vector of a representation
π](hyp:hd), and let [f be a quasi-state](hyp:hf) [dominated by a multiple of the vector functional
of ξ](hyp:hC). Then [there is an operator y in the commutant with f(a) = ⟨ξ, y π(a) ξ⟩](goal). -/
theorem exists_commutant_of_dominated {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ξ : H}
    (hd : DenseRange fun a ↦ π a ξ) {f : WeakDual ℂ A} (hf : f ∈ quasiStateSpace A) {C : ℝ}
    (hC : ∀ a, (f (star a * a)).re ≤ C * ‖π a ξ‖ ^ 2) :
    ∃ y : H →L[ℂ] H, (∀ a, y * π a = π a * y) ∧ ∀ a, ⟪ξ, y (π a ξ)⟫_ℂ = f a := by
  obtain ⟨ρ, η, -, hη, hρd⟩ := exists_cyclicRepresentation_of_quasiState f hf
  let e : A →ₗ[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp (π : A →ₗ[ℂ] (H →L[ℂ] H))
  let e' : A →ₗ[ℂ] ρ.H :=
    (ContinuousLinearMap.apply ℂ ρ.H η).toLinearMap.comp (ρ.hom : A →ₗ[ℂ] (ρ.H →L[ℂ] ρ.H))
  have hbound : ∃ C, ∀ a, ‖e' a‖ ≤ C * ‖e a‖ := by
    refine ⟨√(max C 0), fun a ↦ ?_⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]
    have h1 : ‖e' a‖ ^ 2 = (f (star a * a)).re := by
      rw [← hη, inner_star_mul_self, Complex.ofReal_re]
      rfl
    rw [h1]
    exact (hC a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  -- The intertwiner.
  let V : H →L[ℂ] ρ.H := e'.extendOfNorm e
  have hV (a : A) : V (π a ξ) = ρ.hom a η :=
    LinearMap.extendOfNorm_eq (f := e') (e := e) hd hbound a
  have h1 (a : A) (v : H) : V (π a v) = ρ.hom a (V v) := by
    refine DenseRange.induction_on (p := fun v ↦ V (π a v) = ρ.hom a (V v)) hd v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
    change V (π a (π b ξ)) = ρ.hom a (V (π b ξ))
    rw [hV, ← mul_apply_eq_comp, ← map_mul, hV, map_mul, mul_apply_eq_comp]
  -- V maps ξ to η.
  have h2 : V ξ = η := by
    rw [← sub_eq_zero]
    refine Dense.eq_zero_of_inner_right (𝕜 := ℂ) hρd fun v hv ↦ ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, rfl⟩
      change ⟪ρ.hom a η, V ξ - η⟫_ℂ = 0
      have h3 : ρ.hom (star a) (V ξ - η) = 0 := by rw [map_sub, ← h1, hV, sub_self]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, h3, inner_zero_right]
    · exact inner_zero_left _
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [inner_smul_left, hx, mul_zero]
  refine ⟨(ContinuousLinearMap.adjoint V).comp V, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun w ↦ ?_
    change ⟪ContinuousLinearMap.adjoint V (V (π a v)), w⟫_ℂ =
      ⟪π a (ContinuousLinearMap.adjoint V (V v)), w⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, h1, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_right (π a), ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_star,
      ContinuousLinearMap.adjoint_inner_left, h1]
  · change ⟪ξ, ContinuousLinearMap.adjoint V (V (π a ξ))⟫_ℂ = f a
    rw [ContinuousLinearMap.adjoint_inner_right, h2, hV, hη]

end Dominated

/-- **Finitely many functionals in one representation**: for [finitely many continuous functionals
on a C*-algebra](hyp:g) [there are a representation π with a cyclic vector ξ and operators y_i in
the commutant of π(A) with g_i(a) = ⟨ξ, y_i π(a) ξ⟩](goal). -/
theorem exists_cyclic_commutant {ι : Type x} [Fintype ι] (g : ι → WeakDual ℂ A) :
    ∃ (π : HilbertRepresentation A) (ξ : π.H) (y : ι → (π.H →L[ℂ] π.H)),
      (DenseRange fun a ↦ π.hom a ξ) ∧ (∀ i a, y i * π.hom a = π.hom a * y i) ∧
        ∀ i a, ⟪ξ, y i (π.hom a ξ)⟫_ℂ = g i a := by
  classical
  -- Finitely many quasi-states.
  choose T hT hgT using fun i ↦
    Submodule.mem_span_finite_of_mem_span (mem_span_quasiStateSpace (g i))
  let U : Finset (WeakDual ℂ A) := Finset.univ.biUnion T
  have hU {f : WeakDual ℂ A} (hf : f ∈ U) : f ∈ quasiStateSpace A := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hf
    exact hT i hi
  have hgU (i : ι) : g i ∈ Submodule.span ℂ (U : Set (WeakDual ℂ A)) :=
    Submodule.span_mono (fun f hf ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hf⟩) (hgT i)
  -- A quasi-state which dominates them.
  let c : ℝ := (U.card : ℝ) + 1
  have hc : 0 < c := by positivity
  let ω : WeakDual ℂ A := ((c⁻¹ : ℝ) : ℂ) • ∑ f ∈ U, f
  have hω (a : A) : ω a = ((c⁻¹ : ℝ) : ℂ) * ∑ f ∈ U, f a := by
    change ((c⁻¹ : ℝ) : ℂ) • (∑ f ∈ U, f) a = _
    rw [smul_eq_mul]
    congr 1
    exact map_sum (WeakBilin.eval (topDualPairing ℂ A) a) (fun f ↦ f) U
  have hωre (a : A) : (ω (star a * a)).re = c⁻¹ * ∑ f ∈ U, (f (star a * a)).re := by
    rw [hω, Complex.re_ofReal_mul, Complex.re_sum]
  have hωm : ω ∈ quasiStateSpace A := by
    refine ⟨fun a ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hωre]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f hf ↦ ((hU hf).1 a).1)
    · rw [hω, Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_eq_zero fun f hf ↦ ((hU hf).1 a).2,
        mul_zero]
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      change ‖ω a‖ ≤ _
      rw [hω, norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hc.le, one_mul,
        inv_mul_le_iff₀ hc]
      refine (norm_sum_le_of_le U fun f hf ↦ norm_quasiState_apply_le f (hU hf) a).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by simp only [c]; linarith) (norm_nonneg a)
  obtain ⟨π, ξ, -, hπ, hd⟩ := exists_cyclicRepresentation_of_quasiState ω hωm
  have hdense : DenseRange fun a ↦ π.hom a ξ := by
    let e : A →ₗ[ℂ] π.H :=
      (ContinuousLinearMap.apply ℂ π.H ξ).toLinearMap.comp (π.hom : A →ₗ[ℂ] (π.H →L[ℂ] π.H))
    have h1 : Submodule.span ℂ (Set.range fun a : A ↦ π.hom a ξ) = LinearMap.range e :=
      Submodule.span_eq (LinearMap.range e)
    rw [h1] at hd
    exact hd
  -- The functionals with an operator in the commutant form a subspace.
  have h1 (i : ι) : ∃ y : π.H →L[ℂ] π.H, (∀ a, y * π.hom a = π.hom a * y) ∧
      ∀ a, ⟪ξ, y (π.hom a ξ)⟫_ℂ = g i a := by
    refine Submodule.span_induction (p := fun g _ ↦ ∃ y : π.H →L[ℂ] π.H,
      (∀ a, y * π.hom a = π.hom a * y) ∧ ∀ a, ⟪ξ, y (π.hom a ξ)⟫_ℂ = g a) ?_ ?_ ?_ ?_ (hgU i)
    · intro f hf
      refine exists_commutant_of_dominated hdense (hU hf) (C := c) fun a ↦ ?_
      have h2 : ‖π.hom a ξ‖ ^ 2 = (ω (star a * a)).re := by
        rw [← hπ, inner_star_mul_self, Complex.ofReal_re]
      rw [h2, hωre, mul_inv_cancel_left₀ hc.ne']
      exact Finset.single_le_sum (f := fun f : WeakDual ℂ A ↦ (f (star a * a)).re)
        (fun f hf ↦ ((hU hf).1 a).1) hf
    · refine ⟨0, fun a ↦ by rw [zero_mul, mul_zero], fun a ↦ ?_⟩
      rw [zero_apply, inner_zero_right]
      rfl
    · rintro f f' - - ⟨y, hy, hyf⟩ ⟨y', hy', hyf'⟩
      refine ⟨y + y', fun a ↦ by rw [add_mul, mul_add, hy, hy'], fun a ↦ ?_⟩
      rw [add_apply, inner_add_right, hyf, hyf']
      rfl
    · rintro r f - ⟨y, hy, hyf⟩
      refine ⟨r • y, fun a ↦ by rw [smul_mul_assoc, mul_smul_comm, hy], fun a ↦ ?_⟩
      rw [smul_apply, inner_smul_right, hyf]
      rfl
  choose y hy hyg using h1
  exact ⟨π, ξ, y, hdense, hy, hyg⟩

end Toolkit.Foundations.Operator.Nuclearity
