module

public import Papers.PedersenFellMooreRanks.Helpers.VectorFunctionalApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Approximate unitary equivalence near a finite-dimensional representation

Let τ be a representation of a C*-algebra A onto the operators of a space of finite dimension n,
and let (ρᵢ) be a family of representations whose joint kernel is contained in the kernel of τ.
Suppose that the ρᵢ that do not annihilate a given element, not annihilated by τ either, have
dimension at most n. Then for every finite subset X of A and every ε > 0 there is an element a of A
with τ(a) ≠ 0 such that each ρᵢ that does not annihilate a is unitarily equivalent to τ up to an
error ε on X. So the irreducible representations of a fixed finite dimension depend continuously on
the point of the dual.

The proof uses two elementary facts. An inequality between sums of squares ‖ρᵢ(b)v‖² that holds in
all ρᵢ holds in τ as well. An operator T between spaces of finite dimension for which T*T is close
to the identity is close to a unitary operator.
-/

@[expose] public section

universe u v w x

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace ComplexOrder CStarAlgebra

section SumsOfSquares

variable {A : Type u} [NonUnitalCStarAlgebra A] {I : Type w} {K : I → Type v}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
  {ρ : ∀ i, A →⋆ₙₐ[ℂ] (K i →L[ℂ] K i)} {L : Type x} [NormedAddCommGroup L]
  [InnerProductSpace ℂ L] [CompleteSpace L] {τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)}

/-- [For a representation τ](hyp:τ), [‖τ(b)v‖² is the real part of ⟨v, τ(b*b)v⟩](goal). -/
lemma re_inner_star_mul_self (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)) (b : A) (v : L) :
    (⟪v, τ (star b * b) v⟫_ℂ).re = ‖τ b v‖ ^ 2 := by
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- [For a representation τ](hyp:τ) and finite families b and c, [the real part of
⟨v, τ(∑ⱼ bⱼ*bⱼ - ∑ₖ cₖ*cₖ)v⟩ is the difference of the sums of the ‖τ(bⱼ)v‖² and of the
‖τ(cₖ)v‖²](goal). -/
lemma re_inner_sum_star_mul_self_sub (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (b : ι → A) (c : κ → A) (v : L) :
    (⟪v, τ (∑ j, star (b j) * b j - ∑ k, star (c k) * c k) v⟫_ℂ).re =
      ∑ j, ‖τ (b j) v‖ ^ 2 - ∑ k, ‖τ (c k) v‖ ^ 2 := by
  simp only [map_sub, map_sum, sub_apply, sum_apply, inner_sub_right, inner_sum, Complex.sub_re,
    Complex.re_sum, re_inner_star_mul_self]

/-- [If the kernel of τ contains the joint kernel of the ρᵢ with a property p](hyp:hker), then [an
inequality between sums of squares of norms that holds in each of these ρᵢ](hyp:h) [holds in
τ](goal). -/
theorem sum_norm_sq_le_of_kernel {p : I → Prop} (hker : ∀ a, (∀ i, p i → ρ i a = 0) → τ a = 0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : ι → A) (c : κ → A)
    (h : ∀ i, p i → ∀ v : K i, ∑ j, ‖ρ i (b j) v‖ ^ 2 ≤ ∑ k, ‖ρ i (c k) v‖ ^ 2) (v : L) :
    ∑ j, ‖τ (b j) v‖ ^ 2 ≤ ∑ k, ‖τ (c k) v‖ ^ 2 := by
  let a : A := ∑ j, star (b j) * b j - ∑ k, star (c k) * c k
  have ha : IsSelfAdjoint a := by
    refine IsSelfAdjoint.sub ?_ ?_ <;>
    exact isSelfAdjoint_sum _ fun j _ ↦ IsSelfAdjoint.star_mul_self _
  have h1 := (map_cutoff_eq_zero_iff τ ha le_rfl).mp (hker _ fun i hi ↦
    (map_cutoff_eq_zero_iff (ρ i) ha le_rfl).mpr fun η _ ↦ by
      rw [re_inner_sum_star_mul_self_sub]
      linarith [h i hi η])
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h2 := h1 (((‖v‖ : ℂ)⁻¹) • v) (by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hv'.ne'])
  rw [re_inner_sum_star_mul_self_sub] at h2
  simp only [map_smul, norm_smul, mul_pow, ← Finset.mul_sum, ← mul_sub] at h2
  have h3 : 0 < ‖(‖v‖ : ℂ)⁻¹‖ ^ 2 := by
    rw [norm_inv, Complex.norm_real, norm_norm]
    positivity
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h2 h3)

/-- [For r ≥ 0](hyp:hr), [the norm of τ(rc)v is r times that of τ(c)v](goal). -/
lemma norm_map_smul_apply (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)) {r : ℝ} (hr : 0 ≤ r) (c : A) (v : L) :
    ‖τ ((r : ℂ) • c) v‖ = r * ‖τ c v‖ := by
  rw [map_smul, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- [If the kernel of τ contains the joint kernel of the ρᵢ with a property p](hyp:hker), then [an
inequality between norms that holds in each of these ρᵢ](hyp:h) [holds in τ](goal). -/
theorem norm_le_of_kernel {p : I → Prop} (hker : ∀ a, (∀ i, p i → ρ i a = 0) → τ a = 0) {b c : A}
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, p i → ∀ v : K i, ‖ρ i b v‖ ≤ r * ‖ρ i c v‖) (v : L) :
    ‖τ b v‖ ≤ r * ‖τ c v‖ := by
  have h2 := sum_norm_sq_le_of_kernel hker (fun _ : Unit ↦ b) (fun _ : Unit ↦ (r : ℂ) • c)
    (fun i hi w ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
        norm_map_smul_apply _ hr]
      exact pow_le_pow_left₀ (norm_nonneg _) (h i hi w) 2) v
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    norm_map_smul_apply _ hr] at h2
  exact le_of_sq_le_sq h2 (by positivity)

/-- Suppose [a vector e is annihilated by finitely many operators τ(cₖ)](hyp:hc) [but not by
τ(b)](hyp:hb). [For every ε > 0](hyp:hε) [there is an element a not annihilated by τ such that each
of the ρᵢ with a property p that does not annihilate a has a vector v for which ρᵢ(b)v ≠ 0 and the
norms of the ρᵢ(cₖ)v are at most ε times that of ρᵢ(b)v](goal). -/
theorem exists_approximate_vector (p : I → Prop) {κ : Type*} [Finite κ] (c : κ → A) (b : A) {e : L}
    (hc : ∀ k, τ (c k) e = 0) (hb : τ b e ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, τ a ≠ 0 ∧ ∀ i, p i → ρ i a ≠ 0 →
      ∃ v : K i, ρ i b v ≠ 0 ∧ ∀ k, ‖ρ i (c k) v‖ ≤ ε * ‖ρ i b v‖ := by
  have := Fintype.ofFinite κ
  by_contra hcon
  push Not at hcon
  -- The representations without such a vector have a joint kernel contained in that of τ.
  have h1 : ∀ a, (∀ i, (p i ∧ ∀ v : K i, ρ i b v ≠ 0 → ∃ k, ε * ‖ρ i b v‖ < ‖ρ i (c k) v‖) →
      ρ i a = 0) → τ a = 0 := by
    intro a ha
    by_contra h0
    obtain ⟨i, hp, hi, hv⟩ := hcon a h0
    exact hi (ha i ⟨hp, hv⟩)
  have h2 := sum_norm_sq_le_of_kernel h1 (fun _ : Unit ↦ (ε : ℂ) • b) c (fun i hi v ↦ by
    rw [Finset.univ_unique, Finset.sum_singleton, norm_map_smul_apply _ hε.le]
    by_cases hv : ρ i b v = 0
    · rw [hv, norm_zero, mul_zero, zero_pow two_ne_zero]
      positivity
    · obtain ⟨k, hk⟩ := hi.2 v hv
      exact (pow_le_pow_left₀ (by positivity) hk.le 2).trans
        (Finset.single_le_sum (f := fun k ↦ ‖ρ i (c k) v‖ ^ 2) (fun _ _ ↦ by positivity)
          (Finset.mem_univ k))) e
  rw [Finset.univ_unique, Finset.sum_singleton, norm_map_smul_apply _ hε.le,
    Finset.sum_eq_zero fun k _ ↦ by rw [hc, norm_zero, zero_pow two_ne_zero]] at h2
  have h4 : 0 < (ε * ‖τ b e‖) ^ 2 := by
    have := norm_pos_iff.mpr hb
    positivity
  exact h4.not_ge h2

end SumsOfSquares

section Polar

variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] {ι : Type*} [Fintype ι]

/-- [The norm of an operator is at most the sum of the norms of its values on an orthonormal
basis](goal). -/
lemma norm_le_sum_orthonormalBasis {M : Type v} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (u : OrthonormalBasis ι ℂ L) (S : L →L[ℂ] M) : ‖S‖ ≤ ∑ j, ‖S (u j)‖ := by
  refine S.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have h1 : S x = ∑ j, ⟪u j, x⟫_ℂ • S (u j) := by
    conv_lhs => rw [← u.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul S _ _
  rw [h1, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [u.norm_eq_one, one_mul]

variable [FiniteDimensional ℂ L]

/-- Let [L be a space of finite dimension](hyp:L) and [M a space of at most the same
dimension](hyp:hM). [If r < 1](hyp:hr) and [the operator T from L to M satisfies
‖T*T - 1‖ ≤ r](hyp:hT), then [T is at distance at most r from a unitary operator](goal). -/
theorem exists_linearIsometryEquiv_norm_sub_le {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (hM : Module.finrank ℂ M ≤ Module.finrank ℂ L) (T : L →L[ℂ] M) {r : ℝ} (hr : r < 1)
    (hT : ∀ x, ‖(T.adjoint ∘L T) x - x‖ ≤ r * ‖x‖) :
    ∃ U : L ≃ₗᵢ[ℂ] M, ∀ x, ‖T x - U x‖ ≤ r * ‖x‖ := by
  have : CompleteSpace L := FiniteDimensional.complete ℂ L
  have : CompleteSpace M := FiniteDimensional.complete ℂ M
  let P : L →L[ℂ] L := T.adjoint ∘L T
  have hP : 0 ≤ P := (ContinuousLinearMap.nonneg_iff_isPositive P).mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self T)
  let R : L →L[ℂ] L := CFC.sqrt P
  have hR : R * R = P := CFC.sqrt_mul_sqrt_self P hP
  have hR0 : R.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg P)
  have hRR (x : L) : R (R x) = P x := congrArg (fun S : L →L[ℂ] L ↦ S x) hR
  have hRT (x : L) : ‖R x‖ = ‖T x‖ := by
    have h1 : ⟪R x, R x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right R, hR0.isSelfAdjoint.adjoint_eq, hRR,
        ← ContinuousLinearMap.adjoint_inner_right T]
      rfl
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖R x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  -- The square root is at least as close to the identity as its square.
  have hR1 (x : L) : ‖R x - x‖ ≤ r * ‖x‖ := by
    refine le_trans ?_ (hT x)
    let y := R x - x
    have h1 : P x - x = R y + y := by
      simp only [y, map_sub, hRR]
      abel
    change ‖y‖ ≤ ‖P x - x‖
    rw [h1]
    by_cases hy : y = 0
    · simp [hy]
    have h2 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖R y + y‖ := by
      refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) y (R y + y)))
      rw [inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K]
      have h3 : 0 ≤ (⟪y, R y⟫_ℂ).re := hR0.re_inner_nonneg_right y
      have h4 : (((‖y‖ : ℂ)) ^ 2).re = ‖y‖ * ‖y‖ := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re, sq]
      change ‖y‖ * ‖y‖ ≤ _ + (((‖y‖ : ℂ)) ^ 2).re
      rw [h4]
      linarith
    exact le_of_mul_le_mul_left h2 (norm_pos_iff.mpr hy)
  have hRinj : Function.Injective R := by
    refine (injective_iff_map_eq_zero R).mpr fun x hx ↦ ?_
    by_contra h0
    have h1 := hR1 x
    rw [hx, zero_sub, norm_neg] at h1
    have h2 := norm_pos_iff.mpr h0
    nlinarith
  let e : L ≃ₗ[ℂ] L := LinearEquiv.ofInjectiveEndo R.toLinearMap hRinj
  have he (x : L) : R (e.symm x) = x := e.apply_symm_apply x
  let V : L →ₗᵢ[ℂ] M := ⟨T.toLinearMap ∘ₗ e.symm.toLinearMap, fun x ↦ by
    change ‖T (e.symm x)‖ = ‖x‖
    rw [← hRT, he]⟩
  have hfin : Module.finrank ℂ L = Module.finrank ℂ M :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective V.injective) hM
  refine ⟨LinearIsometryEquiv.ofSurjective V
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := V.toLinearMap) hfin).mp
      V.injective), fun x ↦ ?_⟩
  change ‖T x - V x‖ ≤ _
  have h1 : V (R x) = T x := congrArg T (e.symm_apply_apply x)
  rw [← h1, ← map_sub, V.norm_map]
  exact hR1 x

/-- Let [u be an orthonormal basis of L](hyp:u) and let [M be a space of at most the same
dimension](hyp:hM). [If the inner products of vectors tⱼ of M differ from those of the uⱼ by at
most δ](hyp:ht) and [the square of the number of vectors times δ is less than one](hyp:hδ), then
[there is a unitary operator that moves each uⱼ to within that quantity of tⱼ](goal). -/
theorem exists_linearIsometryEquiv_of_inner [DecidableEq ι] {M : Type v} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (hM : Module.finrank ℂ M ≤ Module.finrank ℂ L) (u : OrthonormalBasis ι ℂ L) (t : ι → M) {δ : ℝ}
    (ht : ∀ j k, ‖⟪t j, t k⟫_ℂ - (if j = k then 1 else 0)‖ ≤ δ)
    (hδ : (Fintype.card ι : ℝ) ^ 2 * δ < 1) :
    ∃ U : L ≃ₗᵢ[ℂ] M, ∀ j, ‖t j - U (u j)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * δ := by
  have : CompleteSpace L := FiniteDimensional.complete ℂ L
  have : CompleteSpace M := FiniteDimensional.complete ℂ M
  let T : L →L[ℂ] M := LinearMap.toContinuousLinearMap (u.toBasis.constr ℂ t)
  have hTu (j : ι) : T (u j) = t j := by
    have h1 := u.toBasis.constr_basis ℂ t j
    rw [u.coe_toBasis] at h1
    exact h1
  let S : L →L[ℂ] L := T.adjoint ∘L T - 1
  have hS : ‖S‖ ≤ (Fintype.card ι : ℝ) ^ 2 * δ := by
    refine (norm_le_sum_orthonormalBasis u S).trans ?_
    have h1 (k : ι) : ‖S (u k)‖ ≤ Fintype.card ι * δ := by
      rw [← u.sum_repr' (S (u k))]
      refine (norm_sum_le_of_le _ fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] : ∑ _j : ι, δ = _)
      rw [norm_smul, u.norm_eq_one, mul_one]
      have h2 : ⟪u j, S (u k)⟫_ℂ = ⟪t j, t k⟫_ℂ - (if j = k then 1 else 0) := by
        change ⟪u j, T.adjoint (T (u k)) - u k⟫_ℂ = _
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hTu, hTu,
          orthonormal_iff_ite.mp u.orthonormal]
      rw [h2]
      exact ht j k
    refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_norm_sub_le hM T hδ fun x ↦
    (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  refine ⟨U, fun j ↦ ?_⟩
  have h1 := hU (u j)
  rwa [hTu, u.norm_eq_one, mul_one] at h1

end Polar

section Frame

variable {A : Type u} [NonUnitalCStarAlgebra A] {I : Type w} {K : I → Type v}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
  {ρ : ∀ i, A →⋆ₙₐ[ℂ] (K i →L[ℂ] K i)} {L : Type x} [NormedAddCommGroup L]
  [InnerProductSpace ℂ L] [CompleteSpace L] [FiniteDimensional ℂ L] {τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)}

/-- Let [τ be a representation onto the operators of a space of finite dimension n](hyp:hτ).
Suppose that [the ρᵢ with a property p that do not annihilate an element a₀](hyp:h₀) [that τ does
not annihilate](hyp:ha₀) have dimension at most n. [For every finite set X of elements](hyp:X) and
[every ε > 0](hyp:hε) [there is an element a not annihilated by τ such that each of these ρᵢ that
does not annihilate a is unitarily equivalent to τ up to an error ε on X](goal). -/
theorem exists_approximate_unitaryEquivalence (hτ : ∀ S : L →L[ℂ] L, ∃ a, τ a = S) {p : I → Prop}
    {a₀ : A} (ha₀ : τ a₀ ≠ 0) (h₀ : ∀ i, p i → ρ i a₀ ≠ 0 →
      FiniteDimensional ℂ (K i) ∧ Module.finrank ℂ (K i) ≤ Module.finrank ℂ L)
    (X : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, τ a ≠ 0 ∧ ∀ i, p i → ρ i a ≠ 0 →
      ∃ U : L ≃ₗᵢ[ℂ] K i, ∀ x ∈ X, ∀ v, ‖ρ i x (U v) - U (τ x v)‖ ≤ ε * ‖v‖ := by
  classical
  let n := Module.finrank ℂ L
  let u : OrthonormalBasis (Fin n) ℂ L := stdOrthonormalBasis ℂ L
  obtain ⟨z, hz⟩ : ∃ z, τ a₀ z ≠ 0 := by
    by_contra h
    push Not at h
    exact ha₀ (ContinuousLinearMap.ext h)
  have hz0 : z ≠ 0 := fun h ↦ hz (by rw [h, map_zero])
  obtain ⟨e, he⟩ : ∃ e : L, ‖e‖ = 1 := by
    refine ⟨((‖z‖ : ℂ)⁻¹) • z, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hz0).ne']
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  -- An element b that fixes e under τ and lies in the ideal generated by a₀.
  obtain ⟨q, hq⟩ := hτ ((innerSL ℂ e).smulRight z)
  obtain ⟨r, hr⟩ := hτ ((innerSL ℂ (τ a₀ z)).smulRight ((⟪τ a₀ z, τ a₀ z⟫_ℂ)⁻¹ • e))
  let b : A := r * (a₀ * q)
  have hbe : τ b e = e := by
    simp only [b, map_mul, mul_apply_eq_comp, hq, hr]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hee, one_smul]
    rw [smul_smul, mul_inv_cancel₀ (inner_self_ne_zero.mpr hz), one_smul]
  have hb0 (i : I) (h : ρ i a₀ = 0) : ρ i b = 0 := by
    simp only [b, map_mul, h, zero_mul, mul_zero]
  choose y hy using fun j ↦ hτ ((innerSL ℂ e).smulRight (u j))
  have hye (j : Fin n) : τ (y j) e = u j := by
    rw [hy, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hee, one_smul]
  have hys (j : Fin n) (v : L) : τ (star (y j)) v = ⟪u j, v⟫_ℂ • e := by
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hy,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, inner_smul_left,
      inner_conj_symm, mul_comm]
  -- The relations that make the vectors ρᵢ(yⱼb)v an approximate copy of the basis.
  let c : (Fin n × Fin n) ⊕ (X × Fin n) → A
    | .inl (j, k) => star (y j) * (y k * b) - (if j = k then (1 : ℂ) else 0) • b
    | .inr (x, j) => x.1 * (y j * b) - ∑ k, ⟪u k, τ x.1 (u j)⟫_ℂ • (y k * b)
  have hc (k) : τ (c k) e = 0 := by
    rcases k with ⟨j, k⟩ | ⟨x, j⟩
    · simp only [c, map_sub, map_smul, map_mul, sub_apply, smul_apply, mul_apply_eq_comp, hbe,
        hye, hys, orthonormal_iff_ite.mp u.orthonormal, sub_self]
    · simp only [c, map_sub, map_smul, map_mul, map_sum, sub_apply, smul_apply, sum_apply,
        mul_apply_eq_comp, hbe, hye]
      rw [u.sum_repr', sub_self]
  -- The choice of the error.
  let M : ℝ := ∑ x ∈ X, ‖x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMx (x) (hx : x ∈ X) : ‖x‖ ≤ M :=
    Finset.single_le_sum (f := fun x : A ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hx
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ (n : ℝ) ^ 2 * δ < 1 ∧
      n * (δ + (1 + n) * M * (n ^ 2 * δ)) ≤ ε := by
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ (n : ℝ) ^ 2 * δ) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have : Continuous fun δ : ℝ ↦ (n : ℝ) ^ 2 * δ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun δ : ℝ ↦ n * (δ + (1 + n) * M * (n ^ 2 * δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Continuous fun δ : ℝ ↦ n * (δ + (1 + n) * M * (n ^ 2 * δ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h3, h4, h5⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
      ((h2.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin)).exists
    exact ⟨δ, h5, h3, h4.le⟩
  obtain ⟨a, ha, hgood⟩ := exists_approximate_vector (ρ := ρ) (τ := τ) p c b hc
    (by rw [hbe]; exact fun h ↦ by simp [h] at he) hδ
  refine ⟨a, ha, fun i hi hia ↦ ?_⟩
  obtain ⟨v, hv, hcv⟩ := hgood i hi hia
  obtain ⟨hfin, hdim⟩ := h₀ i hi fun h ↦ hv (by rw [hb0 i h, zero_apply])
  let w : K i := ((‖ρ i b v‖ : ℂ)⁻¹) • ρ i b v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
  let v' : K i := ((‖ρ i b v‖ : ℂ)⁻¹) • v
  have hv' : ρ i b v' = w := map_smul _ _ _
  have hcv' (k) : ‖ρ i (c k) v'‖ ≤ δ := by
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    refine (mul_le_mul_of_nonneg_left (hcv k) (by positivity)).trans_eq ?_
    rw [mul_left_comm, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne', mul_one]
  let t (j : Fin n) : K i := ρ i (y j) w
  have ht (j k : Fin n) : ‖⟪t j, t k⟫_ℂ - (if j = k then 1 else 0)‖ ≤ δ := by
    have h1 : ρ i (c (.inl (j, k))) v' =
        ρ i (star (y j)) (t k) - (if j = k then (1 : ℂ) else 0) • w := by
      simp only [c, map_sub, map_smul, map_mul, sub_apply, smul_apply, mul_apply_eq_comp, hv', t]
    have h2 : ⟪t j, t k⟫_ℂ - (if j = k then 1 else 0) = ⟪w, ρ i (c (.inl (j, k))) v'⟫_ℂ := by
      rw [h1, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp [t]
    rw [h2]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hw, one_mul]
    exact hcv' (.inl (j, k))
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner hdim u t ht (by rw [hcard]; exact hδ1)
  rw [hcard] at hU
  refine ⟨U, fun x hx ↦ ?_⟩
  let D : L →L[ℂ] K i := ρ i x ∘L U.toContinuousLinearEquiv.toContinuousLinearMap -
    U.toContinuousLinearEquiv.toContinuousLinearMap ∘L τ x
  have hD : ‖D‖ ≤ ε := by
    refine (norm_le_sum_orthonormalBasis u D).trans (le_trans ?_ hδε)
    have h1 (j : Fin n) : ‖D (u j)‖ ≤ δ + (1 + n) * M * (n ^ 2 * δ) := by
      have h2 : ρ i (c (.inr (⟨x, hx⟩, j))) v' =
          ρ i x (t j) - ∑ k, ⟪u k, τ x (u j)⟫_ℂ • t k := by
        simp only [c, map_sub, map_smul, map_mul, map_sum, sub_apply, smul_apply, sum_apply,
          mul_apply_eq_comp, hv', t]
      have h3 : D (u j) = ρ i (c (.inr (⟨x, hx⟩, j))) v' +
          (∑ k, ⟪u k, τ x (u j)⟫_ℂ • (t k - U (u k)) - ρ i x (t j - U (u j))) := by
        have h4 : U (τ x (u j)) = ∑ k, ⟪u k, τ x (u j)⟫_ℂ • U (u k) := by
          conv_lhs => rw [← u.sum_repr' (τ x (u j))]
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ map_smul U _ _
        change ρ i x (U (u j)) - U (τ x (u j)) = _
        rw [h2, h4, map_sub]
        simp only [smul_sub, Finset.sum_sub_distrib]
        abel
      have h5 (k : Fin n) : ‖⟪u k, τ x (u j)⟫_ℂ‖ ≤ M := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [u.norm_eq_one, one_mul]
        refine ((τ x).le_opNorm _).trans ?_
        rw [u.norm_eq_one, mul_one]
        exact (NonUnitalStarAlgHom.norm_apply_le τ x).trans (hMx x hx)
      have h6 : ‖∑ k, ⟪u k, τ x (u j)⟫_ℂ • (t k - U (u k))‖ ≤ n * (M * (n ^ 2 * δ)) := by
        refine (norm_sum_le_of_le _ fun k _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] :
            ∑ _k : Fin n, M * (n ^ 2 * δ) = _)
        rw [norm_smul]
        exact mul_le_mul (h5 k) (hU k) (norm_nonneg _) hM
      have h7 : ‖ρ i x (t j - U (u j))‖ ≤ M * (n ^ 2 * δ) := by
        refine ((ρ i x).le_opNorm _).trans (mul_le_mul ?_ (hU j) (norm_nonneg _) hM)
        exact (NonUnitalStarAlgHom.norm_apply_le (ρ i) x).trans (hMx x hx)
      rw [h3]
      refine (norm_add_le_of_le (hcv' (.inr (⟨x, hx⟩, j)))
        (norm_sub_le_of_le h6 h7)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact fun v ↦ (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

end Frame

end Papers.PedersenFellMooreRanks
