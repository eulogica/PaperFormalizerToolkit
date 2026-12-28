module
public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Toolkit.Foundations.Operator.PureStateExcision
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Upper multiplicity and ranks of positive elements

The upper multiplicity of an irreducible representation π of a C*-algebra is at most k if and only
if some positive element a satisfies π(a) ≠ 0 and has rank at most k in all representations of a
neighbourhood of π (Archbold, Somerset and Spielberg, Upper multiplicity and bounded trace ideals in
C*-algebras, J. Funct. Anal. 146 (1997), Theorem 2.5).

If a is given, a nonzero eigenvector of the finite-rank operator π(a) gives a pure state φ such that
the vectors with vector states near φ are approximate eigenvectors of σ(a) for the same eigenvalue;
orthonormal families of such vectors have at most k elements. Conversely, the excision theorem gives
a positive element a with π(a) ≠ 0 for which the unit vectors in the closed range of σ(a) have
vector states near the given pure state.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set HilbertRepresentation
open scoped InnerProductSpace

/-- [If a subspace has Hilbert dimension at least n](hyp:hn), then [it contains an orthonormal
family of n vectors](goal). -/
lemma exists_orthonormal_of_le_hilbertDimension {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : (n : ℕ∞) ≤ hilbertDimension H) :
    ∃ x : Fin n → H, Orthonormal ℂ x := by
  classical
  have h1 : (n : Cardinal) ≤ Module.rank ℂ H := by
    unfold hilbertDimension at hn
    split_ifs at hn with hfd
    · rw [← Module.finrank_eq_rank]
      exact_mod_cast hn
    · exact Cardinal.natCast_le_aleph0.trans
        (not_lt.mp fun h ↦ hfd (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_rank h1
  exact ⟨InnerProductSpace.gramSchmidtNormed ℂ x,
    InnerProductSpace.gramSchmidtNormed_orthonormal hx⟩

/-- Let T be a bounded operator [whose closed range has dimension at most k](hyp:hT), let x₁, …, xₙ
be [orthonormal vectors](hyp:hx) and let μ be a complex number. [If ‖Txᵢ - μxᵢ‖ ≤ e for all
i](hyp:he) and [(k+1)e < |μ|](hyp:hμ), then [n ≤ k](goal). -/
lemma le_of_orthonormal_approximate_eigenvectors {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) {k : ℕ}
    (hT : hilbertDimension (LinearMap.range T.toLinearMap).topologicalClosure ≤ k) {n : ℕ}
    {x : Fin n → H} (hx : Orthonormal ℂ x) {μ : ℂ} {e : ℝ} (he : ∀ i, ‖T (x i) - μ • x i‖ ≤ e)
    (hμ : (k + 1) * e < ‖μ‖) : n ≤ k := by
  classical
  by_contra hcon
  push Not at hcon
  let W := (LinearMap.range T.toLinearMap).topologicalClosure
  have hfd : FiniteDimensional ℂ W := by
    by_contra h
    unfold hilbertDimension at hT
    rw [if_neg h] at hT
    exact absurd hT (by simp)
  have hW : Module.finrank ℂ W ≤ k := by
    unfold hilbertDimension at hT
    rw [if_pos hfd] at hT
    exact_mod_cast hT
  let y (i : Fin (k + 1)) : H := x (Fin.castLE hcon i)
  have hy : Orthonormal ℂ y := hx.comp _ (Fin.castLE_injective hcon)
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] W :=
    (T.toLinearMap.codRestrict W fun z ↦ Submodule.le_topologicalClosure _ ⟨z, rfl⟩).comp
      (Fintype.linearCombination ℂ y)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L)
    (by rw [Module.finrank_fin_fun]; omega))
  let v : H := ∑ i, c i • y i
  have hTv : T v = 0 := by
    have h1 := congrArg (Subtype.val : W → H) (LinearMap.mem_ker.mp hc)
    simpa [L, Fintype.linearCombination_apply, v] using h1
  have hcv (i : Fin (k + 1)) : ‖c i‖ ≤ ‖v‖ := by
    have h1 : ⟪y i, v⟫_ℂ = c i := hy.inner_right_fintype c i
    rw [← h1]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hy.1 i, one_mul]
  have hv : 0 < ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    exact (norm_pos_iff.mpr hi).trans_le (hcv i)
  have h1 : μ • v = -∑ i, c i • (T (y i) - μ • y i) := by
    have h2 : ∑ i, c i • T (y i) = 0 := by
      rw [← hTv]
      simp only [v, map_sum, map_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, h2, zero_sub, neg_neg, v, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have h2 : ‖μ‖ * ‖v‖ ≤ (k + 1) * e * ‖v‖ := by
    rw [← norm_smul, h1, norm_neg]
    calc
      _ ≤ ∑ i, ‖c i • (T (y i) - μ • y i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (k + 1), ‖v‖ * e := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul (hcv i) (he _) (norm_nonneg _) (norm_nonneg _)
      _ = (k + 1) * e * ‖v‖ := by simp; ring
  exact absurd (le_of_mul_le_mul_right h2 hv) (not_le.mpr hμ)

/-- [A nonzero self-adjoint operator](hyp:hT,hT0) [whose closed range has finite
dimension](hyp:hfd) [has a unit eigenvector for a nonzero eigenvalue](goal). -/
lemma exists_unit_eigenvector {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hT0 : T ≠ 0)
    (hfd : FiniteDimensional ℂ (LinearMap.range T.toLinearMap).topologicalClosure) :
    ∃ (ξ : H) (μ : ℂ), ‖ξ‖ = 1 ∧ μ ≠ 0 ∧ T ξ = μ • ξ := by
  let W := (LinearMap.range T.toLinearMap).topologicalClosure
  have hTW (z : H) : T z ∈ W := Submodule.le_topologicalClosure _ ⟨z, rfl⟩
  have hW : Nontrivial W := by
    obtain ⟨z, hz⟩ : ∃ z, T z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hT0 (ContinuousLinearMap.ext hcon)
    exact ⟨⟨T z, hTW z⟩, 0, fun h ↦ hz (congrArg Subtype.val h)⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    ((T.toLinearMap.codRestrict W hTW).comp W.subtype : W →ₗ[ℂ] W)
  obtain ⟨w, hw, hw0⟩ := hμ.exists_hasEigenvector
  have h1 : T (w : H) = μ • (w : H) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
  have hw1 : (w : H) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  refine ⟨((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H), μ, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw1)]
  · rintro rfl
    rw [zero_smul] at h1
    -- A vector in the closed range annihilated by T is orthogonal to the range.
    have h2 : (w : H) ∈ {z : H | ⟪(w : H), z⟫_ℂ = 0} := by
      refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const) w.2
      rintro _ ⟨z, rfl⟩
      change ⟪(w : H), T z⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hT.star_eq, h1, inner_zero_left]
    exact hw1 (inner_self_eq_zero.mp h2)
  · rw [map_smul, h1, smul_comm]

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [an irreducible representation π](hyp:π) and [a unit vector ξ](hyp:hξ), [the upper
multiplicity of π is the upper multiplicity of the vector state of ξ](goal). -/
theorem upperMultiplicity_eq_of_unitVector (π : IrreducibleHilbertRepresentation.{u, v} A)
    {ξ : π.1.H} (hξ : ‖ξ‖ = 1) : upperMultiplicity π = upperMultiplicityOfPureState ⟨π, ξ, hξ⟩ :=
  upperMultiplicityOfPureState_eq_of_unitary _ _ (HilbertRepresentation.unitaryEquivalent_refl π.1)

/-- [In a representation](hyp:σ), [for a unit vector v](hyp:hv) and [a number μ](hyp:μ), [if the
values of the vector state of v at a and at a*a are within τ of μ and of |μ|²](hyp:h1,h2), then
[‖av - μv‖² ≤ τ(1 + 2|μ|)](goal). -/
lemma norm_sub_smul_sq_le (σ : HilbertRepresentation.{u, v} A) {v : σ.H} (hv : ‖v‖ = 1) {a : A}
    {μ : ℂ} {τ : ℝ} (h1 : ‖μ - vectorStateValue σ v a‖ ≤ τ)
    (h2 : ‖((‖μ‖ ^ 2 : ℝ) : ℂ) - vectorStateValue σ v (star a * a)‖ ≤ τ) :
    ‖σ.ρ a v - μ • v‖ ^ 2 ≤ τ * (1 + 2 * ‖μ‖) := by
  have h3 : (vectorStateValue σ v (star a * a)).re = ‖σ.ρ a v‖ ^ 2 := by
    rw [vectorStateValue, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h2)).1
  rw [Complex.sub_re, Complex.ofReal_re, h3] at h4
  have h5 : ‖σ.ρ a v - μ • v‖ ^ 2 =
      ‖σ.ρ a v‖ ^ 2 - 2 * (starRingEnd ℂ μ * vectorStateValue σ v a).re + ‖μ‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, norm_smul, hv, mul_one, inner_smul_right, ← inner_conj_symm,
      vectorStateValue]
    congr 3
    change (μ * starRingEnd ℂ ⟪v, σ.ρ a v⟫_ℂ).re = _
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  have h6 : ‖μ‖ ^ 2 - ‖μ‖ * τ ≤ (starRingEnd ℂ μ * vectorStateValue σ v a).re := by
    have h7 : (starRingEnd ℂ μ * (μ - vectorStateValue σ v a)).re ≤ ‖μ‖ * τ := by
      refine ((Complex.re_le_norm _)).trans ?_
      rw [norm_mul, Complex.norm_conj]
      gcongr
    rw [mul_sub, Complex.sub_re, mul_comm _ μ, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] at h7
    linarith
  rw [h5]
  linarith

/-- [If a positive element a does not vanish in an irreducible representation π](hyp:ha,hπ) and [has
rank at most k at every point of an open neighbourhood of π](hyp:hV,hπV,hrank), then [the upper
multiplicity of π is at most k](goal). -/
theorem upperMultiplicity_le_of_rank_le (π : IrreducibleHilbertRepresentation.{u, v} A) {k : ℕ}
    {a : A} (ha : IsPositive A a) (hπ : π.1.ρ a ≠ 0) {V : Set (AlgebraDual.{u, v} A)}
    (hV : IsOpen V) (hπV : Quotient.mk _ π ∈ V)
    (hrank : ∀ σ : IrreducibleHilbertRepresentation.{u, v} A, Quotient.mk _ σ ∈ V →
      σ.1.closedRangeDimension a ≤ k) : upperMultiplicity π ≤ k := by
  classical
  have hsa : IsSelfAdjoint a := by
    obtain ⟨b, rfl⟩ := ha
    exact .star_mul_self b
  have hfd : FiniteDimensional ℂ (LinearMap.range (π.1.ρ a).toLinearMap).topologicalClosure := by
    by_contra h
    have h1 := hrank π hπV
    rw [closedRangeDimension, hilbertDimension, if_neg h] at h1
    exact absurd h1 (by simp)
  obtain ⟨ξ, μ, hξ, hμ, hξμ⟩ := exists_unit_eigenvector (hsa.map π.1.ρ) hπ hfd
  have hμ0 : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  let φ : PureStateRepresentative.{u, v} A := ⟨π, ξ, hξ⟩
  have hφ1 : φ.value a = μ := by
    change ⟪ξ, π.1.ρ a ξ⟫_ℂ = μ
    rw [hξμ, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
    simp
  have hφ2 : φ.value (star a * a) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪ξ, π.1.ρ (star a * a) ξ⟫_ℂ = _
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, hξμ, norm_smul, hξ,
      mul_one]
    simp
  let τ : ℝ := ‖μ‖ ^ 2 / (2 * (k + 1) ^ 2 * (1 + 2 * ‖μ‖))
  have hτ : 0 < τ := by positivity
  let e : ℝ := ‖μ‖ / (√2 * (k + 1))
  have he : τ * (1 + 2 * ‖μ‖) = e ^ 2 := by
    simp only [τ, e]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp
  have he1 : (k + 1) * e < ‖μ‖ := by
    have h1 : ((k : ℝ) + 1) * e = ‖μ‖ / √2 := by
      simp only [e]
      field_simp
    rw [h1, div_lt_iff₀ (by positivity)]
    nlinarith [Real.one_lt_sqrt_two]
  rw [upperMultiplicity_eq_of_unitVector π hξ]
  refine (iInf_le _ (⟨{a, star a * a}, τ, hτ⟩ : PureStateNeighborhood A)).trans ?_
  refine (iInf_le _ (⟨V, hV, hπV⟩ : DualOpenNeighborhood φ.dualPoint)).trans ?_
  refine iSup_le fun t ↦ ?_
  split_ifs with ht
  · induction t using Quotient.inductionOn with
    | h σ =>
      refine iSup_le fun n ↦ ?_
      split_ifs with hn
      · obtain ⟨x, hx1, hx2, hx3⟩ := hn
        refine Nat.cast_le.mpr (le_of_orthonormal_approximate_eigenvectors (σ.1.ρ a) (hrank σ ht)
          (x := x) ⟨hx1, fun i j hij ↦ hx2 i j hij⟩ (μ := μ) (e := e) (fun i ↦ ?_) he1)
        have h1 := hx3 i a (by simp)
        have h2 := hx3 i (star a * a) (by simp)
        rw [hφ1] at h1
        rw [hφ2] at h2
        have h3 := norm_sub_smul_sq_le σ.1 (hx1 i) h1.le h2.le
        rw [he] at h3
        exact le_of_sq_le_sq h3 (by positivity)
      · exact zero_le
  · exact zero_le

/-- [If the upper multiplicity of an irreducible representation π is at most k](hyp:hk), then [some
positive element does not vanish in π and has rank at most k at every point of an open neighbourhood
of π](goal). -/
theorem exists_rank_le_of_upperMultiplicity_le (π : IrreducibleHilbertRepresentation.{u, v} A)
    {k : ℕ} (hk : upperMultiplicity π ≤ k) :
    ∃ (a : A) (V : Set (AlgebraDual.{u, v} A)), IsPositive A a ∧ IsOpen V ∧ Quotient.mk _ π ∈ V ∧
      π.1.ρ a ≠ 0 ∧ ∀ σ : IrreducibleHilbertRepresentation.{u, v} A, Quotient.mk _ σ ∈ V →
        σ.1.closedRangeDimension a ≤ k := by
  classical
  let φ := canonicalPureStateRepresentative π
  have h0 : Nonempty (PureStateNeighborhood A) := ⟨⟨∅, 1, one_pos⟩⟩
  obtain ⟨N, hN⟩ := ciInf_mem fun N : PureStateNeighborhood A ↦ pureStateNeighborhoodLimsup φ N
  have h1 : Nonempty (DualOpenNeighborhood φ.dualPoint) := ⟨⟨univ, isOpen_univ, mem_univ _⟩⟩
  obtain ⟨V, hV⟩ := ciInf_mem fun U : DualOpenNeighborhood φ.dualPoint ↦
    ⨆ t : AlgebraDual.{u, v} A, if t ∈ U.1 then pureStateDualDimension φ N t else 0
  have h2 : (⨆ t : AlgebraDual.{u, v} A,
      if t ∈ V.1 then pureStateDualDimension φ N t else 0) ≤ k := by
    refine (hV.trans ?_).trans_le hk
    exact hN
  obtain ⟨b, hb0, hb⟩ := (isIrreducibleAction_of_irreducible π).exists_excision.{u, v, v}
    φ.vector_norm N.tests N.tolerance_pos
  refine ⟨star b * b, V.1, ⟨b, rfl⟩, V.2.1, V.2.2, hb0, fun σ hσ ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := exists_orthonormal_of_le_hilbertDimension (n := k + 1)
    (H := (LinearMap.range (σ.1.ρ (star b * b)).toLinearMap).topologicalClosure)
    (by exact_mod_cast Order.add_one_le_of_lt hcon)
  have h3 : PureStateOrthogonalApproximation φ N σ (k + 1) :=
    ⟨fun i ↦ (x i : σ.1.H), hx.1, fun i j hij ↦ hx.2 hij, fun i a ha ↦
      hb σ.1.H σ.1.ρ (x i) (hx.1 i) (x i).2 a ha⟩
  have h4 := (le_iSup (fun t : AlgebraDual.{u, v} A ↦
    if t ∈ V.1 then pureStateDualDimension φ N t else 0) (Quotient.mk _ σ)).trans h2
  rw [if_pos hσ] at h4
  have h5 : ((k + 1 : ℕ) : ℕ∞) ≤ k := by
    refine le_trans ?_ h4
    refine le_iSup_of_le (f := fun n : ℕ ↦
      if PureStateOrthogonalApproximation φ N σ n then (n : ℕ∞) else 0) (k + 1) ?_
    rw [if_pos h3]
  exact absurd (Nat.cast_le.mp h5) (by omega)

end Papers.PedersenFellMooreRanks
