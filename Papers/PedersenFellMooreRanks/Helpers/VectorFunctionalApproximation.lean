module
public import Papers.PedersenFellMooreRanks.Helpers.IrreducibleDilation
public import Papers.PedersenFellMooreRanks.Helpers.SchurLemma
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Combination

/-!
# Weak containment and vector functionals

Let (ρᵢ) be representations of a C*-algebra A, and let π be a representation whose kernel contains
the intersection of the kernels of the ρᵢ. Then every vector functional of π is a weak* limit of
finite sums of vector functionals of the ρᵢ, of total mass at most the square of the norm of the
vector (Dixmier, C*-algebras, Theorem 3.4.4). The proof separates a point from a closed convex set
and applies a functional calculus to the separating element.
-/

@[expose] public section

universe u v w x

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace ComplexOrder CStarAlgebra

section Cutoff

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- [For a self-adjoint operator T](hyp:hT) and [a real number s ≥ 0](hyp:hs), [the positive part of
T - s vanishes exactly when ⟨η, Tη⟩ ≤ s for all vectors η of norm at most one](goal). -/
lemma cfcₙ_cutoff_eq_zero_iff {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) {s : ℝ} (hs : 0 ≤ s) :
    cfcₙ (fun t : ℝ ↦ max (t - s) 0) T = 0 ↔ ∀ η : K, ‖η‖ ≤ 1 → (⟪η, T η⟫_ℂ).re ≤ s := by
  have h0 : max ((0 : ℝ) - s) 0 = 0 := max_eq_right (by linarith)
  have h1 : cfcₙ (fun t : ℝ ↦ max (t - s) 0) T = 0 ↔ ∀ t ∈ spectrum ℝ T, t ≤ s := by
    rw [← cfcₙ_zero ℝ T, cfcₙ_eq_cfcₙ_iff_eqOn (f := fun t : ℝ ↦ max (t - s) 0)
      (g := (0 : ℝ → ℝ)) (a := T) (hf := by fun_prop) (hf0 := h0) (hg := continuousOn_const)
      (hg0 := rfl)]
    constructor
    · intro h t ht
      have h2 := h (spectrum_subset_quasispectrum ℝ T ht)
      have h3 : t - s ≤ 0 := (le_max_left (t - s) 0).trans_eq h2
      linarith
    · intro h t ht
      rw [quasispectrum_eq_spectrum_union_zero] at ht
      rcases ht with ht | ht
      · exact max_eq_right (by linarith [h t ht])
      · rw [mem_singleton_iff.mp ht]
        exact h0
  rw [h1, ← le_algebraMap_iff_spectrum_le (a := T) (ha := hT), ContinuousLinearMap.le_def]
  constructor
  · intro h η hη
    have h2 := h.re_inner_nonneg_right η
    have h3 : (algebraMap ℝ (K →L[ℂ] K) s - T) η = (s : ℂ) • η - T η := rfl
    rw [h3, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
    have h4 : ((s : ℂ) * ((‖η‖ : ℂ)) ^ 2 - ⟪η, T η⟫_ℂ).re = s * ‖η‖ ^ 2 - (⟪η, T η⟫_ℂ).re := by
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h5 : ‖η‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hη
    have h6 : 0 ≤ s * ‖η‖ ^ 2 - (⟪η, T η⟫_ℂ).re := h4 ▸ h2
    nlinarith
  · intro h
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨(IsSelfAdjoint.algebraMap _ (.all s)).sub hT, fun η ↦ ?_⟩
    change 0 ≤ (⟪(s : ℂ) • η - T η, η⟫_ℂ).re
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
    have h4 : ((s : ℂ) * ((‖η‖ : ℂ)) ^ 2 - ⟪T η, η⟫_ℂ).re = s * ‖η‖ ^ 2 - (⟪η, T η⟫_ℂ).re := by
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re,
        ← inner_conj_symm (T η) η, Complex.conj_re]
    refine le_of_le_of_eq ?_ h4.symm
    by_cases hη : η = 0
    · simp [hη]
    have h5 : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have h6 := h (((‖η‖ : ℂ)⁻¹) • η) (by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h5.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h6
    have h7 : (⟪η, T η⟫_ℂ).re = ‖η‖ ^ 2 * (‖η‖⁻¹ * ‖η‖⁻¹ * (⟪η, T η⟫_ℂ).re) := by
      field_simp
    rw [h7, sub_nonneg, mul_comm s]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)

end Cutoff

section Separation

/-- [A point x outside the closed convex hull of a set s](hyp:hx) [in a locally convex complex
space](hyp:hp) [is separated from s by the real part of a continuous linear functional](goal). -/
lemma exists_separating_functional {E : Type v} {J : Type w} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] {p : SeminormFamily ℂ E J} (hp : WithSeminorms p) {s : Set E} {x : E}
    (hx : x ∉ closure (convexHull ℝ s)) :
    ∃ (f : StrongDual ℂ E) (u : ℝ), (∀ y ∈ s, (f y).re < u) ∧ u < (f x).re := by
  have : LocallyConvexSpace ℝ E := hp.toLocallyConvexSpace
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  obtain ⟨f, u, h1, h2⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull ℝ s).closure isClosed_closure hx
  exact ⟨f, u, fun y hy ↦ h1 y (subset_closure (subset_convexHull ℝ s hy)), h2⟩

variable {A : Type u} [NonUnitalCStarAlgebra A] {I : Type w} {K : I → Type v}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
  (ρ : ∀ i, A →⋆ₙₐ[ℂ] (K i →L[ℂ] K i))

/-- For [representations ρᵢ of a C*-algebra](hyp:ρ), the [set of vector functionals](goal) consists
of the functionals a ↦ ⟨η, ρᵢ(a)η⟩ with η of norm at most one. -/
def vectorFunctionals : Set (WeakDual ℂ A) :=
  {φ | ∃ (i : I) (η : K i), ‖η‖ ≤ 1 ∧ ∀ a, φ a = ⟪η, ρ i a η⟫_ℂ}

/-- [For a self-adjoint element a of a C*-algebra](hyp:ha) and [a real s ≥ 0](hyp:hs), [a
representation annihilates the positive part of a - s exactly when it satisfies ⟨η, ρ(a)η⟩ ≤ s for
all vectors η of norm at most one](goal). -/
lemma map_cutoff_eq_zero_iff {L : Type x} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)) {a : A} (ha : IsSelfAdjoint a) {s : ℝ}
    (hs : 0 ≤ s) :
    τ (cfcₙ (fun t : ℝ ↦ max (t - s) 0) a) = 0 ↔ ∀ η : L, ‖η‖ ≤ 1 → (⟪η, τ a η⟫_ℂ).re ≤ s := by
  rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) τ (fun t : ℝ ↦ max (t - s) 0) a (by fun_prop)
    (max_eq_right (by linarith)) (map_continuous τ) ha (ha.map τ)]
  exact cfcₙ_cutoff_eq_zero_iff (ha.map τ) hs

/-- [For a representation τ](hyp:τ), [the real part of ⟨ξ, τ(a + a*)ξ⟩ is twice the real part of
⟨ξ, τ(a)ξ⟩](goal). -/
lemma re_inner_add_star {L : Type x} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L)) (a : A) (ξ : L) :
    (⟪ξ, τ (a + star a) ξ⟫_ℂ).re = 2 * (⟪ξ, τ a ξ⟫_ℂ).re := by
  rw [map_add, map_star, add_apply, inner_add_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (τ a ξ) ξ, Complex.add_re, Complex.conj_re, two_mul]

/-- Let [(ρᵢ) be a nonempty family of representations](hyp:ρ) of a C*-algebra. [If the kernel of a
representation τ contains the intersection of the kernels of the ρᵢ](hyp:hker), then [the vector
functional of every vector of τ](hyp:hφ) [of norm at most one](hyp:hξ) [lies in the weak* closure of
the convex hull of the vector functionals of the ρᵢ](goal). -/
theorem mem_closure_convexHull_vectorFunctionals [Nonempty I] {L : Type x} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L))
    (hker : ∀ a, (∀ i, ρ i a = 0) → τ a = 0) {ξ : L} (hξ : ‖ξ‖ ≤ 1) {φ : WeakDual ℂ A}
    (hφ : ∀ a, φ a = ⟪ξ, τ a ξ⟫_ℂ) :
    φ ∈ closure (convexHull ℝ (vectorFunctionals ρ)) := by
  by_contra hcon
  have h0 : @IsScalarTower ℝ ℂ (WeakDual ℂ A) _ _ (WeakDual.instModule' ℝ).toSMul :=
    @IsScalarTower.mk _ _ _ _ _ (WeakDual.instModule' ℝ).toSMul fun r c ψ ↦
      DFunLike.ext _ _ fun a ↦ smul_assoc r c (ψ a)
  obtain ⟨f, u, h1, h2⟩ := @exists_separating_functional (WeakDual ℂ A) _ _ _
    (WeakDual.instModule' ℝ) h0 _ _ _ _ (WeakDual.withSeminorms ℂ A) _ _ hcon
  obtain ⟨a, rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ A) f
  have h3 (i : I) (η : K i) (hη : ‖η‖ ≤ 1) : (⟪η, ρ i a η⟫_ℂ).re < u := by
    obtain ⟨ψ, -, hψ⟩ := exists_quasiState_of_vector (ρ i) hη
    rw [← hψ]
    exact h1 ψ ⟨i, η, hη, hψ⟩
  have h4 : u < (⟪ξ, τ a ξ⟫_ℂ).re := by
    rw [← hφ]
    exact h2
  have hu : 0 < u := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa using h3 i 0 (by simp)
  have ha : IsSelfAdjoint (a + star a) := IsSelfAdjoint.add_star_self a
  have h6 := (map_cutoff_eq_zero_iff τ ha (s := 2 * u) (by positivity)).mp (hker _ fun i ↦
    (map_cutoff_eq_zero_iff (ρ i) ha (by positivity)).mpr fun η hη ↦ by
      rw [re_inner_add_star]
      linarith [h3 i η hη]) ξ hξ
  rw [re_inner_add_star] at h6
  linarith

/-- Let [(ρᵢ) be a family of representations](hyp:ρ) of a C*-algebra. [If the kernel of a
representation τ contains the intersection of the kernels of the ρᵢ](hyp:hker), then [the vector
functional of a vector ξ of norm at most one](hyp:hξ) [is approximated, on any finite set and to any
positive error](hyp:F,hε), [by a finite sum of vector functionals of the ρᵢ of total mass at most
one](goal). -/
theorem exists_sum_vectorFunctionals {L : Type x} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (τ : A →⋆ₙₐ[ℂ] (L →L[ℂ] L))
    (hker : ∀ a, (∀ i, ρ i a = 0) → τ a = 0) {ξ : L} (hξ : ‖ξ‖ ≤ 1) (F : Finset A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (i : Fin n → I) (η : ∀ j, K (i j)), ∑ j, ‖η j‖ ^ 2 ≤ 1 ∧
      ∀ a ∈ F, ‖⟪ξ, τ a ξ⟫_ℂ - ∑ j, ⟪η j, ρ (i j) a (η j)⟫_ℂ‖ < ε := by
  rcases isEmpty_or_nonempty I with hI | hI
  · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp, fun a _ ↦ ?_⟩
    simpa [hker a fun i ↦ (hI.false i).elim] using hε
  obtain ⟨φ, -, hφ⟩ := exists_quasiState_of_vector τ hξ
  have h1 := mem_closure_convexHull_vectorFunctionals ρ τ hker hξ hφ
  have h2 : IsOpen {ψ : WeakDual ℂ A | ∀ a ∈ F, ‖φ a - ψ a‖ < ε} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun a _ ↦ isOpen_lt
      (continuous_const.sub (WeakDual.eval_continuous a)).norm continuous_const
  obtain ⟨ψ, hψ1, hψ2⟩ := mem_closure_iff.mp h1 _ h2 fun a _ ↦ by simpa using hε
  obtain ⟨J, hJ, w, z, hw, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hψ2
  choose i η hη hzη using hz
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun j ↦ i (e.symm j), fun j ↦ (√(w (e.symm j)) : ℂ) • η (e.symm j),
    ?_, fun a ha ↦ ?_⟩
  · rw [e.symm.sum_comp fun j ↦ ‖(√(w j) : ℂ) • η j‖ ^ 2, ← hw1]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw j)]
    exact mul_le_of_le_one_right (hw j) (pow_le_one₀ (norm_nonneg _) (hη j))
  · have h3 := hψ1 a ha
    rw [hφ, ← hsum] at h3
    refine lt_of_le_of_lt (le_of_eq ?_) h3
    congr 2
    rw [e.symm.sum_comp fun j ↦ ⟪(√(w j) : ℂ) • η j, ρ (i j) a ((√(w j) : ℂ) • η j)⟫_ℂ]
    let ev : WeakDual ℂ A →+ ℂ := ⟨⟨fun ψ ↦ ψ a, rfl⟩, fun _ _ ↦ rfl⟩
    refine Eq.trans ?_ (map_sum ev (fun j ↦ w j • z j) Finset.univ).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = w j • z j a
    rw [hzη, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
    rfl

end Separation

end Papers.PedersenFellMooreRanks
