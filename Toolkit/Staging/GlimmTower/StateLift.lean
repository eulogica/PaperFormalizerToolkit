module

public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Toolkit.Foundations.Operator.StarHomLift
public import Toolkit.Staging.CStarTensorNorms.StateExtension
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.VectorQuasiStates

/-!
# Lifting pure states from a dominated subquotient

Let B be a C*-subalgebra of A with a homomorphism π onto D, such that for each a in A and ε > 0 some
self-adjoint contraction h of B over the unit of D compresses a into the ε-neighbourhood of B. Then
each state φ of D has exactly one extension of φ ∘ π to a state of A. The extension is a continuous
function of φ, it is pure if φ is pure, and two extensions are conjugate by an element of A if and
only if the two states of D are vector functionals of the same representation. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator
open scoped InnerProductSpace

universe u v w

/-- [An isometric homomorphism i of B into A and a homomorphism π of B onto D](hyp:i,π) [form a
dominated subquotient](goal) if for each a in A and δ > 0 there are h and b in B, where h is a
self-adjoint contraction over the unit of D, with i(h) a i(h) within δ of i(b). -/
structure IsDominatedSubquotient {A : Type u} [CStarAlgebra A] {B : Type v} [CStarAlgebra B]
    {D : Type w} [CStarAlgebra D] (i : B →⋆ₐ[ℂ] A) (π : B →⋆ₐ[ℂ] D) : Prop where
  norm_map : ∀ b, ‖i b‖ = ‖b‖
  surjective : Function.Surjective π
  approx : ∀ a, ∀ δ > 0, ∃ h b, IsSelfAdjoint h ∧ ‖h‖ ≤ 1 ∧ π h = 1 ∧ ‖i h * a * i h - i b‖ ≤ δ

variable {A : Type u} [CStarAlgebra A] {B : Type v} [CStarAlgebra B] {D : Type w} [CStarAlgebra D]
  {i : B →⋆ₐ[ℂ] A} {π : B →⋆ₐ[ℂ] D}

/-- [A quasi-state f of A extends the composition of a functional φ of D with π](goal). -/
def IsLift (i : B →⋆ₐ[ℂ] A) (π : B →⋆ₐ[ℂ] D) (φ : WeakDual ℂ D) (f : WeakDual ℂ A) : Prop :=
  f ∈ quasiStateSpace A ∧ ∀ b, f (i b) = φ (π b)

/-- [An extension of a functional with the value one at the unit](hyp:hφ,hf) [has the value one at
the unit](goal). -/
lemma IsLift.apply_one {φ : WeakDual ℂ D} (hφ : φ 1 = 1) {f : WeakDual ℂ A}
    (hf : IsLift i π φ f) : f 1 = 1 := by
  have h1 := hf.2 1
  rwa [map_one i, map_one π, hφ] at h1

/-- [The value of an extension at a is within δ of the value of the state at a fixed element of
D](goal), which does not depend on the state. -/
lemma IsDominatedSubquotient.exists_approx (h : IsDominatedSubquotient i π) (a : A) {δ : ℝ}
    (hδ : 0 < δ) : ∃ x : D, ∀ φ f, φ 1 = 1 → IsLift i π φ f → ‖f a - φ x‖ ≤ δ := by
  obtain ⟨k, b, hk, hk1, hπ, hb⟩ := h.approx a δ hδ
  refine ⟨π b, fun φ f hφ hf ↦ ?_⟩
  have h1 : f (i k) = 1 := by rw [hf.2, hπ, hφ]
  have h2 := quasiState_conj_eq hf.1 ((h.norm_map k).trans_le hk1) h1 a
  rw [← map_star, hk.star_eq] at h2
  rw [← h2, ← hf.2, ← map_sub]
  exact (norm_quasiState_apply_le f hf.1 _).trans hb

/-- [Extensions of the same state](hyp:hf,hg) [are equal](goal). -/
lemma IsDominatedSubquotient.lift_unique (h : IsDominatedSubquotient i π) {φ : WeakDual ℂ D}
    (hφ : φ 1 = 1) {f g : WeakDual ℂ A} (hf : IsLift i π φ f) (hg : IsLift i π φ g) : f = g := by
  refine DFunLike.ext _ _ fun a ↦ eq_of_forall_dist_le fun δ hδ ↦ ?_
  obtain ⟨x, hx⟩ := h.exists_approx a (half_pos hδ)
  rw [dist_eq_norm, show f a - g a = (f a - φ x) - (g a - φ x) by abel]
  exact (norm_sub_le _ _).trans
    ((add_le_add (hx φ f hφ hf) (hx φ g hφ hg)).trans_eq (add_halves δ))

/-- [Each state](hyp:hφ,hφ1) [has an extension](goal). -/
lemma IsDominatedSubquotient.exists_lift (h : IsDominatedSubquotient i π) {φ : WeakDual ℂ D}
    (hφ : φ ∈ quasiStateSpace D) (hφ1 : φ 1 = 1) : ∃ f, IsLift i π φ f := by
  let T : B →ₗ[ℂ] A := i.toAlgHom.toLinearMap
  let ψ : B →ₗ[ℂ] ℂ := φ.toStrongDual.toLinearMap ∘ₗ π.toAlgHom.toLinearMap
  have hT (b : B) : T b = i b := rfl
  have hψ (b : B) : ψ b = φ (π b) := rfl
  obtain ⟨f, hf, hfT⟩ := exists_state_comp_eq T ψ (fun b ↦ by
    rw [hT, hψ, h.norm_map]
    exact (norm_quasiState_apply_le φ hφ _).trans
      (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom b)) (e := 1)
    (by rw [hT, map_one, star_one, mul_one]) (fun x ↦ by rw [hT, hT, map_one, one_mul, mul_one])
    (by rw [hψ, map_one, hφ1])
  exact ⟨f, hf, hfT⟩

/-- Let [f₁ be a quasi-state of A which vanishes at the elements of B over zero](hyp:hf₁,h0). Then
[f₁ extends some quasi-state of D](goal). -/
lemma IsDominatedSubquotient.exists_descent (h : IsDominatedSubquotient i π) {f₁ : WeakDual ℂ A}
    (hf₁ : f₁ ∈ quasiStateSpace A) (h0 : ∀ b, π b = 0 → f₁ (i b) = 0) :
    ∃ φ ∈ quasiStateSpace D, IsLift i π φ f₁ := by
  let T : B →ₗ[ℂ] D := π.toAlgHom.toLinearMap
  let ψ : B →ₗ[ℂ] ℂ := f₁.toStrongDual.toLinearMap ∘ₗ i.toAlgHom.toLinearMap
  have hT (b : B) : T b = π b := rfl
  have hψ (b : B) : ψ b = f₁ (i b) := rfl
  obtain ⟨g, hg1, hg⟩ := exists_dual_comp_eq T ψ fun b ↦ by
    obtain ⟨b', hb', hn⟩ := exists_apply_eq_norm_eq π.toNonUnitalStarAlgHom b
    have h1 : π b' = π b := hb'
    have h2 : f₁ (i b) = f₁ (i b') := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact h0 _ (by rw [map_sub, h1, sub_self])
    rw [hψ, hT, h2]
    refine (norm_quasiState_apply_le f₁ hf₁ _).trans ?_
    rw [h.norm_map]
    exact hn.le
  refine ⟨StrongDual.toWeakDual g, ⟨fun d ↦ ?_, hg1⟩, hf₁, fun b ↦ (hg b).symm⟩
  obtain ⟨b, rfl⟩ := h.surjective d
  have h1 : (StrongDual.toWeakDual g) (star (π b) * π b) = f₁ (star (i b) * i b) := by
    rw [← map_star, ← map_mul, ← map_star, ← map_mul]
    exact hg _
  rw [h1]
  exact hf₁.1 (i b)

/-- [The extension of a pure state](hyp:hφ,hf) [is pure](goal). -/
theorem IsDominatedSubquotient.isPureState_lift (h : IsDominatedSubquotient i π)
    {φ : WeakDual ℂ D} (hφ : IsPureState φ) (hφ1 : φ 1 = 1) {f : WeakDual ℂ A}
    (hf : IsLift i π φ f) : IsPureState f := by
  have hf1 : f 1 = 1 := hf.apply_one hφ1
  refine ⟨fun h0 ↦ ?_, hf.1, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
  · rw [h0] at hf1
    exact zero_ne_one hf1
  obtain ⟨s, t, hs, ht, hst, hfst⟩ := hseg
  have hval (a : A) : (s : ℂ) * f₁ a + (t : ℂ) * f₂ a = f a := by
    rw [← hfst]
    rfl
  -- Both parts vanish over zero.
  have key {g g' : WeakDual ℂ A} (hg : g ∈ quasiStateSpace A) (hg' : g' ∈ quasiStateSpace A)
      {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hv : ∀ a, (s : ℂ) * g a + (t : ℂ) * g' a = f a) (b : B)
      (hb : π b = 0) : g (i b) = 0 := by
    refine quasiState_apply_eq_zero_of_square_eq_zero g hg ?_
    have h1 : f (star (i b) * i b) = 0 := by
      rw [← map_star, ← map_mul, hf.2, map_mul, hb, mul_zero, map_zero]
    have h2 := congrArg Complex.re ((hv (star (i b) * i b)).trans h1)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at h2
    have h3 := (hg.1 (i b))
    have h4 := (hg'.1 (i b))
    refine Complex.ext ?_ h3.2
    rw [Complex.zero_re]
    nlinarith [mul_nonneg hs.le h3.1, mul_nonneg ht.le h4.1]
  obtain ⟨φ₁, hφ₁, hl₁⟩ := h.exists_descent hf₁ (key hf₁ hf₂ hs ht hval)
  obtain ⟨φ₂, hφ₂, hl₂⟩ := h.exists_descent hf₂ (key hf₂ hf₁ ht hs fun a ↦ by
    rw [add_comm]; exact hval a)
  have h1 : φ₁ = φ := by
    refine hφ.2.2 hφ₁ hφ₂ ⟨s, t, hs, ht, hst, DFunLike.ext _ _ fun d ↦ ?_⟩
    obtain ⟨b, rfl⟩ := h.surjective d
    rw [← hf.2, ← hval, hl₁.2, hl₂.2]
    rfl
  exact h.lift_unique hφ1 (h1 ▸ hl₁) hf

section Vector

variable {C : Type*} [NonUnitalCStarAlgebra C] {L : Type*} [NormedAddCommGroup L]
  [InnerProductSpace ℂ L] [CompleteSpace L] (τ : C →⋆ₙₐ[ℂ] (L →L[ℂ] L))

/-- [The vector functional of a vector τ(x)v is the vector functional of v conjugated by x](goal).
-/
lemma inner_conj (x y : C) (v : L) : ⟪τ x v, τ y (τ x v)⟫_ℂ = ⟪v, τ (star x * y * x) v⟫_ℂ := by
  rw [map_mul, map_mul, map_star, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- [The square of the norm of τ(x)v is the value of the vector functional at x*x](goal). -/
lemma norm_sq_apply (x : C) (v : L) : ((‖τ x v‖ ^ 2 : ℝ) : ℂ) = ⟪v, τ (star x * x) v⟫_ℂ := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow _ _

end Vector

/-- [If a state φ is conjugate to ψ by an element of D](hyp:hc), then [the extensions are conjugate
by an element of A](goal). -/
theorem IsDominatedSubquotient.exists_conj (h : IsDominatedSubquotient i π) {φ ψ : WeakDual ℂ D}
    (hφ1 : φ 1 = 1) {f g : WeakDual ℂ A} (hf : IsLift i π φ f) (hg : IsLift i π ψ g) {c : D}
    (hc : ∀ d, φ d = ψ (star c * d * c)) : ∃ c' : A, ∀ a, f a = g (star c' * a * c') := by
  obtain ⟨w, rfl⟩ := h.surjective c
  obtain ⟨ρ, ξ, -, hξ, -⟩ := exists_cyclicRepresentation_of_quasiState g hg.1
  let η := ρ.hom (i w) ξ
  have hη (a : A) : ⟪η, ρ.hom a η⟫_ℂ = g (star (i w) * a * i w) := by
    rw [← hξ]
    exact inner_conj ρ.hom (i w) a ξ
  have hηb (b : B) : ⟪η, ρ.hom (i b) η⟫_ℂ = φ (π b) := by
    rw [hη, ← map_star i, ← map_mul i, ← map_mul i, hg.2, hc, map_mul π, map_mul π, map_star π]
  have hη1 : ‖η‖ ^ 2 ≤ 1 := by
    have h1 : g (star (i w) * i w) = 1 := by
      have h2 := hη 1
      have h3 := hηb 1
      rw [mul_one] at h2
      rw [map_one i, map_one π, hφ1] at h3
      rw [← h2, h3]
    have h2 : ((‖η‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [norm_sq_apply, hξ, h1]
    exact (Complex.ofReal_eq_one.mp h2).le
  obtain ⟨f', hf', hv⟩ := ρ.exists_vectorQuasiState η 1 one_pos hη1
  have hf'' (a : A) : f' a = ⟪η, ρ.hom a η⟫_ℂ := by rw [← hv a, one_smul]
  refine ⟨i w, fun a ↦ ?_⟩
  rw [← hη, ← hf'']
  exact DFunLike.congr_fun (h.lift_unique hφ1 hf ⟨hf', fun b ↦ by rw [hf'', hηb]⟩) a

/-- [If the extensions of two states φ and ψ are conjugate by an element of A](hyp:hc), then [φ is a
vector functional of each representation of D in which ψ is one](goal). -/
theorem IsDominatedSubquotient.exists_vector (h : IsDominatedSubquotient i π) {φ ψ : WeakDual ℂ D}
    (hφ1 : φ 1 = 1) (hψ1 : ψ 1 = 1) {f g : WeakDual ℂ A} (hf : IsLift i π φ f)
    (hg : IsLift i π ψ g) {c : A} (hc : ∀ a, f a = g (star c * a * c)) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (σ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    {ζ : K} (hζ : ∀ d, ⟪ζ, σ d ζ⟫_ℂ = ψ d) : ∃ η : K, ∀ d, ⟪η, σ d η⟫_ℂ = φ d := by
  obtain ⟨ρ, ξ, hξn, hξ, -⟩ := exists_cyclicRepresentation_of_quasiState g hg.1
  let η := ρ.hom c ξ
  have hη (a : A) : ⟪η, ρ.hom a η⟫_ℂ = f a := by
    refine (inner_conj ρ.hom c a ξ).trans ?_
    rw [hξ, hc]
  -- Contractions over the unit fix the two vectors.
  have hfix {v : ρ.H} {l : A} (hv : ‖v‖ ≤ 1) (hl : ‖l‖ ≤ 1) (h1 : ⟪v, ρ.hom l v⟫_ℂ = 1) :
      ρ.hom l v = v := by
    have h2 : ‖ρ.hom l v‖ ≤ 1 := ((ρ.hom l).le_opNorm v).trans
      (mul_le_one₀ ((NonUnitalStarAlgHom.norm_apply_le ρ.hom l).trans hl) (norm_nonneg _) hv)
    have h3 : ‖v - ρ.hom l v‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ, h1]
      have h4 : ‖ρ.hom l v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
      have h5 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
      simp only [RCLike.one_re]
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))))).symm
  have hg1 : g 1 = 1 := hg.apply_one hψ1
  have hf1 : f 1 = 1 := hf.apply_one hφ1
  have hξ1 : ‖ξ‖ ≤ 1 := by
    have h1 : ‖ξ‖ ^ 2 ≤ 1 := hξn.trans_le hg.1.2
    nlinarith [norm_nonneg ξ]
  have h1η : ρ.hom 1 η = η := by
    change ρ.hom 1 (ρ.hom c ξ) = ρ.hom c ξ
    rw [← mul_apply_eq_comp, ← map_mul, one_mul]
  have hη1 : ‖η‖ ≤ 1 := by
    have h1 := hη 1
    rw [h1η, hf1, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖η‖ ^ 2 = 1 := Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1)
    nlinarith [norm_nonneg η]
  -- The vector η is a limit of vectors of the orbit of B.
  have happ (n : ℕ) : ∃ b : B, ‖η - ρ.hom (i b) ξ‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨k, b, hk, hk1, hπ, hb⟩ := h.approx c (1 / ((n : ℝ) + 1)) (by positivity)
    have hik : ‖i k‖ ≤ 1 := (h.norm_map k).trans_le hk1
    have h1 : ρ.hom (i k) ξ = ξ := hfix hξ1 hik (by rw [hξ, hg.2, hπ, hψ1])
    have h2 : ρ.hom (i k) η = η := hfix hη1 hik (by rw [hη, hf.2, hπ, hφ1])
    refine ⟨b, ?_⟩
    have h3 : η = ρ.hom (i k * c * i k) ξ := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1]
      exact h2.symm
    rw [h3, ← sub_apply, ← map_sub]
    calc _ ≤ ‖ρ.hom (i k * c * i k - i b)‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / ((n : ℝ) + 1)) * 1 := mul_le_mul
          ((NonUnitalStarAlgHom.norm_apply_le ρ.hom _).trans hb) hξ1 (norm_nonneg _)
          (by positivity)
      _ = _ := mul_one _
  choose b hb using happ
  have hlim : Filter.Tendsto (fun n ↦ ρ.hom (i (b n)) ξ) Filter.atTop (nhds η) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact hb n
  -- The orbit maps of B in the two representations have the same norms.
  have hnorm (x : B) : ‖σ (π x) ζ‖ = ‖ρ.hom (i x) ξ‖ := by
    have h1 : ((‖σ (π x) ζ‖ ^ 2 : ℝ) : ℂ) = ((‖ρ.hom (i x) ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_sq_apply, norm_sq_apply, hζ, hξ, ← map_star π, ← map_mul π, ← map_star i,
        ← map_mul i, hg.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h1)
  have hcau : CauchySeq fun n ↦ σ (π (b n)) ζ := by
    have h1 := hlim.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 := hN n hn
    rw [dist_eq_norm, ← sub_apply, ← map_sub, ← map_sub] at h2 ⊢
    rwa [hnorm]
  obtain ⟨η', hη'⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨η', fun d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := h.surjective d
  have h1 : Filter.Tendsto (fun n ↦ ⟪σ (π (b n)) ζ, σ (π x) (σ (π (b n)) ζ)⟫_ℂ) Filter.atTop
      (nhds ⟪η', σ (π x) η'⟫_ℂ) :=
    hη'.inner (((σ (π x)).continuous.tendsto _).comp hη')
  have h2 : Filter.Tendsto (fun n ↦ ⟪ρ.hom (i (b n)) ξ, ρ.hom (i x) (ρ.hom (i (b n)) ξ)⟫_ℂ)
      Filter.atTop (nhds ⟪η, ρ.hom (i x) η⟫_ℂ) :=
    hlim.inner (((ρ.hom (i x)).continuous.tendsto _).comp hlim)
  have h3 (n : ℕ) : ⟪σ (π (b n)) ζ, σ (π x) (σ (π (b n)) ζ)⟫_ℂ =
      ⟪ρ.hom (i (b n)) ξ, ρ.hom (i x) (ρ.hom (i (b n)) ξ)⟫_ℂ := by
    rw [inner_conj, inner_conj, hζ, hξ, ← map_star π, ← map_mul π, ← map_mul π, ← map_star i,
      ← map_mul i, ← map_mul i, hg.2]
  simp_rw [h3] at h1
  rw [tendsto_nhds_unique h1 h2, hη, hf.2]

end Toolkit.Staging.GlimmTower
