module

public import Toolkit.Staging.GlimmTower.StateLift

/-!
# Compressions of C*-algebras by decreasing projections

Let e₀ ≥ e₁ ≥ … be projections of a unital C*-algebra A, and let p be their infimum in the bidual.
We consider the case in which p A p is a C*-algebra D. This is expressed without the bidual by the
unital contraction Ψ of A onto D that corresponds to a ↦ p a p. The states of D are then the states
of A with the value one at all the projections. The state φ ∘ Ψ of A is pure if φ is pure, and two
states φ and ψ of D are vector states of the same representations if and only if this holds for the
states φ ∘ Ψ and ψ ∘ Ψ.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Filter Topology
open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator Toolkit.Staging.GlimmTower
open scoped InnerProductSpace

universe u v

/-- [A contraction Ψ of A onto a dense subspace of D and a sequence e of elements of A](hyp:Ψ,e)
[present D as the compression of A by the infimum of the sequence e](goal) if the e n are decreasing
projections with value one, their compressions approximate the norm of the values of Ψ, and they
connect factors to products of the values. -/
structure IsCompression {A : Type u} [CStarAlgebra A] {D : Type v} [CStarAlgebra D]
    (Ψ : A →L[ℂ] D) (e : ℕ → A) : Prop where
  norm_le : ∀ a, ‖Ψ a‖ ≤ ‖a‖
  map_one : Ψ 1 = 1
  map_star : ∀ a, Ψ (star a) = star (Ψ a)
  dense : DenseRange Ψ
  star_e : ∀ n, star (e n) = e n
  e_mul_e : ∀ n m, n ≤ m → e n * e m = e m
  map_e : ∀ n, Ψ (e n) = 1
  norm_compress : ∀ a, ∀ δ > 0, ∃ n, ‖e n * a * e n‖ ≤ ‖Ψ a‖ + δ
  tendsto_mul : ∀ a b, Tendsto (fun n ↦ Ψ (a * e n * b)) atTop (𝓝 (Ψ a * Ψ b))

namespace IsCompression

variable {A : Type u} [CStarAlgebra A] {D : Type v} [CStarAlgebra D] {Ψ : A →L[ℂ] D} {e : ℕ → A}

lemma norm_e_le (h : IsCompression Ψ e) (n : ℕ) : ‖e n‖ ≤ 1 := by
  have h1 : ‖e n‖ * ‖e n‖ = ‖e n‖ := by
    rw [← CStarRing.norm_star_mul_self, h.star_e, h.e_mul_e n n le_rfl]
  nlinarith [norm_nonneg (e n)]

lemma e_mul_e_of_le (h : IsCompression Ψ e) {n m : ℕ} (hnm : n ≤ m) : e m * e n = e m := by
  rw [← h.star_e m, ← h.star_e n, ← star_mul, h.e_mul_e n m hnm]

/-- [The composition of a functional φ with Ψ](goal). -/
noncomputable def pull (Ψ : A →L[ℂ] D) (φ : WeakDual ℂ D) : WeakDual ℂ A :=
  StrongDual.toWeakDual (φ.toStrongDual.comp Ψ)

lemma pull_apply (φ : WeakDual ℂ D) (a : A) : pull Ψ φ a = φ (Ψ a) := rfl

/-- [The composition of a state](hyp:hφ,hφ1) with Ψ [is a state](goal). -/
lemma pull_mem (h : IsCompression Ψ e) {φ : WeakDual ℂ D} (hφ : φ ∈ quasiStateSpace D)
    (hφ1 : φ 1 = 1) : pull Ψ φ ∈ quasiStateSpace A := by
  refine quasiState_mem_of_norm_le_one_apply_one_eq_one _ ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [one_mul]
    exact (norm_quasiState_apply_le φ hφ _).trans (h.norm_le a)
  · change φ (Ψ 1) = 1
    rw [h.map_one, hφ1]

/-- [The values of a state with value one at all the projections](hyp:hf,hfe) [are bounded by the
norms of the values of Ψ](goal). -/
lemma norm_apply_le (h : IsCompression Ψ e) {f : WeakDual ℂ A} (hf : f ∈ quasiStateSpace A)
    (hfe : ∀ n, f (e n) = 1) (a : A) : ‖f a‖ ≤ ‖Ψ a‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨n, hn⟩ := h.norm_compress a δ hδ
  have h1 := quasiState_conj_eq hf (h.norm_e_le n) (hfe n) a
  rw [h.star_e] at h1
  rw [← h1]
  exact (norm_quasiState_apply_le f hf _).trans hn

/-- [A state with value one at all the projections](hyp:hf,hf1,hfe) [is the composition of a state
with Ψ](goal). -/
lemma exists_eq_pull (h : IsCompression Ψ e) {f : WeakDual ℂ A} (hf : f ∈ quasiStateSpace A)
    (hf1 : f 1 = 1) (hfe : ∀ n, f (e n) = 1) : ∃ φ ∈ quasiStateSpace D, f = pull Ψ φ := by
  obtain ⟨φ, hφ, hφf⟩ := exists_state_comp_eq Ψ.toLinearMap f.toStrongDual.toLinearMap
    (fun a ↦ h.norm_apply_le hf hfe a) (e := 1)
    (by change star (Ψ 1) * Ψ 1 = Ψ 1; rw [h.map_one, star_one, mul_one])
    (fun a ↦ by change Ψ 1 * Ψ a * Ψ 1 = Ψ a; rw [h.map_one, one_mul, mul_one]) hf1
  exact ⟨φ, hφ, DFunLike.ext _ _ fun a ↦ (hφf a).symm⟩

/-- [The composition of a pure state](hyp:hφ) with Ψ [is pure](goal). -/
theorem isPureState_pull (h : IsCompression Ψ e) {φ : WeakDual ℂ D} (hφ : IsPureState φ)
    (hφ1 : φ 1 = 1) : IsPureState (pull Ψ φ) := by
  have h1 : pull Ψ φ 1 = 1 := by rw [pull_apply, h.map_one, hφ1]
  refine ⟨fun h0 ↦ ?_, h.pull_mem hφ.2.1 hφ1, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
  · rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨s, t, hs, ht, hst, hfst⟩ := hseg
  have hval (a : A) : (s : ℂ) * f₁ a + (t : ℂ) * f₂ a = φ (Ψ a) := by
    rw [← pull_apply, ← hfst]
    rfl
  -- Both parts have the value one where the sum has it.
  have key {g g' : WeakDual ℂ A} (hg : g ∈ quasiStateSpace A) (hg' : g' ∈ quasiStateSpace A)
      {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) {b : A} (hb : ‖b‖ ≤ 1)
      (hv : (s : ℂ) * g b + (t : ℂ) * g' b = 1) : g b = 1 := by
    have h2 : ‖g b‖ ≤ 1 := (norm_quasiState_apply_le g hg b).trans hb
    have h3 : ‖g' b‖ ≤ 1 := (norm_quasiState_apply_le g' hg' b).trans hb
    have h4 := congrArg Complex.re hv
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.one_re] at h4
    have h5 := (Complex.re_le_norm (g b)).trans h2
    have h6 := (Complex.re_le_norm (g' b)).trans h3
    have h7 : (g b).re = 1 := by nlinarith
    have h8 : ‖g b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
    rw [Complex.sq_norm, Complex.normSq_apply, h7] at h8
    refine Complex.ext h7 ?_
    rw [Complex.one_im]
    nlinarith
  have hone : ‖(1 : A)‖ ≤ 1 := by
    have h2 := CStarRing.norm_star_mul_self (x := (1 : A))
    rw [star_one, one_mul] at h2
    nlinarith [norm_nonneg (1 : A)]
  have hv1 : (s : ℂ) * f₁ 1 + (t : ℂ) * f₂ 1 = 1 := by rw [hval, h.map_one, hφ1]
  have hve (n : ℕ) : (s : ℂ) * f₁ (e n) + (t : ℂ) * f₂ (e n) = 1 := by rw [hval, h.map_e, hφ1]
  obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_eq_pull hf₁ (key hf₁ hf₂ hs ht hst hone hv1)
    fun n ↦ key hf₁ hf₂ hs ht hst (h.norm_e_le n) (hve n)
  obtain ⟨φ₂, hφ₂, rfl⟩ := h.exists_eq_pull hf₂
    (key hf₂ hf₁ ht hs (by rwa [add_comm]) hone (by rwa [add_comm]))
    fun n ↦ key hf₂ hf₁ ht hs (by rwa [add_comm]) (h.norm_e_le n) (by rw [add_comm]; exact hve n)
  have h2 : φ₁ = φ := by
    refine hφ.2.2 hφ₁ hφ₂ ⟨s, t, hs, ht, hst, ?_⟩
    refine DFunLike.coe_injective (h.dense.equalizer (map_continuous (s • φ₁ + t • φ₂))
      (map_continuous φ) (funext fun a ↦ ?_))
    exact hval a
  rw [h2]

/-- [The sequence of the values of Ψ at the elements a (e n) b (e n) c](goal) tends to the product
of the three values. -/
lemma tendsto_mul_mul (h : IsCompression Ψ e) (φ : WeakDual ℂ D) {z : ℂ} {a b c : A}
    (hz : ∀ n m, φ (Ψ (a * e n * b * e m * c)) = z) : φ (Ψ a * Ψ b * Ψ c) = z := by
  have h1 (n : ℕ) : φ (Ψ (a * e n * b) * Ψ c) = z := by
    refine tendsto_nhds_unique (((map_continuous φ).tendsto _).comp
      (h.tendsto_mul (a * e n * b) c)) ?_
    refine tendsto_const_nhds.congr fun m ↦ (hz n m).symm
  refine tendsto_nhds_unique (((map_continuous φ).tendsto _).comp
    ((h.tendsto_mul a b).mul_const (Ψ c))) ?_
  exact tendsto_const_nhds.congr fun n ↦ (h1 n).symm

/-- [If the compositions of two states with Ψ are conjugate by an element c of A](hyp:hc), then
[the states are conjugate by the value of Ψ at c](goal). -/
theorem conj_of_pull (h : IsCompression Ψ e) {φ ψ : WeakDual ℂ D} (hφ : φ ∈ quasiStateSpace D)
    (hφ1 : φ 1 = 1) {c : A} (hc : ∀ a, pull Ψ φ a = pull Ψ ψ (star c * a * c)) (d : D) :
    φ d = ψ (star (Ψ c) * d * Ψ c) := by
  have h1 (a : A) : φ (Ψ a) = ψ (star (Ψ c) * Ψ a * Ψ c) := by
    rw [← h.map_star]
    refine (h.tendsto_mul_mul ψ fun n m ↦ ?_).symm
    have h2 (b : A) (n : ℕ) : pull Ψ φ (e n * b) = pull Ψ φ b := by
      have h3 (b : A) := quasiState_conj_eq (h.pull_mem hφ hφ1) (h.norm_e_le n)
        ((pull_apply φ _).trans ((congrArg φ (h.map_e n)).trans hφ1)) b
      rw [← h3 b, ← h3 (e n * b), ← mul_assoc, h.e_mul_e n n le_rfl]
    have h2' (b : A) (n : ℕ) : pull Ψ φ (b * e n) = pull Ψ φ b := by
      have h3 (b : A) := quasiState_conj_eq (h.pull_mem hφ hφ1) (h.norm_e_le n)
        ((pull_apply φ _).trans ((congrArg φ (h.map_e n)).trans hφ1)) b
      rw [← h3 b, ← h3 (b * e n), h.star_e, mul_assoc, mul_assoc, h.e_mul_e n n le_rfl, ← mul_assoc]
    have h4 := hc (e n * a * e m)
    rw [h2', h2, pull_apply, pull_apply] at h4
    rw [h4]
    simp only [mul_assoc]
  have h2 : Continuous fun d ↦ ψ (star (Ψ c) * d * Ψ c) :=
    (map_continuous ψ).comp ((continuous_const.mul continuous_id).mul continuous_const)
  exact congrFun (h.dense.equalizer (map_continuous φ) h2 (funext h1)) d

/-- [If φ is conjugate to ψ by an element d of D](hyp:hd), then [the composition of φ with Ψ is a
vector functional of each representation in which the composition of ψ with Ψ is one](goal). -/
theorem exists_vector (h : IsCompression Ψ e) {φ ψ : WeakDual ℂ D} (hψ : ψ ∈ quasiStateSpace D)
    {d : D} (hd : ∀ x, φ x = ψ (star d * x * d)) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {ξ : H}
    (hξ : ∀ a, ⟪ξ, ρ a ξ⟫_ℂ = pull Ψ ψ a) : ∃ η : H, ∀ a, ⟪η, ρ a η⟫_ℂ = pull Ψ φ a := by
  -- The limit of the vectors of the compressed elements.
  have hlim (c : A) : ∃ η : H, Tendsto (fun n ↦ ρ (e n * c) ξ) atTop (𝓝 η) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_)
    have h1 : Tendsto (fun n ↦ (ψ (Ψ (star c * e n * c))).re) atTop
        (𝓝 (ψ (Ψ (star c) * Ψ c)).re) :=
      (Complex.continuous_re.tendsto _).comp
        (((map_continuous ψ).tendsto _).comp (h.tendsto_mul (star c) c))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h1.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 : ‖ρ (e n * c) ξ - ρ (e N * c) ξ‖ ^ 2 =
        (ψ (Ψ (star c * e N * c))).re - (ψ (Ψ (star c * e n * c))).re := by
      have h3 : ((‖ρ (e n * c) ξ - ρ (e N * c) ξ‖ ^ 2 : ℝ) : ℂ) =
          ψ (Ψ (star c * e N * c)) - ψ (Ψ (star c * e n * c)) := by
        rw [← sub_apply, ← map_sub, norm_sq_apply, hξ, pull_apply, ← map_sub,
          ← map_sub]
        congr 2
        have h4 : star (e n * c - e N * c) * (e n * c - e N * c) =
            star c * (e n * e n) * c - star c * (e n * e N) * c -
              (star c * (e N * e n) * c - star c * (e N * e N) * c) := by
          rw [star_sub, star_mul, star_mul, h.star_e, h.star_e]
          noncomm_ring
        rw [h4, h.e_mul_e n n le_rfl, h.e_mul_e N n hn, h.e_mul_e N N le_rfl, h.e_mul_e_of_le hn]
        abel
      have h5 := congrArg Complex.re h3
      rwa [Complex.ofReal_re, Complex.sub_re] at h5
    have h3 := hN n hn
    rw [Real.dist_eq] at h3
    have h4 := (neg_abs_le ((ψ (Ψ (star c * e n * c))).re - (ψ (Ψ (star c * e N * c))).re))
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [h2]
    linarith
  choose η hη using hlim
  -- The vector functionals of the limits.
  have hval (c a : A) : ⟪η c, ρ a (η c)⟫_ℂ = ψ (star (Ψ c) * Ψ a * Ψ c) := by
    have h2 (n m : ℕ) : ⟪ρ (e n * c) ξ, ρ a (ρ (e m * c) ξ)⟫_ℂ =
        ψ (Ψ (star c * e n * a * e m * c)) := by
      rw [← pull_apply, ← hξ, ← mul_apply_eq_comp, ← map_mul,
        show star c * e n * a * e m * c = star (e n * c) * (a * (e m * c)) by
          rw [star_mul, h.star_e]; simp only [mul_assoc], map_mul ρ (star _),
        StarHomClass.map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h3 (n : ℕ) : Tendsto (fun m ↦ ψ (Ψ (star c * e n * a * e m * c))) atTop
        (𝓝 (ψ (Ψ (star c * e n * a) * Ψ c))) :=
      ((map_continuous ψ).tendsto _).comp (h.tendsto_mul _ c)
    have h4 (n : ℕ) : ⟪ρ (e n * c) ξ, ρ a (η c)⟫_ℂ = ψ (Ψ (star c * e n * a) * Ψ c) := by
      refine tendsto_nhds_unique ?_ (h3 n)
      simp_rw [← h2]
      exact tendsto_const_nhds.inner (((ρ a).continuous.tendsto _).comp (hη c))
    have h5 : Tendsto (fun n ↦ ψ (Ψ (star c * e n * a) * Ψ c)) atTop
        (𝓝 (ψ (star (Ψ c) * Ψ a * Ψ c))) := by
      rw [← h.map_star]
      exact ((map_continuous ψ).tendsto _).comp ((h.tendsto_mul (star c) a).mul_const (Ψ c))
    refine tendsto_nhds_unique ?_ h5
    simp_rw [← h4]
    exact (hη c).inner tendsto_const_nhds
  have hsub (c c' : A) : ‖η c - η c'‖ ≤ ‖Ψ c - Ψ c'‖ := by
    have h1 : η c - η c' = η (c - c') := by
      refine tendsto_nhds_unique ((hη c).sub (hη c')) ((hη (c - c')).congr fun n ↦ ?_)
      rw [mul_sub, map_sub, sub_apply]
    have hone : ρ 1 (η (c - c')) = η (c - c') := by
      refine tendsto_nhds_unique (((ρ 1).continuous.tendsto _).comp (hη (c - c')))
        ((hη (c - c')).congr fun n ↦ ?_)
      rw [Function.comp_apply, ← mul_apply_eq_comp, ← map_mul, one_mul]
    have h2 := hval (c - c') 1
    rw [hone, h.map_one, mul_one, inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖η (c - c')‖ ^ 2 ≤ ‖Ψ (c - c')‖ ^ 2 := by
      have h4 : ‖((‖η (c - c')‖ : ℂ)) ^ 2‖ = ‖η (c - c')‖ ^ 2 := by
        rw [norm_pow, Complex.norm_real, norm_norm]
      rw [← h4]
      refine (congrArg norm h2).trans_le ((norm_quasiState_apply_le ψ hψ _).trans ?_)
      rw [CStarRing.norm_star_mul_self, sq]
    rw [h1, ← map_sub]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  -- Approximate the element of D by values.
  have hd' (n : ℕ) : ∃ c : A, ‖Ψ c - d‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp (h.dense d) (1 / ((n : ℝ) + 1))
      (by positivity)
    exact ⟨c, by rwa [dist_comm, dist_eq_norm] at hc⟩
  choose c hc using hd'
  have hcd : Tendsto (fun n ↦ Ψ (c n)) atTop (𝓝 d) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hc n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq fun n ↦ η (c n) := by
    have h1 := hcd.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2 := hN n hn
    rw [dist_eq_norm] at h2 ⊢
    exact (hsub _ _).trans_lt h2
  obtain ⟨ζ, hζ⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨ζ, fun a ↦ ?_⟩
  refine tendsto_nhds_unique (hζ.inner (((ρ a).continuous.tendsto _).comp hζ)) ?_
  rw [pull_apply, hd]
  have h1 : Tendsto (fun n ↦ ψ (star (Ψ (c n)) * Ψ a * Ψ (c n))) atTop
      (𝓝 (ψ (star d * Ψ a * d))) :=
    ((map_continuous ψ).tendsto _).comp
      (((((continuous_star.tendsto _).comp hcd)).mul_const _).mul hcd)
  exact h1.congr fun n ↦ (hval _ _).symm

end IsCompression

end Toolkit.Staging.NuclearCompressions
