module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Kaplansky's density theorem

Let S be a norm-closed \*-algebra of operators on a complex Hilbert space, with the identity. Every
contraction T in the strong closure of S is approximated on finitely many vectors by contractions
in S.

The strong closure is a norm-closed \*-algebra: this and the simultaneous approximation of an
operator and its adjoint come from one orthogonality argument in a finite sum of copies of the
space. For a contraction T in it let B = T(1 + √(1 - T\*T))⁻¹, so that T(1 + B\*B) = 2B. If A in S
is close to B on suitable vectors and A\* is close to B\*, the contraction 2(1 + AA\*)⁻¹A is close
to T.

The result is Theorem 4.3.3 in G. J. Murphy, *C\*-Algebras and Operator Theory* (1990); it is due to
I. Kaplansky, *A theorem on rings of operators*, Pacific J. Math. 1 (1951), 227–232.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Toolkit.Foundations.Operator

universe v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [An operator T](hyp:T) [is a strong limit of members of a set of operators](goal) if on finitely
many vectors it is approximated by them. -/
def IsStrongLimit (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ F : Finset H, ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, ∀ ξ ∈ F, ‖s ξ - T ξ‖ < ε

/-- [For a strong limit B](hyp:hB) of [a \*-algebra of operators](hyp:S), [some member approximates
B and its adjoint simultaneously on finitely many vectors](goal). -/
theorem IsStrongLimit.exists_approx_adjoint {S : StarSubalgebra ℂ (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (hB : IsStrongLimit (S : Set (H →L[ℂ] H)) B) (F : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ S, ∀ ξ ∈ F, ‖s ξ - B ξ‖ < ε ∧ ‖star s ξ - star B ξ‖ < ε := by
  classical
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ev : (H →L[ℂ] H) → PiLp 2 (fun _ : F ⊕ F ↦ H) := fun T ↦
    WithLp.toLp 2 (Sum.elim (fun ξ : F ↦ T ξ) (fun ξ : F ↦ star T ξ))
  let K : Submodule ℝ (PiLp 2 (fun _ : F ⊕ F ↦ H)) :=
    { carrier := ev '' (S : Set (H →L[ℂ] H))
      zero_mem' := ⟨0, S.zero_mem, by ext i; rcases i with i | i <;> simp [ev]⟩
      add_mem' := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        exact ⟨s + t, S.add_mem hs ht, by ext i; rcases i with i | i <;> simp [ev]⟩
      smul_mem' := by
        rintro r _ ⟨s, hs, rfl⟩
        refine ⟨(r : ℂ) • s, S.smul_mem hs _, ?_⟩
        ext i
        rcases i with i | i <;> simp [ev, star_smul] }
  have hK := Submodule.orthogonal_orthogonal_eq_closure (𝕜 := ℝ)
    (E := PiLp 2 (fun _ : F ⊕ F ↦ H)) (K := K)
  have hmem : ev B ∈ K.topologicalClosure := by
    rw [← hK, Submodule.mem_orthogonal]
    intro w hw
    have hw' (s : H →L[ℂ] H) (hs : s ∈ S) : ⟪ev s, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw _ ⟨s, hs, rfl⟩
    let q (T : H →L[ℂ] H) : ℝ := ∑ ξ : F, (⟪T ξ, w (.inl ξ)⟫_ℂ).re +
      ∑ ξ : F, (⟪T (w (.inr ξ)), (ξ : H)⟫_ℂ).re
    have hq (T : H →L[ℂ] H) : ⟪ev T, w⟫_ℝ = q T := by
      have h2 (ξ : F) : (⟪star T ξ, w (.inr ξ)⟫_ℂ).re = (⟪T (w (.inr ξ)), (ξ : H)⟫_ℂ).re := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
          ← inner_conj_symm, Complex.conj_re]
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [real_inner_eq_re_inner ℂ, q, ev, Sum.elim_inl, Sum.elim_inr, ← h2]
      rfl
    rw [real_inner_comm, hq]
    by_contra hne
    let M : ℝ := ∑ ξ : F, ‖w (.inl ξ)‖ + ∑ ξ : F, ‖(ξ : H)‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨s, hs, hsB⟩ := hB (F ∪ Finset.univ.image fun ξ : F ↦ w (.inr ξ)) (|q B| / M)
      (div_pos (abs_pos.mpr hne) hM)
    have h1 : q s = 0 := by rw [← hq]; exact hw' s hs
    have h2 : |q s - q B| ≤ |q B| / M * (M - 1) := by
      have h3 : q s - q B = ∑ ξ : F, (⟪s ξ - B ξ, w (.inl ξ)⟫_ℂ).re +
          ∑ ξ : F, (⟪s (w (.inr ξ)) - B (w (.inr ξ)), (ξ : H)⟫_ℂ).re := by
        simp only [q, inner_sub_left, Complex.sub_re, Finset.sum_sub_distrib]
        ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      have h4 : |∑ ξ : F, (⟪s ξ - B ξ, w (.inl ξ)⟫_ℂ).re| ≤
          ∑ ξ : F, |q B| / M * ‖w (.inl ξ)‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        exact mul_le_mul_of_nonneg_right
          (hsB ξ (Finset.mem_union_left _ ξ.2)).le (norm_nonneg _)
      have h5 : |∑ ξ : F, (⟪s (w (.inr ξ)) - B (w (.inr ξ)), (ξ : H)⟫_ℂ).re| ≤
          ∑ ξ : F, |q B| / M * ‖(ξ : H)‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        exact mul_le_mul_of_nonneg_right (hsB _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ ξ)))).le (norm_nonneg _)
      refine (add_le_add h4 h5).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      simp only [M]
      ring
    rw [h1, zero_sub, abs_neg] at h2
    have h6 : |q B| / M * (M - 1) = |q B| - |q B| / M := by field_simp
    have h7 : 0 < |q B| / M := div_pos (abs_pos.mpr hne) hM
    linarith
  obtain ⟨_, ⟨s, hs, rfl⟩, hsB⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨s, hs, fun ξ hξ ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at hsB
  have h1 (i : F ⊕ F) : ‖(ev s - ev B) i‖ < ε := (PiLp.norm_apply_le _ i).trans_lt hsB
  exact ⟨h1 (.inl ⟨ξ, hξ⟩), h1 (.inr ⟨ξ, hξ⟩)⟩

/-- [The strong limits of a \*-algebra of operators](hyp:S) [form a \*-algebra](goal). -/
def strongClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | IsStrongLimit (S : Set (H →L[ℂ] H)) T}
  add_mem' := by
    classical
    intro T T' hT hT' F ε hε
    obtain ⟨s, hs, h1⟩ := hT F (ε / 2) (by positivity)
    obtain ⟨s', hs', h2⟩ := hT' F (ε / 2) (by positivity)
    refine ⟨s + s', S.add_mem hs hs', fun ξ hξ ↦ ?_⟩
    have h3 : (s + s') ξ - (T + T') ξ = (s ξ - T ξ) + (s' ξ - T' ξ) := by
      simp only [add_apply]; abel
    rw [h3]
    linarith [norm_add_le (s ξ - T ξ) (s' ξ - T' ξ), h1 ξ hξ, h2 ξ hξ]
  mul_mem' := by
    classical
    intro T T' hT hT' F ε hε
    obtain ⟨s, hs, h1⟩ := hT (F.image T') (ε / 2) (by positivity)
    obtain ⟨s', hs', h2⟩ := hT' F (ε / (2 * (‖s‖ + 1))) (by positivity)
    refine ⟨s * s', S.mul_mem hs hs', fun ξ hξ ↦ ?_⟩
    have h3 : (s * s') ξ - (T * T') ξ = s (s' ξ - T' ξ) + (s (T' ξ) - T (T' ξ)) := by
      simp only [mul_apply_eq_comp, map_sub]; abel
    have h4 : ‖s (s' ξ - T' ξ)‖ ≤ ε / 2 := by
      refine (s.le_opNorm _).trans ?_
      have h5 : ‖s‖ * ‖s' ξ - T' ξ‖ ≤ (‖s‖ + 1) * (ε / (2 * (‖s‖ + 1))) :=
        mul_le_mul (by linarith) (h2 ξ hξ).le (norm_nonneg _) (by positivity)
      refine h5.trans (le_of_eq ?_)
      field_simp
    rw [h3]
    linarith [norm_add_le (s (s' ξ - T' ξ)) (s (T' ξ) - T (T' ξ)),
      h1 (T' ξ) (Finset.mem_image_of_mem _ hξ)]
  algebraMap_mem' := fun r F ε hε ↦
    ⟨algebraMap ℂ _ r, S.algebraMap_mem r, by simpa using fun _ _ ↦ hε⟩
  star_mem' := by
    intro T hT F ε hε
    obtain ⟨s, hs, h1⟩ := IsStrongLimit.exists_approx_adjoint hT F hε
    exact ⟨star s, star_mem hs, fun ξ hξ ↦ (h1 ξ hξ).2⟩

lemma mem_strongClosure {S : StarSubalgebra ℂ (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ strongClosure S ↔ IsStrongLimit (S : Set (H →L[ℂ] H)) T := Iff.rfl

/-- [The strong closure](hyp:S) [is closed in the norm](goal). -/
lemma isClosed_strongClosure (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    IsClosed (strongClosure S : Set (H →L[ℂ] H)) := by
  rw [← closure_subset_iff_isClosed]
  intro T hT F ε hε
  let M : ℝ := ∑ ξ ∈ F, ‖ξ‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨T', hT', hd⟩ := Metric.mem_closure_iff.mp hT (ε / (2 * M)) (by positivity)
  obtain ⟨s, hs, h1⟩ := hT' F (ε / 2) (by positivity)
  refine ⟨s, hs, fun ξ hξ ↦ ?_⟩
  have h2 : ‖T' ξ - T ξ‖ ≤ ε / 2 := by
    rw [← sub_apply]
    refine ((T' - T).le_opNorm ξ).trans ?_
    have h3 : ‖ξ‖ ≤ M := by
      have := Finset.single_le_sum (f := fun ξ : H ↦ ‖ξ‖) (fun _ _ ↦ norm_nonneg _) hξ
      simp only [M]; linarith
    rw [dist_comm, dist_eq_norm] at hd
    refine (mul_le_mul hd.le h3 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h4 : s ξ - T ξ = (s ξ - T' ξ) + (T' ξ - T ξ) := by abel
  rw [h4]
  linarith [norm_add_le (s ξ - T' ξ) (T' ξ - T ξ), h1 ξ hξ]

/-- The function (1 + √(1 - t))⁻¹. -/
noncomputable def halfTransform (t : ℝ) : ℝ := (1 + √(1 - t))⁻¹

lemma one_add_sqrt_pos (t : ℝ) : 0 < 1 + √(1 - t) := by positivity

lemma continuous_halfTransform : Continuous halfTransform :=
  (by fun_prop : Continuous fun t : ℝ ↦ 1 + √(1 - t)).inv₀ fun t ↦ (one_add_sqrt_pos t).ne'

lemma one_add_mul_halfTransform {t : ℝ} (ht : t ≤ 1) :
    1 + halfTransform t * t * halfTransform t = 2 * halfTransform t := by
  have h1 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have h2 := (one_add_sqrt_pos t).ne'
  rw [halfTransform]
  field_simp
  nlinarith

/-- The function (1 + |t|)⁻¹. -/
noncomputable def absResolvent (t : ℝ) : ℝ := (1 + |t|)⁻¹

lemma one_add_abs_pos (t : ℝ) : 0 < 1 + |t| := by positivity

lemma continuous_absResolvent : Continuous absResolvent :=
  (by fun_prop : Continuous fun t : ℝ ↦ 1 + |t|).inv₀ fun t ↦ (one_add_abs_pos t).ne'

/-- **Kaplansky's density theorem**: [a contraction T](hyp:hT1) in [the strong closure](hyp:hT) of
[a norm-closed \*-algebra of operators](hyp:hS) [is approximated on finitely many vectors by
contractions of the algebra](goal). -/
theorem exists_norm_le_one_approx {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hS : IsClosed (S : Set (H →L[ℂ] H))) {T : H →L[ℂ] H} (hT1 : ‖T‖ ≤ 1)
    (hT : IsStrongLimit (S : Set (H →L[ℂ] H)) T) (F : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ S, ‖s‖ ≤ 1 ∧ ∀ ξ ∈ F, ‖s ξ - T ξ‖ < ε := by
  classical
  -- The operator B with T(1 + B*B) = 2B.
  let P : H →L[ℂ] H := star T * T
  have hP : IsSelfAdjoint P := .star_mul_self T
  have hPs (t : ℝ) (ht : t ∈ spectrum ℝ P) : t ≤ 1 := by
    have h1 := IsometricContinuousFunctionalCalculus.norm_spectrum_le P ht hP
    rw [CStarRing.norm_star_mul_self, Real.norm_eq_abs] at h1
    nlinarith [le_abs_self t, norm_nonneg T]
  let G : H →L[ℂ] H := cfc halfTransform P
  have hGc := continuous_halfTransform
  have hG : star G = G := (cfc_predicate halfTransform P : IsSelfAdjoint _).star_eq
  have hTmem : T ∈ strongClosure S := hT
  have hGmem : G ∈ strongClosure S := by
    have := isClosed_strongClosure S
    exact cfc_mem (𝕜' := ℂ) (s := strongClosure S) halfTransform
      (mul_mem (star_mem hTmem) hTmem)
  let B : H →L[ℂ] H := T * G
  have hBmem : B ∈ strongClosure S := (strongClosure S).mul_mem hTmem hGmem
  have hB : 1 + star B * B = 2 • G := by
    have h1 : star B * B = G * P * G := by simp only [B, P, star_mul, hG, mul_assoc]
    have h2 : G * P * G = cfc (fun t ↦ halfTransform t * t * halfTransform t) P := by
      rw [cfc_mul (fun t ↦ halfTransform t * t) halfTransform P, cfc_mul halfTransform
        (fun t ↦ t) P, cfc_id' ℝ P]
    have h3 : 2 • G = cfc (fun t ↦ 1 + halfTransform t * t * halfTransform t) P := by
      rw [two_smul, ← cfc_add P halfTransform halfTransform]
      refine cfc_congr fun t ht ↦ ?_
      simp only [one_add_mul_halfTransform (hPs t ht)]
      ring
    rw [h1, h2, h3, cfc_const_add (1 : ℝ) _ P]
    simp
  let G' : H →L[ℂ] H := cfc (fun t : ℝ ↦ 1 + √(1 - t)) P
  have hGG : G * G' = 1 := by
    rw [← cfc_mul halfTransform (fun t : ℝ ↦ 1 + √(1 - t)) P, ← cfc_const_one ℝ P]
    exact cfc_congr fun t _ ↦ inv_mul_cancel₀ (one_add_sqrt_pos t).ne'
  let η (ξ : H) : H := (2⁻¹ : ℂ) • G' ξ
  have hη (ξ : H) : (1 + star B * B) (η ξ) = ξ := by
    rw [hB]
    have h1 : (2 • G) (η ξ) = (G * G') ξ := by
      rw [two_smul, add_apply, mul_apply_eq_comp, ← two_smul ℂ, ← map_smul, smul_smul]
      norm_num
    rw [h1, hGG, one_apply_eq_self]
  have hTξ (ξ : H) : T ξ = (2 : ℂ) • B (η ξ) := by
    have h1 : T * (1 + star B * B) = (2 : ℂ) • B := by
      rw [hB, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ]
      rfl
    conv_lhs => rw [← hη ξ]
    rw [← mul_apply_eq_comp, h1, smul_apply]
  -- An operator A in S close to B, with A* close to B*.
  obtain ⟨A, hA, hAB⟩ := IsStrongLimit.exists_approx_adjoint (mem_strongClosure.mp hBmem)
    (F.image η ∪ F.image fun ξ ↦ B (η ξ)) (ε := ε / 4) (by positivity)
  let Q : H →L[ℂ] H := A * star A
  have hQ : IsSelfAdjoint Q := .mul_star_self A
  have hQs (t : ℝ) (ht : t ∈ spectrum ℝ Q) : 0 ≤ t :=
    spectrum_nonneg_of_nonneg (mul_star_self_nonneg A) ht
  have hk := continuous_absResolvent
  let N : H →L[ℂ] H := cfc absResolvent Q
  have hN : star N = N := (cfc_predicate absResolvent Q : IsSelfAdjoint _).star_eq
  have hNmem : N ∈ S := cfc_mem (𝕜' := ℂ) (s := S) (hs := hS) absResolvent
    (mul_mem hA (star_mem hA))
  have hN1 : N * (1 + Q) = 1 := by
    have h1 : 1 + Q = cfc (fun t : ℝ ↦ 1 + t) Q := by
      rw [cfc_const_add (1 : ℝ) (fun t ↦ t) Q, cfc_id' ℝ Q]
      simp
    rw [h1, ← cfc_mul absResolvent (fun t ↦ 1 + t) Q, ← cfc_const_one ℝ Q]
    refine cfc_congr fun t ht ↦ ?_
    simp only [absResolvent]
    rw [abs_of_nonneg (hQs t ht)]
    exact inv_mul_cancel₀ (by have := hQs t ht; positivity)
  have hNn : ‖N‖ ≤ 1 := norm_cfc_le zero_le_one fun t _ ↦ by
    rw [Real.norm_eq_abs, absResolvent, abs_of_pos (inv_pos.mpr (one_add_abs_pos t))]
    exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  let C : H →L[ℂ] H := (2 : ℂ) • (N * A)
  have hCn : ‖C‖ ≤ 1 := by
    have h1 : C * star C = cfc (fun t ↦ 4 * (absResolvent t * t * absResolvent t)) Q := by
      rw [cfc_const_mul (4 : ℝ) (fun t ↦ absResolvent t * t * absResolvent t) Q,
        cfc_mul (fun t ↦ absResolvent t * t) absResolvent Q, cfc_mul absResolvent (fun t ↦ t) Q,
        cfc_id' ℝ Q]
      simp only [C, Q, star_smul, star_mul, hN, smul_mul_smul_comm, mul_assoc]
      rw [← Complex.coe_smul]
      congr 1
      norm_num
    have h2 : ‖C‖ * ‖C‖ ≤ 1 := by
      rw [← CStarRing.norm_self_mul_star, h1]
      refine norm_cfc_le zero_le_one fun t ht ↦ ?_
      have h3 := hQs t ht
      simp only [absResolvent]
      rw [abs_of_nonneg h3, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [show 4 * ((1 + t)⁻¹ * t * (1 + t)⁻¹) = 4 * t / (1 + t) ^ 2 by field_simp]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (1 - t)]
    nlinarith [norm_nonneg C]
  refine ⟨C, S.smul_mem (S.mul_mem hNmem hA) _, hCn, fun ξ hξ ↦ ?_⟩
  have h1 : C ξ - T ξ = (2 : ℂ) • N (A (η ξ) - B (η ξ)) +
      C (star B (B (η ξ)) - star A (B (η ξ))) := by
    have h2 : C ξ = C (η ξ) + C (star B (B (η ξ))) := by
      conv_lhs => rw [← hη ξ]
      simp
    have h3 : B (η ξ) = N (B (η ξ)) + N (A (star A (B (η ξ)))) := by
      have h4 := congrArg (fun R : H →L[ℂ] H ↦ R (B (η ξ))) hN1
      simpa [Q, mul_add] using h4.symm
    have h4 : (2 : ℂ) • B (η ξ) = (2 : ℂ) • N (B (η ξ)) + (2 : ℂ) • N (A (star A (B (η ξ)))) := by
      rw [← smul_add, ← h3]
    rw [h2, hTξ ξ, h4]
    simp only [C, smul_apply, mul_apply_eq_comp, map_sub, smul_sub]
    abel
  have h2 := hAB (η ξ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hξ))
  have h3 := hAB (B (η ξ)) (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun ξ ↦ B (η ξ)) hξ))
  have h4 : ‖(2 : ℂ) • N (A (η ξ) - B (η ξ))‖ ≤ 2 * (ε / 4) := by
    rw [norm_smul]
    have h5 := (N.le_opNorm (A (η ξ) - B (η ξ))).trans
      (mul_le_mul hNn h2.1.le (norm_nonneg _) zero_le_one)
    simpa using h5
  have h5 : ‖C (star B (B (η ξ)) - star A (B (η ξ)))‖ ≤ ε / 4 := by
    refine (C.le_opNorm _).trans ?_
    have h6 := h3.2.le
    rw [norm_sub_rev] at h6
    simpa using mul_le_mul hCn h6 (norm_nonneg _) zero_le_one
  rw [h1]
  linarith [norm_add_le ((2 : ℂ) • N (A (η ξ) - B (η ξ)))
    (C (star B (B (η ξ)) - star A (B (η ξ))))]

end Toolkit.Foundations.Operator
