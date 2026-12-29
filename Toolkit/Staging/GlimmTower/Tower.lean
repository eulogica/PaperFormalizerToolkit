module

public import Toolkit.Staging.GlimmTower.Step

/-!
# Glimm's tower of approximate matrix units

Let ρ be an irreducible representation of a unital C*-algebra without nonzero compact operators in
its range. The two steps of Glimm's construction give a sequence of self-adjoint contractions c(n),
each of them under the previous one, and elements u(n, t) for t < 2ⁿ such that the elements
u(n, s) c(n)² u(n, t)* behave like matrix units of size 2ⁿ, compatible with the embeddings of the
matrix algebras x ↦ x ⊗ 1. The compressions of a given element to the columns u(n, t) c(n) become
close to scalars. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open Toolkit.Foundations.Operator

universe u v

variable {A : Type u} [CStarAlgebra A]

/-- The conditions on the n-th stage of [the tower for a sequence a and errors ε](hyp:a,ε): [c is a
self-adjoint contraction](field:sa,norm_c), [the elements u(t) are contractions](field:norm_u), [the
columns u(t) c are orthogonal with the same square](field:orth), and [the compressions of the first
n elements of the sequence are close to multiples of c²](field:approx). -/
structure IsStage (a : ℕ → A) (ε : ℕ → ℝ) (n : ℕ) (c : A) (u : Fin (2 ^ n) → A) : Prop where
  sa : IsSelfAdjoint c
  norm_c : ‖c‖ ≤ 1
  norm_u : ∀ t, ‖u t‖ ≤ 1
  orth : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0
  approx : ∀ k < n, ∀ s t, ∃ l : ℂ, ‖c * (star (u s) * a k * u t) * c - l • (c * c)‖ ≤ ε n

/-- [A tower](goal) for [a sequence a, errors ε and bijections between Fin 2ⁿ × Fin 2 and Fin
2ⁿ⁺¹](hyp:a,ε,e). -/
structure IsTower (e : ∀ n : ℕ, Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))) (a : ℕ → A) (ε : ℕ → ℝ)
    (c v : ℕ → A) (u : ∀ n, Fin (2 ^ n) → A) : Prop where
  stage : ∀ n, IsStage a ε n (c n) (u n)
  ne_zero : ∀ n, c n ≠ 0
  under_c : ∀ n, Under (c n) (c (n + 1))
  under_v : ∀ n, Under (c n) (v n)
  u_zero : ∀ t, u 0 t = 1
  u_succ : ∀ n s j, u (n + 1) (e n (s, j)) = u n s * if j = 0 then 1 else v n

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

lemma Supports.ne_zero {c : A} (h : Supports ρ c) : c ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, hy0⟩ := h
  exact hy0 (by rw [← hy.1, zero_mul, map_zero])

/-- **Inductive step of the tower**: [a stage n whose element c acts as a unit on an element y with
ρ(y) ≠ 0](hyp:hs,hc) [extends to a stage n + 1 of the same kind](goal). -/
theorem exists_next_stage (hρ : IsIrreducibleAction ρ)
    (hcomp : ∀ a, IsCompactOperator (ρ a) → ρ a = 0) {a : ℕ → A} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {n : ℕ} (e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))) {c : A} {u : Fin (2 ^ n) → A}
    (hs : IsStage a ε n c u) (hc : Supports ρ c) :
    ∃ (v c' : A) (u' : Fin (2 ^ (n + 1)) → A), IsStage a ε (n + 1) c' u' ∧ Supports ρ c' ∧
      Under c c' ∧ Under c v ∧ ∀ s j, u' (e (s, j)) = u s * if j = 0 then 1 else v := by
  classical
  obtain ⟨v, c₁, hv, hv1, hc₁, hcc₁, hs₁, hvv, hcv⟩ := exists_first_step hρ hcomp hs.sa hc
  let w : Fin 2 → A := fun j ↦ if j = 0 then 1 else v
  let u' : Fin (2 ^ (n + 1)) → A := fun i ↦ u (e.symm i).1 * w (e.symm i).2
  have hw1 (j : Fin 2) : ‖w j‖ ≤ 1 := by
    simp only [w]
    split_ifs
    · rcases subsingleton_or_nontrivial A with h | h
      · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
      · exact CStarRing.norm_one.le
    · exact hv1
  let F : Finset A := (Finset.range (n + 1) ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    fun p : ℕ × Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)) ↦ star (u' p.2.1) * a p.1 * u' p.2.2
  obtain ⟨c', hc', hc'1, hcc', hs', happ⟩ := exists_second_step hρ hc₁ hs₁ F (hε (n + 1))
  have hcw (j : Fin 2) : c * (w j * c') = w j * c' := by
    simp only [w]
    split_ifs
    · rw [one_mul, (hcc₁.trans hcc').1]
    · rw [← mul_assoc, hv.1]
  have hwc (j : Fin 2) : c' * star (w j) * c = c' * star (w j) := by
    have h1 := congrArg star (hcw j)
    rwa [star_mul, star_mul, hc'.star_eq, hs.sa.star_eq] at h1
  have hcv' : c' * v = 0 := by rw [← hcc'.2, mul_assoc, hcv, mul_zero]
  have hvc' : star v * c' = 0 := by
    have h1 := congrArg star hcv'
    rwa [star_mul, hc'.star_eq, star_zero] at h1
  have hww (i j : Fin 2) : c' * star (w i) * (w j * c') = if i = j then c' * c' else 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp only [w, hi, hj, if_true, star_one, mul_one, one_mul]
    · rw [if_neg (by rw [hi]; exact fun h ↦ hj h.symm)]
      simp only [w, hi, hj, if_true, if_false, star_one, mul_one]
      rw [← mul_assoc, hcv', zero_mul]
    · rw [if_neg (by rw [hj]; exact hi)]
      simp only [w, hi, hj, if_true, if_false, one_mul]
      rw [mul_assoc, hvc', mul_zero]
    · rw [if_pos (by omega)]
      simp only [w, hi, hj, if_false]
      calc c' * star v * (v * c') = c' * (star v * v * (c₁ * c')) := by
            rw [hcc'.1]; simp only [mul_assoc]
        _ = c' * c' := by rw [← mul_assoc _ c₁, hvv, hcc'.1]
  refine ⟨v, c', u', ⟨hc', hc'1, fun t ↦ ?_, fun s t ↦ ?_, fun k hk s t ↦ ?_⟩, hs', hcc₁.trans hcc',
    hv, fun s j ↦ ?_⟩
  · exact (norm_mul_le _ _).trans (mul_le_one₀ (hs.norm_u _) (norm_nonneg _) (hw1 _))
  · obtain ⟨⟨s, i⟩, rfl⟩ := e.surjective s
    obtain ⟨⟨t, j⟩, rfl⟩ := e.surjective t
    simp only [u', Equiv.symm_apply_apply, star_mul]
    have h1 : c' * (star (w i) * star (u s) * (u t * w j)) * c' =
        c' * star (w i) * (c * (star (u s) * u t) * c) * (w j * c') := by
      calc c' * (star (w i) * star (u s) * (u t * w j)) * c' =
          c' * star (w i) * (star (u s) * u t) * (w j * c') := by simp only [mul_assoc]
        _ = c' * star (w i) * c * (star (u s) * u t) * (c * (w j * c')) := by rw [hwc, hcw]
        _ = _ := by simp only [mul_assoc]
    rw [h1, hs.orth]
    by_cases hst : s = t
    · have h2 : c' * star (w i) * (c * c) * (w j * c') = c' * star (w i) * (w j * c') := by
        calc c' * star (w i) * (c * c) * (w j * c') =
            c' * star (w i) * c * (c * (w j * c')) := by simp only [mul_assoc]
          _ = _ := by rw [hwc, hcw]
      rw [if_pos hst, h2, hww]
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hst, true_and]
    · rw [if_neg hst, mul_zero, zero_mul, if_neg]
      intro h2
      exact hst (Prod.mk.inj (e.injective h2)).1
  · exact happ _ (Finset.mem_image.mpr ⟨(k, s, t), by simpa using hk, rfl⟩)
  · simp only [u', w, Equiv.symm_apply_apply]

/-- **Glimm's tower**: let [ρ be an irreducible representation without nonzero compact operators in
its range](hyp:hρ,hcomp). For [each self-adjoint contraction c₀ which acts as a unit on an element y
with ρ(y) ≠ 0](hyp:hc₀,hc₁,hs), each sequence a and [positive errors ε](hyp:hε) there is [a tower
which starts with c₀](goal). -/
theorem exists_isTower (hρ : IsIrreducibleAction ρ)
    (hcomp : ∀ a, IsCompactOperator (ρ a) → ρ a = 0)
    (e : ∀ n : ℕ, Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))) (a : ℕ → A) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) {c₀ : A} (hc₀ : IsSelfAdjoint c₀) (hc₁ : ‖c₀‖ ≤ 1) (hs : Supports ρ c₀) :
    ∃ c v u, IsTower e a ε c v u ∧ c 0 = c₀ := by
  let P (n : ℕ) : Type u := {p : A × (Fin (2 ^ n) → A) // IsStage a ε n p.1 p.2 ∧ Supports ρ p.1}
  have hstep (n : ℕ) (p : P n) : ∃ (v : A) (q : P (n + 1)), Under p.1.1 q.1.1 ∧ Under p.1.1 v ∧
      ∀ s j, q.1.2 (e n (s, j)) = p.1.2 s * if j = 0 then 1 else v := by
    obtain ⟨v, c', u', h1, h2, h3, h4, h5⟩ := exists_next_stage hρ hcomp hε (e n) p.2.1 p.2.2
    exact ⟨v, ⟨(c', u'), h1, h2⟩, h3, h4, h5⟩
  choose V Q h1 h2 h3 using hstep
  have h0 : IsStage a ε 0 c₀ (fun _ : Fin (2 ^ 0) ↦ (1 : A)) := by
    refine ⟨hc₀, hc₁, fun _ ↦ ?_, fun s t ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    · rcases subsingleton_or_nontrivial A with h | h
      · rw [Subsingleton.elim (1 : A) 0, norm_zero]; exact zero_le_one
      · exact CStarRing.norm_one.le
    · have : Subsingleton (Fin (2 ^ 0)) := by rw [pow_zero]; infer_instance
      rw [if_pos (Subsingleton.elim s t), star_one, mul_one, mul_one]
  let p : ∀ n, P n := Nat.rec ⟨(c₀, fun _ ↦ 1), h0, hs⟩ Q
  exact ⟨fun n ↦ (p n).1.1, fun n ↦ V n (p n), fun n ↦ (p n).1.2,
    ⟨fun n ↦ (p n).2.1, fun n ↦ (p n).2.2.ne_zero, fun n ↦ h1 n (p n), fun n ↦ h2 n (p n),
      fun _ ↦ rfl, fun n ↦ h3 n (p n)⟩, rfl⟩

end Toolkit.Staging.GlimmTower
