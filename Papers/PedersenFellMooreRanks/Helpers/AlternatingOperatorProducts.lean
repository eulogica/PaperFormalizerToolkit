module

public import Papers.PedersenFellMooreRanks.Helpers.Representations
public import Toolkit.Foundations.Operator.IrreducibleDensity
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Alternating sums of products of operators

For elements x₁, …, x_N of an algebra let S(x₁, …, x_N) be the sum over all permutations σ of
sign(σ) x_σ(1) ⋯ x_σ(N). It vanishes identically in an algebra of dimension less than N. In the
algebra of the bounded operators on an infinite-dimensional Hilbert space it does not vanish
identically, for any N. If a set of operators spans a self-adjoint algebra that contains the
identity and has no closed invariant subspaces other than zero and the whole space, and if S
vanishes on this set, then it vanishes on all bounded operators, and so the space is finite
dimensional.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

/-- For [a number N of factors](hyp:N), the [alternating sum of products](goal) sends x₁, …, x_N
to the sum over the permutations σ of sign(σ) x_σ(1) ⋯ x_σ(N). -/
noncomputable def alternatingProduct (N : ℕ) (A : Type v) [Ring A] [Algebra ℂ A] :
    A [⋀^Fin N]→ₗ[ℂ] A :=
  MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ N A)

/-- [The alternating sum of products is the signed sum over all permutations](goal). -/
lemma alternatingProduct_apply {N : ℕ} {A : Type v} [Ring A] [Algebra ℂ A] (x : Fin N → A) :
    alternatingProduct N A x =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • (List.ofFn fun i ↦ x (σ i)).prod := by
  rw [alternatingProduct, MultilinearMap.alternatization_apply]
  rfl

/-- [In an algebra of dimension less than the number of factors](hyp:hN), [the alternating sum of
products vanishes](goal). -/
lemma alternatingProduct_eq_zero_of_finrank_lt {N : ℕ} {A : Type v} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (hN : Module.finrank ℂ A < N) (x : Fin N → A) :
    alternatingProduct N A x = 0 := by
  refine AlternatingMap.map_linearDependent _ x fun h ↦ ?_
  have h1 := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  omega

section Units

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For [a sequence of vectors e](hyp:e), the [shift unit](goal) with index i is the operator that
sends v to ⟨e(i+1), v⟩ e(i). -/
noncomputable def shiftUnit (e : ℕ → E) (i : ℕ) : E →L[ℂ] E :=
  (innerSL ℂ (e (i + 1))).smulRight (e i)

/-- [The value of a shift unit](goal). -/
lemma shiftUnit_apply (e : ℕ → E) (i : ℕ) (v : E) : shiftUnit e i v = ⟪e (i + 1), v⟫_ℂ • e i := rfl

/-- [For an orthonormal sequence](hyp:he), [a product of shift units annihilates the vector e(m),
unless its indices are consecutive numbers that end in m - 1](goal). -/
lemma shiftUnit_prod_apply {e : ℕ → E} (he : Orthonormal ℂ e) (m : ℕ) (l : List ℕ) :
    (l.map (shiftUnit e)).prod (e m) = 0 ∨
      (l.map (shiftUnit e)).prod (e m) = e (m - l.length) ∧ l.length ≤ m ∧
        ∀ (j : ℕ) (hj : j < l.length), l[j] + (l.length - j) = m := by
  induction l with
  | nil => exact Or.inr ⟨by simp, by simp, fun j hj ↦ by simp at hj⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rcases ih with h | ⟨h, hl, hj⟩
    · exact Or.inl (by rw [h, map_zero])
    · rw [h, shiftUnit_apply]
      by_cases ha : a + 1 = m - l.length
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [← ha, inner_self_eq_norm_sq_to_K, he.1]
          have h1 : m - (a :: l).length = a := by rw [List.length_cons]; omega
          rw [h1]
          simp
        · rw [List.length_cons]; omega
        · rintro (_ | j) hj'
          · rw [List.length_cons, List.getElem_cons_zero]; omega
          · have h1 := hj j (by rw [List.length_cons] at hj'; omega)
            rw [List.length_cons, List.getElem_cons_succ]
            omega
      · exact Or.inl (by rw [he.2 ha, zero_smul])

/-- [For an orthonormal sequence](hyp:he), [the product of the first N shift units sends e(N) to
e(0)](goal). -/
lemma shiftUnit_prod_range {e : ℕ → E} (he : Orthonormal ℂ e) (N : ℕ) :
    ((List.range N).map (shiftUnit e)).prod (e N) = e 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp, shiftUnit_apply, inner_self_eq_norm_sq_to_K, he.1]
    simpa using ih

/-- [For an orthonormal sequence](hyp:he), [the alternating sum of the products of N shift units
is not zero](goal). -/
lemma alternatingProduct_shiftUnit_ne_zero {e : ℕ → E} (he : Orthonormal ℂ e) (N : ℕ) :
    alternatingProduct N (E →L[ℂ] E) (fun i ↦ shiftUnit e i) ≠ 0 := by
  intro h0
  have h1 : ∀ σ : Equiv.Perm (Fin N), σ ≠ 1 →
      (List.ofFn fun i ↦ shiftUnit e (σ i)).prod (e N) = 0 := by
    intro σ hσ
    have h2 : (List.ofFn fun i ↦ shiftUnit e (σ i)) =
        (List.ofFn fun i ↦ (σ i : ℕ)).map (shiftUnit e) := by
      rw [List.map_ofFn]
      rfl
    rw [h2]
    rcases shiftUnit_prod_apply he N (List.ofFn fun i ↦ (σ i : ℕ)) with h | ⟨-, -, h⟩
    · exact h
    · refine absurd (Equiv.ext fun i ↦ Fin.ext ?_) hσ
      have h3 := h i (by rw [List.length_ofFn]; exact i.2)
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.eta] at h3
      have := i.2
      change (σ i : ℕ) = i
      omega
  have h2 := congrArg (fun T : E →L[ℂ] E ↦ T (e N)) h0
  have h3 : (List.ofFn fun i : Fin N ↦ shiftUnit e i) = (List.range N).map (shiftUnit e) := by
    refine List.ext_getElem (by simp) fun j hj hj' ↦ ?_
    simp
  simp only [alternatingProduct_apply, sum_apply, zero_apply] at h2
  rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ by
    rw [Units.smul_def, smul_apply, h1 σ hσ, smul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Equiv.Perm.sign_one, one_smul] at h2
  change (List.ofFn fun i : Fin N ↦ shiftUnit e i).prod (e N) = 0 at h2
  rw [h3, shiftUnit_prod_range he] at h2
  exact he.ne_zero 0 h2

end Units

section Density

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- [An infinite-dimensional Hilbert space](hyp:hE) [contains an orthonormal sequence](goal). -/
lemma exists_orthonormal_sequence (hE : ¬ FiniteDimensional ℂ E) :
    ∃ e : ℕ → E, Orthonormal ℂ e := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  have hw : Infinite w := by
    by_contra h
    have := not_infinite_iff_finite.mp h
    have := Fintype.ofFinite w
    exact hE (b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  exact ⟨fun n ↦ b (Infinite.natEmbedding w n),
    b.orthonormal.comp _ (Infinite.natEmbedding w).injective⟩

/-- [If a set M of operators contains the identity](hyp:h1), [is closed under
products](hyp:hmul) [and adjoints](hyp:hstar), and [has no closed invariant subspaces other than
zero and the whole space](hyp:hirr), then [every bounded operator can be approximated on finitely
many vectors by linear combinations of members of M](goal). -/
lemma exists_span_norm_sub_lt [Nontrivial E] {M : Set (E →L[ℂ] E)} (h1 : 1 ∈ M)
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) (hstar : ∀ x ∈ M, star x ∈ M)
    (hirr : ∀ V : Submodule ℂ E, IsClosed (V : Set E) → (∀ x ∈ M, ∀ ξ ∈ V, x ξ ∈ V) →
      V = ⊥ ∨ V = ⊤)
    {ι : Type*} [Finite ι] (X : E →L[ℂ] E) (v : ι → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Submodule.span ℂ M, ∀ i, ‖s (v i) - X (v i)‖ < ε := by
  classical
  let S : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E) :=
    { Submodule.span ℂ M with
      mul_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction₂ (p := fun x y _ _ ↦ x * y ∈ Submodule.span ℂ M)
          (fun x y hx hy ↦ Submodule.subset_span (hmul x hx y hy)) ?_ ?_ ?_ ?_ ?_ ?_ hx hy
        · intro y _; rw [zero_mul]; exact zero_mem _
        · intro x _; rw [mul_zero]; exact zero_mem _
        · intro x y z _ _ _ h h'; rw [add_mul]; exact add_mem h h'
        · intro x y z _ _ _ h h'; rw [mul_add]; exact add_mem h h'
        · intro r x y _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
        · intro r x y _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
      star_mem' := fun {x} hx ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ star x ∈ Submodule.span ℂ M)
          (fun x hx ↦ Submodule.subset_span (hstar x hx)) ?_ ?_ ?_ hx
        · rw [star_zero]; exact zero_mem _
        · intro x y _ _ h h'; rw [star_add]; exact add_mem h h'
        · intro r x _ h; rw [star_smul]; exact Submodule.smul_mem _ _ h }
  have hS (x : E →L[ℂ] E) : x ∈ S ↔ x ∈ Submodule.span ℂ M := Iff.rfl
  let D := S.topologicalClosure
  have : IsClosed (D : Set (E →L[ℂ] E)) := S.isClosed_topologicalClosure
  have hMD {x : E →L[ℂ] E} (hx : x ∈ M) : x ∈ D :=
    S.le_topologicalClosure ((hS x).mpr (Submodule.subset_span hx))
  let ρ : D →⋆ₙₐ[ℂ] (E →L[ℂ] E) := NonUnitalStarSubalgebraClass.subtype D
  have hρ : Toolkit.Foundations.Operator.IsIrreducibleAction ρ :=
    ⟨⟨⟨1, hMD h1⟩, one_ne_zero⟩, fun V hV hinv ↦
      hirr V hV fun x hx ξ hξ ↦ hinv ⟨x, hMD hx⟩ ξ hξ⟩
  obtain ⟨a, ha⟩ := hρ.exists_norm_sub_lt X v (half_pos hε)
  have := Fintype.ofFinite ι
  let C : ℝ := 1 + ∑ i, ‖v i‖
  have hC : 0 < C := by positivity
  obtain ⟨s, hs, hsa⟩ := Metric.mem_closure_iff.mp a.2 (ε / 2 / C) (by positivity)
  refine ⟨s, (hS s).mp hs, fun i ↦ ?_⟩
  have h2 : ‖s (v i) - a.1 (v i)‖ ≤ ε / 2 := by
    have h3 : ‖v i‖ ≤ C := by
      have := Finset.single_le_sum (f := fun i ↦ ‖v i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
      simp only [C]
      linarith
    calc ‖s (v i) - a.1 (v i)‖ = ‖(s - a.1) (v i)‖ := rfl
      _ ≤ ‖s - a.1‖ * ‖v i‖ := (s - a.1).le_opNorm _
      _ ≤ ε / 2 / C * C := by
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
          rw [← dist_eq_norm, dist_comm]
          exact hsa.le
      _ = ε / 2 := div_mul_cancel₀ _ hC.ne'
  calc ‖s (v i) - X (v i)‖ = ‖(s (v i) - a.1 (v i)) + (a.1 (v i) - X (v i))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖s (v i) - a.1 (v i)‖ + ‖a.1 (v i) - X (v i)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h2 (ha i)
    _ = ε := add_halves ε

/-- [Replacing one factor in a product of operators](goal): the factor stands between two operators
that do not depend on it. -/
lemma exists_prod_update_eq {A : Type v} [Monoid A] {N : ℕ} (x : Fin N → A) (i : Fin N)
    (σ : Equiv.Perm (Fin N)) :
    ∃ a b : A, ∀ y, (List.ofFn fun j ↦ Function.update x i y (σ j)).prod = a * y * b := by
  let L := List.ofFn fun j ↦ x (σ j)
  refine ⟨(L.take (σ.symm i)).prod, (L.drop (σ.symm i + 1)).prod, fun y ↦ ?_⟩
  have h1 : (List.ofFn fun j ↦ Function.update x i y (σ j)) = L.set (σ.symm i) y := by
    refine List.ext_getElem (by simp [L]) fun j hj hj' ↦ ?_
    rw [List.getElem_ofFn, List.getElem_set, Function.update_apply]
    by_cases h : (σ.symm i : ℕ) = j
    · rw [if_pos h, if_pos]
      exact (σ.symm_apply_eq.mp (Fin.ext h)).symm
    · rw [if_neg h, if_neg, List.getElem_ofFn]
      intro h2
      exact h (by rw [← h2, σ.symm_apply_apply])
  rw [h1, List.prod_set, if_pos (by simp [L])]

/-- [If a set M of operators contains the identity](hyp:h1), [is closed under
products](hyp:hmul) [and adjoints](hyp:hstar), [has no closed invariant subspaces other than
zero and the whole space](hyp:hirr), and [the alternating sum of products vanishes on
M](hyp:hM), then [the space is finite dimensional](goal). -/
theorem finiteDimensional_of_alternatingProduct [Nontrivial E] {M : Set (E →L[ℂ] E)} (h1 : 1 ∈ M)
    (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) (hstar : ∀ x ∈ M, star x ∈ M)
    (hirr : ∀ V : Submodule ℂ E, IsClosed (V : Set E) → (∀ x ∈ M, ∀ ξ ∈ V, x ξ ∈ V) →
      V = ⊥ ∨ V = ⊤)
    (N : ℕ) (hM : ∀ x : Fin N → E →L[ℂ] E, (∀ i, x i ∈ M) → alternatingProduct N _ x = 0) :
    FiniteDimensional ℂ E := by
  classical
  -- The alternating sum vanishes if the factors with index in J are arbitrary.
  have hall (J : Finset (Fin N)) : ∀ x : Fin N → E →L[ℂ] E, (∀ i ∉ J, x i ∈ M) →
      alternatingProduct N _ x = 0 := by
    induction J using Finset.induction_on with
    | empty => exact fun x hx ↦ hM x fun i ↦ hx i (Finset.notMem_empty i)
    | insert i J hi ih =>
      intro x hx
      choose a b hab using exists_prod_update_eq x i
      have hform (y : E →L[ℂ] E) (ζ : E) : alternatingProduct N _ (Function.update x i y) ζ =
          ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • a σ (y (b σ ζ)) := by
        rw [alternatingProduct_apply, sum_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [hab]; rfl
      -- For the i-th factor in the span of M the sum vanishes.
      have hspan (y : E →L[ℂ] E) (hy : y ∈ Submodule.span ℂ M) :
          alternatingProduct N _ (Function.update x i y) = 0 := by
        have h2 : Submodule.span ℂ M ≤
            LinearMap.ker ((alternatingProduct N (E →L[ℂ] E)).toMultilinearMap.toLinearMap x i) :=
          Submodule.span_le.mpr fun y hy ↦ ih _ fun j hj ↦ by
            by_cases hji : j = i
            · rw [hji, Function.update_self]; exact hy
            · rw [Function.update_of_ne hji]
              exact hx j fun h ↦ (Finset.mem_insert.mp h).elim hji hj
        exact h2 hy
      refine ContinuousLinearMap.ext fun ζ ↦ norm_le_zero_iff.mp (le_of_forall_pos_le_add
        fun ε hε ↦ ?_)
      rw [zero_add]
      let C : ℝ := 1 + ∑ σ, ‖a σ‖
      have hC : 0 < C := by positivity
      obtain ⟨s, hs, hsX⟩ := exists_span_norm_sub_lt h1 hmul hstar hirr (x i)
        (fun σ : Equiv.Perm (Fin N) ↦ b σ ζ) (ε := ε / C) (by positivity)
      have h3 : alternatingProduct N _ x ζ =
          ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • a σ (x i (b σ ζ) - s (b σ ζ)) := by
        have h4 := hform (x i) ζ
        have h5 := hform s ζ
        rw [Function.update_eq_self] at h4
        rw [hspan s hs, zero_apply] at h5
        rw [← sub_zero (alternatingProduct N _ x ζ), h4, h5, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_sub, smul_sub]
      rw [h3]
      calc _ ≤ ∑ σ, ‖a σ‖ * (ε / C) := by
            refine norm_sum_le_of_le _ fun σ _ ↦ ?_
            have h6 : ‖Equiv.Perm.sign σ • a σ (x i (b σ ζ) - s (b σ ζ))‖ =
                ‖a σ (x i (b σ ζ) - s (b σ ζ))‖ := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
              · rw [h, one_smul]
              · rw [h, Units.neg_smul, one_smul, norm_neg]
            rw [h6]
            refine ((a σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            rw [norm_sub_rev]
            exact (hsX σ).le
        _ = (∑ σ, ‖a σ‖) * (ε / C) := (Finset.sum_mul _ _ _).symm
        _ ≤ C * (ε / C) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [C]
            linarith
        _ = ε := mul_div_cancel₀ _ hC.ne'
  by_contra hE
  obtain ⟨e, he⟩ := exists_orthonormal_sequence hE
  exact alternatingProduct_shiftUnit_ne_zero he N
    (hall Finset.univ _ fun i hi ↦ absurd (Finset.mem_univ i) hi)

end Density

end Papers.PedersenFellMooreRanks
