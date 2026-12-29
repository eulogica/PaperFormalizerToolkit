module

public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Commutative C*-algebras are nuclear

Let A be a unital commutative C*-algebra. If g₁, …, gₙ are positive elements of A with sum 1 and p
is a C*-seminorm on A ⊗ D, then p(Σ gⱼ ⊗ yⱼ) ≤ max ‖yⱼ‖. For the proof, a product of m elements of
this form is expanded into a sum over words of length m in n letters. Since the gⱼ commute, the
words can be grouped according to the number of occurrences of each letter; there are at most (m+1)ⁿ
groups, and each group contributes at most max ‖yⱼ‖ᵐ. The C*-identity removes the polynomial factor.
A partition of unity then shows that each C*-seminorm on A ⊗ D is bounded by the least C*-norm. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed WeakDual
open scoped TensorProduct CStarAlgebra

universe u v

/-- [A number whose powers x^(2^k) are bounded by M^(2^k) up to a polynomial factor](hyp:h) [is at
most M](goal). -/
lemma le_of_pow_le_polynomial_mul {x M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (h : ∀ k : ℕ, x ^ 2 ^ (k + 1) ≤ ((2 ^ (k + 1) : ℕ) + 1 : ℝ) ^ n * M ^ 2 ^ (k + 1)) : x ≤ M := by
  by_contra! hxM
  have hx : 0 < x := hM.trans_lt hxM
  obtain hM0 | hM0 := hM.eq_or_lt
  · have h1 := h 0
    rw [← hM0, zero_pow (by positivity), mul_zero] at h1
    exact absurd (pow_pos hx _) (not_lt.mpr h1)
  · have hr : 1 < x / M := (one_lt_div hM0).mpr hxM
    have hr0 : 0 < x / M := one_pos.trans hr
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt n hr).eventually
      (gt_mem_nhds (inv_pos.mpr hr0))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
    have h2 : N ≤ 2 ^ (N + 1) + 1 := by
      have := (N + 1).lt_two_pow_self
      omega
    have h3 := hN _ h2
    rw [pow_succ (x / M), div_lt_iff₀ (by positivity)] at h3
    have h4 : (x / M)⁻¹ * ((x / M) ^ 2 ^ (N + 1) * (x / M)) = (x / M) ^ 2 ^ (N + 1) := by
      field_simp
    rw [h4, div_pow, lt_div_iff₀ (by positivity)] at h3
    have h5 := h N
    push_cast at h3 h5
    exact absurd h3 (not_lt.mpr h5)

section Words

variable {A : Type u} {D : Type v} [CommCStarAlgebra A] [NonUnitalCStarAlgebra D] {ι : Type*}
  [Fintype ι]

/-- [An element t is a combination of words of length m in the letters g_j with coefficients of norm
at most M^m](goal). -/
def IsWordSum (g : ι → A) (M : ℝ) (m : ℕ) (t : A ⊗[ℂ] D) : Prop :=
  ∃ d : (Fin m → ι) → D, (∀ w, ‖d w‖ ≤ M ^ m) ∧ t = ∑ w, (∏ i, g (w i)) ⊗ₜ[ℂ] d w

/-- [A combination of the letters](hyp:hy) [is a combination of words of length one](goal). -/
lemma isWordSum_one (g : ι → A) {M : ℝ} {y : ι → D} (hy : ∀ j, ‖y j‖ ≤ M) :
    IsWordSum g M 1 (∑ j, g j ⊗ₜ[ℂ] y j) := by
  refine ⟨fun w ↦ y (w 0), fun w ↦ by rw [pow_one]; exact hy _, ?_⟩
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι).symm _ _ fun j ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- [Products of combinations of words](hyp:hs,ht) [are combinations of longer words](goal). -/
lemma IsWordSum.mul {g : ι → A} {M : ℝ} (hM : 0 ≤ M) {m n : ℕ} {s t : A ⊗[ℂ] D}
    (hs : IsWordSum g M m s) (ht : IsWordSum g M n t) : IsWordSum g M (m + n) (s * t) := by
  obtain ⟨d, hd, rfl⟩ := hs
  obtain ⟨e, he, rfl⟩ := ht
  refine ⟨fun w ↦ d (fun i ↦ w (Fin.castAdd n i)) * e (fun i ↦ w (Fin.natAdd m i)), fun w ↦ ?_, ?_⟩
  · rw [pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (hd _) (he _) (norm_nonneg _) (pow_nonneg hM m))
  · rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun w ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Fin.prod_univ_add]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right]

/-- [Each element of a commutative C*-algebra](hyp:a) [whose values on the characters are bounded by
c](hyp:h) [has norm at most c](goal). -/
lemma norm_le_of_forall_character {a : A} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ χ : characterSpace ℂ A, ‖χ a‖ ≤ c) : ‖a‖ ≤ c := by
  have h1 : ‖gelfandTransform ℂ A a‖ = ‖a‖ :=
    (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _) a
  rw [← h1]
  exact (ContinuousMap.norm_le _ hc).mpr h

/-- [The number of words with a given number of occurrences of each letter, times the corresponding
monomial](goal), has norm at most one for [nonnegative numbers with sum one](hyp:hr0,h5). -/
lemma card_mul_prod_le [DecidableEq ι] {r : ι → ℝ} (hr0 : ∀ j, 0 ≤ r j) (h5 : ∑ j, r j = 1) {m : ℕ}
    (W : Finset (Fin m → ι)) (k : ι → ℕ)
    (hW : ∀ w ∈ W, ∀ j, (Finset.univ.filter fun i ↦ w i = j).card = k j) :
    (W.card : ℝ) * ∏ j, r j ^ k j ≤ 1 := by
  have h8 (w : Fin m → ι) (hw : w ∈ W) : ∏ i, r (w i) = ∏ j, r j ^ k j := by
    rw [← Finset.prod_fiberwise' Finset.univ w r]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_const, hW w hw]
  have h9 (w : Fin m → ι) : 0 ≤ ∏ i, r (w i) := Finset.prod_nonneg fun i _ ↦ hr0 _
  calc (W.card : ℝ) * ∏ j, r j ^ k j = ∑ w ∈ W, ∏ i, r (w i) := by
        rw [Finset.sum_congr rfl h8, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w : Fin m → ι, ∏ i, r (w i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ ↦ h9 w
    _ = (∑ j, r j) ^ m := (Fintype.sum_pow r m).symm
    _ = 1 := by rw [h5, one_pow]

/-- [The number of words with a given number of occurrences of each letter, times the corresponding
monomial](goal), has norm at most one if [the letters are nonnegative functions with sum
one](hyp:hg,hg1). -/
lemma norm_card_smul_prod_le [DecidableEq ι] {g : ι → A}
    (hg : ∀ (χ : characterSpace ℂ A) j, ∃ r : ℝ, 0 ≤ r ∧ χ (g j) = r) (hg1 : ∑ j, g j = 1) {m : ℕ}
    (W : Finset (Fin m → ι)) (k : ι → ℕ)
    (hW : ∀ w ∈ W, ∀ j, (Finset.univ.filter fun i ↦ w i = j).card = k j) :
    ‖(W.card : ℂ) • ∏ j, g j ^ k j‖ ≤ 1 := by
  refine norm_le_of_forall_character zero_le_one fun χ ↦ ?_
  choose r hr0 hr using hg χ
  have h5 : ∑ j, r j = 1 := by
    have h6 : ((∑ j, r j : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← map_one χ, ← hg1, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hr j).symm
    exact_mod_cast h6
  have h7 : χ ((W.card : ℂ) • ∏ j, g j ^ k j) = (((W.card : ℝ) * ∏ j, r j ^ k j : ℝ) : ℂ) := by
    have h8 : χ (∏ j, g j ^ k j) = ((∏ j, r j ^ k j : ℝ) : ℂ) := by
      rw [map_prod, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, hr, Complex.ofReal_pow]
    have h9 : χ ((W.card : ℂ) • ∏ j, g j ^ k j) = (W.card : ℂ) * χ (∏ j, g j ^ k j) :=
      map_smul χ _ _
    rw [h9, h8, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [h7, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr0 j) _))]
  exact card_mul_prod_le hr0 h5 W k hW

/-- **Counting words**: let [the letters g_j be nonnegative functions with sum one](hyp:hg,hg1).
[A C*-seminorm](hyp:hp) of [a combination of words of length m](hyp:ht) [is at most
(m+1)ⁿ Mᵐ](goal). -/
theorem IsWordSum.le {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p) {g : ι → A} {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ (χ : characterSpace ℂ A) j, ∃ r : ℝ, 0 ≤ r ∧ χ (g j) = r)
    (hg1 : ∑ j, g j = 1) {m : ℕ} {t : A ⊗[ℂ] D} (ht : IsWordSum g M m t) :
    p t ≤ ((m : ℝ) + 1) ^ Fintype.card ι * M ^ m := by
  classical
  obtain ⟨d, hd, rfl⟩ := ht
  -- The number of occurrences of each letter.
  let κ : (Fin m → ι) → ι → Fin (m + 1) := fun w j ↦
    ⟨(Finset.univ.filter fun i ↦ w i = j).card, Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩
  have hκ (w : Fin m → ι) : ∏ i, g (w i) = ∏ j, g j ^ (κ w j : ℕ) := by
    rw [← Finset.prod_fiberwise' Finset.univ w g]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_const _
  -- The contribution of a group of words.
  have h1 (k : ι → Fin (m + 1)) :
      p (∑ w ∈ Finset.univ.filter fun w ↦ κ w = k, (∏ i, g (w i)) ⊗ₜ[ℂ] d w) ≤ M ^ m := by
    let W : Finset (Fin m → ι) := Finset.univ.filter fun w ↦ κ w = k
    have hW (w : Fin m → ι) (hw : w ∈ W) : κ w = k := (Finset.mem_filter.mp hw).2
    let G : A := ∏ j, g j ^ (k j : ℕ)
    have h2 : ∑ w ∈ W, (∏ i, g (w i)) ⊗ₜ[ℂ] d w = G ⊗ₜ[ℂ] ∑ w ∈ W, d w := by
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hκ, hW w hw]
    have h3 : ‖∑ w ∈ W, d w‖ ≤ W.card * M ^ m := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ ↦ hd w).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : ‖(W.card : ℂ) • G‖ ≤ 1 := norm_card_smul_prod_le hg hg1 W (fun j ↦ (k j : ℕ))
      fun w hw j ↦ congrArg (fun k : ι → Fin (m + 1) ↦ (k j : ℕ)) (hW w hw)
    change p (∑ w ∈ W, (∏ i, g (w i)) ⊗ₜ[ℂ] d w) ≤ M ^ m
    rw [h2]
    refine (hp.tmul_le _ _).trans ?_
    calc ‖G‖ * ‖∑ w ∈ W, d w‖ ≤ ‖G‖ * (W.card * M ^ m) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg G)
      _ = ‖(W.card : ℂ) • G‖ * M ^ m := by
          rw [norm_smul, Complex.norm_natCast]
          ring
      _ ≤ 1 * M ^ m := mul_le_mul_of_nonneg_right h4 (pow_nonneg hM m)
      _ = M ^ m := one_mul _
  rw [← Finset.sum_fiberwise Finset.univ κ]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- **Convex combinations with coefficients in a commutative algebra**: let [the g_j be self-adjoint
elements which are nonnegative functions with sum one](hyp:hgs,hg,hg1). For [a C*-seminorm](hyp:hp)
and [elements y_j of norm at most M](hyp:hy), [p(Σ g_j ⊗ y_j) ≤ M](goal). -/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.sum_tmul_le
    {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    {g : ι → A} {M : ℝ} (hM : 0 ≤ M) (hgs : ∀ j, IsSelfAdjoint (g j))
    (hg : ∀ (χ : characterSpace ℂ A) j, ∃ r : ℝ, 0 ≤ r ∧ χ (g j) = r) (hg1 : ∑ j, g j = 1)
    {y : ι → D} (hy : ∀ j, ‖y j‖ ≤ M) : p (∑ j, g j ⊗ₜ[ℂ] y j) ≤ M := by
  let T : A ⊗[ℂ] D := ∑ j, g j ⊗ₜ[ℂ] y j
  have hT : IsWordSum g M 1 T := isWordSum_one g hy
  have hT' : IsWordSum g M 1 (star T) := by
    have h1 : star T = ∑ j, g j ⊗ₜ[ℂ] star (y j) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.star_tmul, (hgs j).star_eq]
    rw [h1]
    exact isWordSum_one g fun j ↦ (norm_star _).trans_le (hy j)
  let s : ℕ → A ⊗[ℂ] D := fun n ↦ Nat.rec (star T * T) (fun _ y ↦ y * y) n
  have hs (n : ℕ) : star (s n) = s n := by
    induction n with
    | zero => exact (star_mul _ _).trans (by rw [star_star]; rfl)
    | succ n ih =>
      change star (s n * s n) = s n * s n
      rw [star_mul, ih]
  have hps (n : ℕ) : p (s n) = p T ^ 2 ^ (n + 1) := by
    induction n with
    | zero => exact (hp.map_star_mul_self T).trans (by rw [zero_add, pow_one, sq])
    | succ n ih =>
      have h1 : s (n + 1) = star (s n) * s n := by rw [hs]
      rw [h1, hp.map_star_mul_self, ih, ← sq, ← pow_mul, ← pow_succ]
  have hsw (n : ℕ) : IsWordSum g M (2 ^ (n + 1)) (s n) := by
    induction n with
    | zero => exact hT'.mul hM hT
    | succ n ih =>
      rw [pow_succ 2 (n + 1), mul_two]
      exact ih.mul hM ih
  refine le_of_pow_le_polynomial_mul hM (Fintype.card ι) fun k ↦ ?_
  rw [← hps]
  exact (hsw k).le hp hM hg hg1

end Words

section LeastNorm

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- [A C*-norm on ℂ ⊗ D](hyp:hq) [is the norm of D](goal). -/
lemma IsCStarTensorNorm.apply_one_tmul {q : RingNorm (ℂ ⊗[ℂ] D)} (hq : IsCStarTensorNorm q)
    (d : D) : q ((1 : ℂ) ⊗ₜ[ℂ] d) = ‖d‖ := by
  let q' : RingNorm D :=
    { toFun := fun d ↦ q ((1 : ℂ) ⊗ₜ[ℂ] d)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      add_le' := fun x y ↦ by
        rw [TensorProduct.tmul_add]
        exact map_add_le_add q _ _
      neg' := fun x ↦ by rw [TensorProduct.tmul_neg, map_neg_eq_map]
      mul_le' := fun x y ↦ by
        have h1 : (1 : ℂ) ⊗ₜ[ℂ] (x * y) = ((1 : ℂ) ⊗ₜ[ℂ] x) * ((1 : ℂ) ⊗ₜ[ℂ] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [h1]
        exact map_mul_le_mul q _ _
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h1 := q.eq_zero_of_map_eq_zero' _ hx
        have h2 := congrArg (TensorProduct.lid ℂ D) h1
        rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h2 }
  have hq' : IsCStarSeminorm q'.toRingSeminorm := by
    refine ⟨fun c x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · change q ((1 : ℂ) ⊗ₜ[ℂ] (c • x)) = ‖c‖ * q ((1 : ℂ) ⊗ₜ[ℂ] x)
      rw [TensorProduct.tmul_smul, hq.1]
    · change q ((1 : ℂ) ⊗ₜ[ℂ] star x) = q ((1 : ℂ) ⊗ₜ[ℂ] x)
      rw [← hq.2.1, TensorProduct.star_tmul, star_star, star_one]
    · change q ((1 : ℂ) ⊗ₜ[ℂ] (star x * x)) = q ((1 : ℂ) ⊗ₜ[ℂ] x) * q ((1 : ℂ) ⊗ₜ[ℂ] x)
      rw [← hq.2.2, TensorProduct.star_tmul, star_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact hq'.eq_norm (fun x hx ↦ q'.eq_zero_of_map_eq_zero' x hx) d

/-- [Slices of an element by a character](hyp:χ) [are bounded by the least C*-norm](goal). -/
lemma IsLeastCStarTensorNorm.norm_slice_le {p : RingNorm (A ⊗[ℂ] D)}
    (hp : IsLeastCStarTensorNorm p) (χ : A →⋆ₙₐ[ℂ] ℂ) (z : A ⊗[ℂ] D) :
    ‖TensorProduct.lid ℂ D (LinearMap.rTensor D (χ : A →ₗ[ℂ] ℂ) z)‖ ≤ p z := by
  have h1 := hp.map_le isLeast_leastTensorNorm χ (NonUnitalStarAlgHom.id ℂ D) z
  refine le_trans (le_of_eq ?_) h1
  have h2 (y : ℂ ⊗[ℂ] D) : ‖TensorProduct.lid ℂ D y‖ = leastTensorNorm ℂ D y := by
    obtain ⟨d, rfl⟩ := (TensorProduct.lid ℂ D).symm.surjective y
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply,
      isLeast_leastTensorNorm.1.apply_one_tmul]
  exact h2 _

end LeastNorm

section Nuclear

variable {A : Type u} {D : Type v} [CommCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- [Finitely many elements of a commutative C*-algebra](hyp:F) admit [a partition of unity by
self-adjoint elements which are nonnegative functions, and characters χ_j, such that each given
element a is close to Σ χ_j(a) g_j](goal). -/
lemma exists_partition (F : Finset A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → A) (χ : Fin n → characterSpace ℂ A), (∀ j, IsSelfAdjoint (g j)) ∧
      (∀ (χ : characterSpace ℂ A) j, ∃ r : ℝ, 0 ≤ r ∧ χ (g j) = r) ∧ ∑ j, g j = 1 ∧
      ∀ a ∈ F, ‖a - ∑ j, χ j a • g j‖ ≤ δ := by
  -- A finite cover on which the elements of F are almost constant.
  let U : characterSpace ℂ A → Set (characterSpace ℂ A) := fun χ ↦
    ⋂ a ∈ F, {χ' | ‖χ' a - χ a‖ < δ}
  have hc (a : A) : Continuous fun χ : characterSpace ℂ A ↦ χ a :=
    (gelfandTransform ℂ A a).continuous
  have hU (χ : characterSpace ℂ A) : IsOpen (U χ) := F.finite_toSet.isOpen_biInter fun a _ ↦
    isOpen_lt ((hc a).sub continuous_const).norm continuous_const
  have hU' (χ : characterSpace ℂ A) : χ ∈ U χ := Set.mem_iInter₂.mpr fun a _ ↦ by
    change ‖χ a - χ a‖ < δ
    rwa [sub_self, norm_zero]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun χ _ ↦
    Set.mem_iUnion.mpr ⟨χ, hU' χ⟩
  let e := t.equivFin.symm
  let χ : Fin t.card → characterSpace ℂ A := fun j ↦ e j
  obtain ⟨f, hf, hf1, hf0, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun j ↦ U (χ j)) (fun j ↦ hU _) isCompact_univ fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, by
        change x ∈ U (e (e.symm ⟨y, hy⟩))
        rwa [Equiv.apply_symm_apply]⟩
  -- The functions as elements of A.
  let G : Fin t.card → C(characterSpace ℂ A, ℂ) := fun j ↦
    ⟨fun x ↦ (f j x : ℂ), Complex.continuous_ofReal.comp (f j).continuous⟩
  let g : Fin t.card → A := fun j ↦ (gelfandStarTransform A).symm (G j)
  have hg (χ : characterSpace ℂ A) (j : Fin t.card) : χ (g j) = (f j χ : ℂ) := by
    have h1 : gelfandStarTransform A (g j) = G j := (gelfandStarTransform A).apply_symm_apply (G j)
    exact congrArg (fun F : C(characterSpace ℂ A, ℂ) ↦ F χ) h1
  have hsum (x : characterSpace ℂ A) : ∑ j, f j x = 1 := by
    have h1 := hf1 (Set.mem_univ x)
    rwa [Finset.sum_apply] at h1
  refine ⟨t.card, g, χ, fun j ↦ ?_, fun x j ↦ ⟨f j x, (hf0 j x).1, hg x j⟩, ?_, fun a ha ↦ ?_⟩
  · change star (g j) = g j
    have h1 : star (G j) = G j := by
      ext x
      exact Complex.conj_ofReal _
    change star ((gelfandStarTransform A).symm (G j)) = _
    rw [← map_star, h1]
  · refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (norm_le_of_forall_character le_rfl fun x ↦ ?_) (norm_nonneg _)))
    rw [map_sub, map_sum, map_one, Finset.sum_congr rfl fun j _ ↦ hg x j, ← Complex.ofReal_sum,
      hsum, Complex.ofReal_one, sub_self, norm_zero]
  · refine norm_le_of_forall_character hδ.le fun x ↦ ?_
    have h1 : x (a - ∑ j, χ j a • g j) = ∑ j, (f j x : ℂ) * (x a - χ j a) := by
      have h2 : x (∑ j, χ j a • g j) = ∑ j, χ j a * (f j x : ℂ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hg x j]
        exact map_smul x _ _
      rw [map_sub, h2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    rw [h1]
    calc ‖∑ j, (f j x : ℂ) * (x a - χ j a)‖ ≤ ∑ j, ‖(f j x : ℂ) * (x a - χ j a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j, f j x * δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf0 j x).1]
          by_cases hx : f j x = 0
          · rw [hx, zero_mul, zero_mul]
          · have h3 : x ∈ U (χ j) := hf j (subset_tsupport _ hx)
            have h4 : ‖x a - χ j a‖ < δ := Set.mem_iInter₂.mp h3 a ha
            exact mul_le_mul_of_nonneg_left h4.le (hf0 j x).1
      _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Takesaki's theorem on commutative C*-algebras, estimate**: for a commutative A, [a C*-seminorm
on A ⊗ D](hyp:hp) [is at most the least C*-norm](goal). -/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.le_of_comm
    {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    {q : RingNorm (A ⊗[ℂ] D)} (hq : IsLeastCStarTensorNorm q) (z : A ⊗[ℂ] D) : p z ≤ q z := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset z
  let N : ℝ := ∑ i ∈ F, ‖i.2‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hδ : 0 < ε / (N + 1) := by positivity
  obtain ⟨n, g, χ, hgs, hg, hg1, happ⟩ := exists_partition (F.image Prod.fst) hδ
  let sl : characterSpace ℂ A → D := fun χ ↦ ∑ i ∈ F, χ i.1 • i.2
  have hsl (χ : characterSpace ℂ A) : ‖sl χ‖ ≤ q z := by
    let φ : A →⋆ₙₐ[ℂ] ℂ :=
      { toFun := χ
        map_smul' := map_smul χ
        map_zero' := map_zero χ
        map_add' := map_add χ
        map_mul' := map_mul χ
        map_star' := map_star χ }
    have h1 := hq.norm_slice_le φ z
    have h2 : TensorProduct.lid ℂ D (LinearMap.rTensor D (φ : A →ₗ[ℂ] ℂ) z) = sl χ := by
      rw [hF, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        rfl
    rwa [h2] at h1
  have h1 : z = ∑ j, g j ⊗ₜ[ℂ] sl (χ j) + ∑ i ∈ F, (i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2 := by
    have h2 : ∑ j, g j ⊗ₜ[ℂ] sl (χ j) = ∑ i ∈ F, (∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2 := by
      simp only [sl, TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      exact Finset.sum_comm
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← TensorProduct.add_tmul, add_sub_cancel]
    exact hF
  have h2 : p (∑ j, g j ⊗ₜ[ℂ] sl (χ j)) ≤ q z :=
    hp.sum_tmul_le (apply_nonneg q z) hgs hg hg1 fun j ↦ hsl _
  have h3 : p (∑ i ∈ F, (i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2) ≤ ε := by
    calc p (∑ i ∈ F, (i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2) ≤
          ∑ i ∈ F, p ((i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2) :=
          Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ ≤ ∑ i ∈ F, ε / (N + 1) * ‖i.2‖ := Finset.sum_le_sum fun i hi ↦ (hp.tmul_le _ _).trans
          (mul_le_mul_of_nonneg_right (happ _ (Finset.mem_image_of_mem _ hi)) (norm_nonneg _))
      _ = ε * (N / (N + 1)) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  calc p z = p (∑ j, g j ⊗ₜ[ℂ] sl (χ j) + ∑ i ∈ F, (i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2) :=
        congrArg p h1
    _ ≤ p (∑ j, g j ⊗ₜ[ℂ] sl (χ j)) + p (∑ i ∈ F, (i.1 - ∑ j, χ j i.1 • g j) ⊗ₜ[ℂ] i.2) :=
        map_add_le_add p _ _
    _ ≤ q z + ε := add_le_add h2 h3

/-- **Takesaki's theorem on commutative C*-algebras**: [for a unital commutative C*-algebra A, the
C*-norm on A ⊗ D is unique](goal) for each C*-algebra D. -/
theorem hasUniqueCStarTensorNorm_of_comm (A : Type u) [CommCStarAlgebra A] :
    HasUniqueCStarTensorNorm.{u, v} A := by
  intro D _
  refine ⟨leastTensorNorm A D, isCStarTensorNorm_leastTensorNorm, fun p hp ↦ ?_⟩
  refine RingNorm.ext fun z ↦ le_antisymm ?_ (isLeast_leastTensorNorm.2 p hp z)
  exact hp.isCStarSeminorm.le_of_comm isLeast_leastTensorNorm z

end Nuclear

end Toolkit.Foundations.Operator.Nuclearity
