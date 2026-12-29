module

public import Toolkit.Foundations.Operator.SchattenInterface
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Hilbert–Schmidt operators

For an operator T and a Hilbert basis b the sum Σ ‖T bᵢ‖² does not depend on the basis and is the
same for T and its adjoint. The operators with a finite sum form a Hilbert space, a two-sided ideal
in which the operators of finite rank are dense (T. W. Palmer, *Banach Algebras and the General
Theory of \*-Algebras*, vol. II (2001), Theorem 9.1.32).

The space is realised as the ℓ² sum of copies of H over a fixed Hilbert basis b. A family x in this
sum gives the operator with T bᵢ = xᵢ.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Schatten

open scoped ENNReal InnerProductSpace NNReal

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The sum Σ ‖T bᵢ‖² of [an operator](hyp:T) over [a Hilbert basis](hyp:b), in [0,∞]. -/
def basisSum {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ‖T (b i)‖ₑ ^ 2

/-- Parseval's identity in [0,∞] for [a Hilbert basis](hyp:b). -/
lemma enorm_sq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ‖x‖ₑ ^ 2 = ∑' i, ‖⟪b i, x⟫_ℂ‖ₑ ^ 2 := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] at h1
  have h2 : HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖₊ ^ 2) (‖x‖₊ ^ 2) := by
    rw [← NNReal.hasSum_coe]
    simpa only [NNReal.coe_pow, coe_nnnorm] using h1
  have h3 := (ENNReal.hasSum_coe.mpr h2).tsum_eq
  push_cast at h3
  exact h3.symm

/-- [The square sum of the adjoint](hyp:T) over one basis is [the square sum of the operator over
any other basis](goal). -/
lemma basisSum_adjoint [CompleteSpace H] {ι κ : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) :
    basisSum c (ContinuousLinearMap.adjoint T) = basisSum b T := by
  unfold basisSum
  simp_rw [enorm_sq_eq_tsum b (ContinuousLinearMap.adjoint T _), enorm_sq_eq_tsum c (T _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.enorm_conj]

/-- [The square sum](hyp:T) [does not depend on the basis](goal). -/
lemma basisSum_congr [CompleteSpace H] {ι κ : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) : basisSum c T = basisSum b T := by
  rw [← basisSum_adjoint c c, basisSum_adjoint b c]

/-- [The square sum is finite exactly when the real series converges](goal). -/
lemma basisSum_ne_top_iff {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    basisSum b T ≠ ⊤ ↔ Summable fun i ↦ ‖T (b i)‖ ^ 2 := by
  have h1 : basisSum b T = ∑' i, ((‖T (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    unfold basisSum
    push_cast
    rfl
  rw [h1, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  push_cast
  rfl

/-- [A convergent real series has the value of the square sum](goal). -/
lemma tsum_norm_sq_eq_toReal {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    ∑' i, ‖T (b i)‖ ^ 2 = (basisSum b T).toReal := by
  unfold basisSum
  rw [ENNReal.tsum_toReal_eq fun i ↦ by finiteness]
  exact tsum_congr fun i ↦ by simp

/-- A Hilbert–Schmidt operator has [a finite square sum](goal) over [every basis](hyp:b). -/
lemma IsHilbertSchmidt.basisSum_ne_top [CompleteSpace H] [SecondCountableTopology H] {ι : Type*}
    {T : H →L[ℂ] H} (hT : IsHilbertSchmidt T) (b : HilbertBasis ι ℂ H) : basisSum b T ≠ ⊤ := by
  obtain ⟨κ, c, hc⟩ := hT
  rw [basisSum_congr c b]
  exact (basisSum_ne_top_iff c T).mpr hc

/-- [Multiplication by a bounded operator](hyp:A) from the left [multiplies the square sum by at
most ‖A‖²](goal). -/
lemma basisSum_comp_le {ι : Type*} (b : HilbertBasis ι ℂ H) (A T : H →L[ℂ] H) :
    basisSum b (A.comp T) ≤ ‖A‖ₑ ^ 2 * basisSum b T := by
  unfold basisSum
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i ↦ ?_
  rw [← mul_pow]
  gcongr
  exact A.le_opENorm _

section Construction

variable {ι : Type u} (b : HilbertBasis ι ℂ H)

/-- The families of vectors indexed by [the basis](hyp:b) with a finite square sum. -/
abbrev HSFamily (_b : HilbertBasis ι ℂ H) : Type u := lp (fun _ : ι ↦ H) 2

/-- For [a family x](hyp:x) and [a vector h](hyp:h) [the series Σ ⟨bᵢ, h⟩ xᵢ converges absolutely
and is bounded by ‖x‖ ‖h‖](goal). -/
lemma hsFamily_summable (x : HSFamily b) (h : H) :
    Summable (fun i ↦ ‖⟪b i, h⟫_ℂ • x i‖) ∧ ∑' i, ‖⟪b i, h⟫_ℂ • x i‖ ≤ ‖x‖ * ‖h‖ := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (b.repr h)
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, LinearIsometryEquiv.norm_map,
    HilbertBasis.repr_apply_apply] at h1 h2
  have h3 := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg (p := 2) (q := 2)
    (by constructor <;> norm_num) (norm_nonneg h) (norm_nonneg x)
    (fun i ↦ norm_nonneg ⟪b i, h⟫_ℂ) (fun i ↦ norm_nonneg (x i)) h1 h2
  obtain ⟨C, -, hC, hsum⟩ := h3
  simp only [norm_smul]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, mul_comm]
  exact hC

variable [CompleteSpace H]

/-- The operator h ↦ Σ ⟨bᵢ, h⟩ xᵢ of [a family x](goal). -/
def hsOperator : HSFamily b →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (x : HSFamily b) (h : H) ↦ ∑' i, ⟪b i, h⟫_ℂ • x i)
      (fun x y h ↦ by
        rw [← (hsFamily_summable b x h).1.of_norm.tsum_add (hsFamily_summable b y h).1.of_norm]
        exact tsum_congr fun i ↦ smul_add _ _ _)
      (fun c x h ↦ by
        rw [← (hsFamily_summable b x h).1.of_norm.tsum_const_smul c]
        exact tsum_congr fun i ↦ smul_comm _ _ _)
      (fun x h k ↦ by
        rw [← (hsFamily_summable b x h).1.of_norm.tsum_add (hsFamily_summable b x k).1.of_norm]
        exact tsum_congr fun i ↦ by rw [inner_add_right, add_smul])
      (fun c x h ↦ by
        rw [← (hsFamily_summable b x h).1.of_norm.tsum_const_smul c]
        exact tsum_congr fun i ↦ by rw [inner_smul_right, mul_smul]))
    1 (fun x h ↦ by
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (hsFamily_summable b x h).1).trans (hsFamily_summable b x h).2)

lemma hsOperator_apply (x : HSFamily b) (h : H) :
    hsOperator b x h = ∑' i, ⟪b i, h⟫_ℂ • x i := rfl

/-- [The operator of a family x](hyp:x) [maps the i-th basis vector to xᵢ](goal). -/
@[simp]
lemma hsOperator_basis (x : HSFamily b) (i : ι) : hsOperator b x (b i) = x i := by
  classical
  rw [hsOperator_apply, tsum_eq_single i]
  · rw [orthonormal_iff_ite.mp b.orthonormal, if_pos rfl, one_smul]
  · intro j hj
    rw [orthonormal_iff_ite.mp b.orthonormal, if_neg hj, zero_smul]

omit [CompleteSpace H] in
/-- [Operators that agree on a Hilbert basis](hyp:h) [are equal](goal). -/
lemma ext_basis {S T : H →L[ℂ] H} (h : ∀ i, S (b i) = T (b i)) : S = T := by
  refine ContinuousLinearMap.ext_on (s := Set.range b) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- The family T bᵢ of [an operator with a finite square sum](hyp:hT). -/
def familyOf (T : H →L[ℂ] H) (hT : basisSum b T ≠ ⊤) : HSFamily b :=
  ⟨fun i ↦ T (b i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (basisSum_ne_top_iff b T).mp hT)⟩

@[simp]
lemma hsOperator_familyOf (T : H →L[ℂ] H) (hT : basisSum b T ≠ ⊤) :
    hsOperator b (familyOf b T hT) = T :=
  ext_basis b fun i ↦ by rw [hsOperator_basis]; rfl

lemma norm_sq_eq_toReal (x : HSFamily b) : ‖x‖ ^ 2 = (basisSum b (hsOperator b x)).toReal := by
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2
  rw [← tsum_norm_sq_eq_toReal, ← h2.tsum_eq]
  exact tsum_congr fun i ↦ by rw [hsOperator_basis]

lemma basisSum_hsOperator_ne_top (x : HSFamily b) : basisSum b (hsOperator b x) ≠ ⊤ := by
  rw [basisSum_ne_top_iff]
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2
  simpa only [hsOperator_basis] using h2.summable

lemma basisSum_adjoint_ne_top {T : H →L[ℂ] H} (hT : basisSum b T ≠ ⊤) :
    basisSum b (ContinuousLinearMap.adjoint T) ≠ ⊤ := by rwa [basisSum_adjoint b b]

omit [CompleteSpace H] in
lemma basisSum_comp_ne_top (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : basisSum b T ≠ ⊤) :
    basisSum b (A.comp T) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (basisSum_comp_le b A T)

lemma basisSum_comp_right_ne_top (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : basisSum b T ≠ ⊤) :
    basisSum b (T.comp A) ≠ ⊤ := by
  rw [← basisSum_adjoint b b, ContinuousLinearMap.adjoint_comp]
  exact basisSum_comp_ne_top b _ (basisSum_adjoint_ne_top b hT)

/-- If [the square sum of S is at most c² times that of T](hyp:h), [the norms of the families
compare accordingly](goal). -/
lemma norm_le_of_basisSum_le {x y : HSFamily b} {c : ℝ} (hc : 0 ≤ c)
    (h : basisSum b (hsOperator b x) ≤ ENNReal.ofReal c ^ 2 * basisSum b (hsOperator b y)) :
    ‖x‖ ≤ c * ‖y‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  have h1 := ENNReal.toReal_mono (by
    have := basisSum_hsOperator_ne_top b y
    finiteness) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc, ← norm_sq_eq_toReal,
    ← norm_sq_eq_toReal, ← mul_pow] at h1

end Construction

/-- **The Hilbert–Schmidt ideal**: the families over [a fixed Hilbert basis](hyp:b), with [the
properties listed in the interface](goal). -/
def hilbertSchmidtIdealOfBasis [CompleteSpace H] [SecondCountableTopology H] {ι : Type u}
    (b : HilbertBasis ι ℂ H) : HilbertSchmidtIdeal H where
  Space := HSFamily b
  toOperator := hsOperator b
  injective x y h := lp.ext (funext fun i ↦ by
    rw [← hsOperator_basis b x, ← hsOperator_basis b y, h])
  member := IsHilbertSchmidt
  member_iff _ := Iff.rfl
  range_iff T := ⟨fun h ↦ ⟨familyOf b T (h.basisSum_ne_top b), hsOperator_familyOf b T _⟩, by
    rintro ⟨x, rfl⟩
    exact ⟨ι, b, (basisSum_ne_top_iff b _).mp (basisSum_hsOperator_ne_top b x)⟩⟩
  norm_sq_eq_tsum κ c x := by
    rw [tsum_norm_sq_eq_toReal, basisSum_congr b c, norm_sq_eq_toReal]
  adjoint x := familyOf b _ (basisSum_adjoint_ne_top b (basisSum_hsOperator_ne_top b x))
  adjoint_operator x := hsOperator_familyOf b _ _
  leftMultiply A x := familyOf b _ (basisSum_comp_ne_top b A (basisSum_hsOperator_ne_top b x))
  leftMultiply_operator A x := hsOperator_familyOf b _ _
  leftMultiply_bound A x := by
    refine norm_le_of_basisSum_le b (norm_nonneg A) ?_
    rw [hsOperator_familyOf, ofReal_norm]
    exact basisSum_comp_le b A _
  rightMultiply x A :=
    familyOf b _ (basisSum_comp_right_ne_top b A (basisSum_hsOperator_ne_top b x))
  rightMultiply_operator x A := hsOperator_familyOf b _ _
  rightMultiply_bound x A := by
    rw [mul_comm]
    refine norm_le_of_basisSum_le b (norm_nonneg A) ?_
    rw [hsOperator_familyOf, ofReal_norm, ← basisSum_adjoint b b, ContinuousLinearMap.adjoint_comp,
      ← basisSum_adjoint b b (hsOperator b x), ← (LinearIsometryEquiv.enorm_map
        (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)) A)]
    exact basisSum_comp_le b _ _
  finiteRank_dense := by
    classical
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    -- A finitely supported family gives an operator of finite rank.
    let W : Submodule ℂ H := Submodule.span ℂ (x '' s)
    have hW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image x)
    have hle : LinearMap.range (hsOperator b (∑ i ∈ s, lp.single 2 i (x i))).toLinearMap ≤ W := by
      rintro _ ⟨h, rfl⟩
      change hsOperator b (∑ i ∈ s, lp.single 2 i (x i)) h ∈ W
      rw [map_sum, sum_apply]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [hsOperator_apply, tsum_eq_single i]
      · rw [lp.single_apply_self]
        exact W.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · intro j hj
        rw [lp.single_apply_ne _ _ _ hj, smul_zero]
    exact Submodule.finiteDimensional_of_le hle

/-- **The Hilbert–Schmidt ideal** of [a separable Hilbert space](hyp:H), built on a Hilbert basis.
-/
def hilbertSchmidtIdeal (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SecondCountableTopology H] : HilbertSchmidtIdeal H :=
  hilbertSchmidtIdealOfBasis (exists_hilbertBasis ℂ H).choose_spec.choose

end Toolkit.Foundations.Operator.Schatten

end
