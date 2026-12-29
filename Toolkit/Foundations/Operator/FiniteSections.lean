module

public import Toolkit.Foundations.Operator.MatrixOperatorPositivity
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Finite sections of operators over a discrete group

Let Γ be a discrete group and T an operator on a space of square-summable functions on Γ with values
in a Hilbert space E, of the form (T F)(s) = Σ_g b(s, g) F(g⁻¹ s), where g runs over a finite set.
The matrix of T has the entry b(s, s t⁻¹) at (s, t). The norm of T is the supremum of the norms of
the finite submatrices of this matrix. The space of functions is given by its evaluation maps, so
that the result applies to ℓ²(Γ, E) and to the algebraic tensor product of ℓ²(Γ) and E. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

variable {Γ : Type*} [Group Γ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- [The finite submatrix over K](goal) of the matrix with entries [b(s, s t⁻¹)](hyp:b). -/
def sectionMatrix {X : Type*} (b : Γ → Γ → X) (K : Finset Γ) : CStarMatrix K K X :=
  CStarMatrix.ofMatrix fun s t ↦ b s (s * (t : Γ)⁻¹)

lemma sectionMatrix_apply {X : Type*} (b : Γ → Γ → X) (K : Finset Γ) (s t : K) :
    sectionMatrix b K s t = b s (s * (t : Γ)⁻¹) := rfl

omit [CompleteSpace E] in
/-- [The sum over a finite set of group elements](goal) is a sum over a finite set of points, if the
latter [contains the points at which the function is evaluated](hyp:hK). -/
lemma sum_section_eq {S K : Finset Γ} {b : Γ → E →L[ℂ] E} (hb : ∀ g ∉ S, b g = 0) (s : Γ)
    {x : Γ → E} (hK : ∀ g ∈ S, g⁻¹ * s ∉ K → x (g⁻¹ * s) = 0) :
    ∑ t : K, b (s * (t : Γ)⁻¹) (x t) = ∑ g ∈ S, b g (x (g⁻¹ * s)) := by
  classical
  rw [Finset.sum_coe_sort K fun t ↦ b (s * t⁻¹) (x t)]
  have h1 : ∑ g ∈ S, b g (x (g⁻¹ * s)) =
      ∑ t ∈ S.image fun g ↦ g⁻¹ * s, b (s * t⁻¹) (x t) := by
    rw [Finset.sum_image fun g _ h _ hgh ↦ inv_injective (mul_right_cancel hgh)]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [h1]
  let R := S.image fun g ↦ g⁻¹ * s
  have h2 : ∑ t ∈ K ∩ R, b (s * t⁻¹) (x t) = ∑ t ∈ R, b (s * t⁻¹) (x t) := by
    refine Finset.sum_subset Finset.inter_subset_right fun t ht htK ↦ ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
    rw [hK g hg fun h ↦ htK (Finset.mem_inter.mpr ⟨h, ht⟩), map_zero]
  have h3 : ∑ t ∈ K ∩ R, b (s * t⁻¹) (x t) = ∑ t ∈ K, b (s * t⁻¹) (x t) := by
    refine Finset.sum_subset Finset.inter_subset_left fun t ht htS ↦ ?_
    have h4 : s * t⁻¹ ∉ S := fun h ↦ htS (Finset.mem_inter.mpr ⟨ht, Finset.mem_image.mpr
      ⟨s * t⁻¹, h, by rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩⟩)
    rw [hb _ h4, zero_apply]
  exact h3.symm.trans h2

variable {val : Γ → V →ₗ[ℂ] E} (hval : ∀ F, HasSum (fun t ↦ ‖val t F‖ ^ 2) (‖F‖ ^ 2))
  {T : V →L[ℂ] V} {S : Finset Γ} {b : Γ → Γ → E →L[ℂ] E} (hb : ∀ s, ∀ g ∉ S, b s g = 0)
  (hT : ∀ F s, val s (T F) = ∑ g ∈ S, b s g (val (g⁻¹ * s) F))

include hval hb hT

omit [CompleteSpace E] in
/-- **The norm is attained on finite sections, upper bound**: let [the norm of a function be the
ℓ²-norm of its values](hyp:hval) and [T act by the matrix with entries b(s, s t⁻¹)](hyp:hb,hT). If
[the finite submatrices have norm at most c](hyp:h), then [so does T](goal). -/
theorem norm_le_of_sectionMatrix {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K : Finset Γ, ‖matrixOperatorFun (sectionMatrix b K)‖ ≤ c) : ‖T‖ ≤ c := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun F ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  refine le_of_tendsto (hval (T F)) (Filter.Eventually.of_forall fun K ↦ ?_)
  let K' := K ∪ (S ×ˢ K).image fun p ↦ p.1⁻¹ * p.2
  let ξ : PiLp 2 (fun _ : K' ↦ E) := WithLp.toLp 2 fun t ↦ val t F
  have h1 (s : K') (hs : (s : Γ) ∈ K) :
      matrixOperatorFun (sectionMatrix b K') ξ s = val s (T F) := by
    rw [matrixOperatorFun_apply, hT]
    refine sum_section_eq (x := fun t ↦ val t F) (hb s) s fun g hg h' ↦ absurd ?_ h'
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(g, s), Finset.mem_product.mpr ⟨hg, hs⟩, rfl⟩)
  have h2 : ∑ s ∈ K, ‖val s (T F)‖ ^ 2 ≤ ‖matrixOperatorFun (sectionMatrix b K') ξ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let f : Γ → ℝ := fun s ↦ if hs : s ∈ K' then
      ‖matrixOperatorFun (sectionMatrix b K') ξ ⟨s, hs⟩‖ ^ 2 else 0
    have h3 : ∑ s : K', ‖matrixOperatorFun (sectionMatrix b K') ξ s‖ ^ 2 = ∑ s ∈ K', f s := by
      rw [← Finset.sum_coe_sort K' f]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change _ = dite _ _ _
      rw [dif_pos s.2]
    rw [h3]
    calc ∑ s ∈ K, ‖val s (T F)‖ ^ 2 = ∑ s ∈ K, f s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs' : s ∈ K' := Finset.mem_union_left _ hs
          change _ = dite _ _ _
          rw [dif_pos hs', h1 ⟨s, hs'⟩ hs]
      _ ≤ ∑ s ∈ K', f s := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun s hs _ ↦ ?_
          change 0 ≤ dite _ _ _
          rw [dif_pos hs]
          exact sq_nonneg _
  have h3 : ‖ξ‖ ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ t : K', ‖val t F‖ ^ 2 ≤ _
    rw [Finset.sum_coe_sort K' fun t ↦ ‖val t F‖ ^ 2]
    exact sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (hval F)
  calc ∑ s ∈ K, ‖val s (T F)‖ ^ 2 ≤ ‖matrixOperatorFun (sectionMatrix b K') ξ‖ ^ 2 := h2
    _ ≤ (c * ‖ξ‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h K')
    _ ≤ (c * ‖F‖) ^ 2 := by
        rw [mul_pow, mul_pow]
        gcongr

omit [CompleteSpace E] in
/-- **The norm is attained on finite sections, lower bound**: let [the norm of a function be the
ℓ²-norm of its values](hyp:hval), [the finitely supported functions belong to the space](hyp:hext)
and [T act by the matrix with entries b(s, s t⁻¹)](hyp:hb,hT). Then [the finite submatrices have
norm at most the norm of T](goal). -/
theorem norm_sectionMatrix_le (hext : ∀ (K : Finset Γ) (x : Γ → E), (∀ t ∉ K, x t = 0) →
      ∃ F : V, ∀ t, val t F = x t) (K : Finset Γ) :
    ‖matrixOperatorFun (sectionMatrix b K)‖ ≤ ‖T‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  let x : Γ → E := fun t ↦ if ht : t ∈ K then ξ ⟨t, ht⟩ else 0
  have hx (t : K) : x t = ξ t := dif_pos t.2
  have hx0 : ∀ t ∉ K, x t = 0 := fun t ht ↦ dif_neg ht
  obtain ⟨F, hF⟩ := hext K x hx0
  have h1 : ‖F‖ ^ 2 = ‖ξ‖ ^ 2 := by
    refine (hval F).unique ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have h2 : ∑ t : K, ‖ξ t‖ ^ 2 = ∑ t ∈ K, ‖val t F‖ ^ 2 := by
      rw [← Finset.sum_coe_sort K fun t ↦ ‖val t F‖ ^ 2]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hF, hx]
    rw [h2]
    refine hasSum_sum_of_ne_finset_zero fun t ht ↦ ?_
    rw [hF, hx0 t ht, norm_zero, zero_pow two_ne_zero]
  have h1' : ‖F‖ = ‖ξ‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  have h2 (s : K) : matrixOperatorFun (sectionMatrix b K) ξ s = val s (T F) := by
    rw [matrixOperatorFun_apply, hT]
    have h3 := sum_section_eq (K := K) (x := fun t ↦ val t F) (hb s) (s : Γ)
      fun g _ h' ↦ (hF _).trans (hx0 _ h')
    rw [← h3]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hF, hx]
    rfl
  rw [← h1']
  refine le_trans ?_ (T.le_opNorm F)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [h2]
  rw [Finset.sum_coe_sort K fun s ↦ ‖val s (T F)‖ ^ 2]
  exact sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (hval (T F))

omit [CompleteSpace E] in
/-- **The norm is attained on finite sections, lower bound by approximation**: let [the norm of a
function be the ℓ²-norm of its values](hyp:hval) and [T act by the matrix with entries b(s, s
t⁻¹)](hyp:hb,hT). If [the finitely supported functions are approximated, value by value, by elements
of the space with the same support](hyp:hext), then [the finite submatrices have norm at most the
norm of T](goal). -/
theorem norm_sectionMatrix_le_of_approx (hext : ∀ (K : Finset Γ) (x : Γ → E) (ε : ℝ), 0 < ε →
      ∃ F : V, (∀ t ∉ K, val t F = 0) ∧ ∀ t ∈ K, ‖val t F - x t‖ < ε) (K : Finset Γ) :
    ‖matrixOperatorFun (sectionMatrix b K)‖ ≤ ‖T‖ := by
  classical
  let M := matrixOperatorFun (sectionMatrix b K)
  let P : V → PiLp 2 (fun _ : K ↦ E) := fun F ↦ WithLp.toLp 2 fun t : K ↦ val t F
  have h1 (F : V) (hF : ∀ t ∉ K, val t F = 0) : ‖M (P F)‖ ≤ ‖T‖ * ‖P F‖ := by
    have h2 : ‖F‖ ^ 2 = ‖P F‖ ^ 2 := by
      refine (hval F).unique ?_
      rw [PiLp.norm_sq_eq_of_L2]
      change HasSum _ (∑ t : K, ‖val t F‖ ^ 2)
      rw [Finset.sum_coe_sort K fun t ↦ ‖val t F‖ ^ 2]
      refine hasSum_sum_of_ne_finset_zero fun t ht ↦ ?_
      rw [hF t ht, norm_zero, zero_pow two_ne_zero]
    have h2' : ‖F‖ = ‖P F‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
    have h3 (s : K) : M (P F) s = val s (T F) := by
      rw [matrixOperatorFun_apply, hT]
      exact sum_section_eq (K := K) (x := fun t ↦ val t F) (hb s) (s : Γ) fun g _ h' ↦ hF _ h'
    rw [← h2']
    refine le_trans ?_ (T.le_opNorm F)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [h3]
    rw [Finset.sum_coe_sort K fun s ↦ ‖val s (T F)‖ ^ 2]
    exact sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (hval (T F))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  have hclosed : IsClosed {ξ : PiLp 2 (fun _ : K ↦ E) | ‖M ξ‖ ≤ ‖T‖ * ‖ξ‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  let x : Γ → E := fun t ↦ if ht : t ∈ K then ξ ⟨t, ht⟩ else 0
  have hx (t : K) : x t = ξ t := dif_pos t.2
  choose F hF0 hF using fun n : ℕ ↦ hext K x (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : Filter.Tendsto (fun n ↦ P (F n)) Filter.atTop (nhds ξ) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto ξ.ofLp).comp (tendsto_pi_nhds.mpr fun t ↦ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hx]
    exact (hF n t t.2).le
  exact hclosed.closure_subset
    (mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ h1 _ (hF0 n)))

end Toolkit.Foundations.Operator
