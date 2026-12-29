module

public import Toolkit.Staging.MeasurableFields.FieldOperator
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Decomposable operators

Let (X, μ) be a finite measure space, and let H and K be separable Hilbert spaces. A bounded
operator from L²(X, H) to L²(X, K) that commutes with the restrictions to all measurable sets is
given by a bounded measurable field of operators. This is von Neumann's theorem on decomposable
operators in the case of a constant field of Hilbert spaces.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.MeasurableFields

open MeasureTheory TopologicalSpace Filter Topology
open scoped ENNReal InnerProductSpace

universe u v w w'

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {H : Type v}
  {K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [SeparableSpace K]

/-- For [an operator S that commutes with the restrictions](hyp:hS), [the image of a constant
function v is bounded by ‖S‖‖v‖ almost everywhere](goal). -/
theorem ae_norm_apply_const_le {S : Lp H 2 μ →L[ℂ] Lp K 2 μ}
    (hS : ∀ (A : Set X) (hA : MeasurableSet A) (f : Lp H 2 μ),
      S (restriction H μ hA f) = restriction K μ hA (S f)) (v : H) :
    ∀ᵐ x ∂μ, ‖S (Lp.constL 2 μ ℂ v) x‖ ≤ ‖S‖ * ‖v‖ := by
  have h1 : (fun x ↦ ‖S (Lp.constL 2 μ ℂ v) x‖ ^ 2) ≤ᵐ[μ] fun _ ↦ (‖S‖ * ‖v‖) ^ 2 := by
    refine ae_le_of_forall_setIntegral_le ?_ (integrable_const _) fun A hA _ ↦ ?_
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    · rw [← norm_restriction_sq hA, ← hS A hA]
      have h2 := S.le_opNorm (restriction H μ hA (Lp.constL 2 μ ℂ v))
      have h3 : ‖restriction H μ hA (Lp.constL 2 μ ℂ v)‖ ^ 2 = ∫ _ in A, ‖v‖ ^ 2 ∂μ := by
        rw [norm_restriction_sq]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) v] with x hx
        have h4 : (Lp.constL 2 μ ℂ v : Lp H 2 μ) x = v := hx
        rw [h4]
      calc ‖S (restriction H μ hA (Lp.constL 2 μ ℂ v))‖ ^ 2
          ≤ (‖S‖ * ‖restriction H μ hA (Lp.constL 2 μ ℂ v)‖) ^ 2 := by gcongr
        _ = ∫ _ in A, (‖S‖ * ‖v‖) ^ 2 ∂μ := by
          rw [mul_pow, h3, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
          ring
  filter_upwards [h1] with x hx
  exact abs_le_of_sq_le_sq' hx (by positivity) |>.2

variable [CompleteSpace K]

/-- **Decomposable operators**: [an operator that commutes with the restrictions to all measurable
sets](hyp:hS) [is given by a bounded measurable field](goal). The Hilbert space H is assumed to have
[a countable basis](hyp:b). -/
theorem exists_field_of_commute_restriction {ι : Type w'} [Countable ι] (b : HilbertBasis ι ℂ H)
    {S : Lp H 2 μ →L[ℂ] Lp K 2 μ} (hS : ∀ (A : Set X) (hA : MeasurableSet A) (f : Lp H 2 μ),
      S (restriction H μ hA f) = restriction K μ hA (S f)) :
    ∃ (T : X → H →L[ℂ] K) (hT : IsBoundedField μ T), (∀ x, ‖T x‖ ≤ ‖S‖) ∧ fieldOperator hT = S := by
  classical
  let s (i : ι) : X → K := S (Lp.constL 2 μ ℂ (b i))
  have hs (i : ι) : StronglyMeasurable (s i) := Lp.stronglyMeasurable _
  let e : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ b
  let t (x : X) : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ fun i ↦ s i x
  have he : DenseRange e := by
    have h1 : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
    have h2 : (LinearMap.range e : Set H) = Submodule.span ℂ (Set.range b) := by
      rw [Finsupp.range_linearCombination]
    change Dense (LinearMap.range e : Set H)
    rw [h2]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h1
  -- the bound for one combination
  have h1 (c : ι →₀ ℂ) : ∀ᵐ x ∂μ, S (Lp.constL 2 μ ℂ (e c)) x = t x c := by
    have h2 : S (Lp.constL 2 μ ℂ (e c)) =
        ∑ i ∈ c.support, c i • S (Lp.constL 2 μ ℂ (b i)) := by
      change S (Lp.constL 2 μ ℂ (Finsupp.linearCombination ℂ b c)) = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
      simp only [map_smul]
    rw [h2]
    filter_upwards [Lp.coeFn_finsetSum c.support fun i ↦ c i • S (Lp.constL 2 μ ℂ (b i)),
      (ae_all_iff (ι := ι)).mpr fun i ↦ Lp.coeFn_smul (c i) (S (Lp.constL 2 μ ℂ (b i)))]
      with x h3 h4
    rw [h3, Finset.sum_apply]
    simp only [h4]
    exact (Finsupp.linearCombination_apply ℂ c).symm
  have h2 (c : ι →₀ ℂ) : ∀ᵐ x ∂μ, ‖t x c‖ ≤ ‖S‖ * ‖e c‖ := by
    filter_upwards [h1 c, ae_norm_apply_const_le hS (e c)] with x h3 h4
    rwa [← h3]
  -- the bound for all combinations
  have h3 : ∀ᵐ x ∂μ, ∀ c, ‖t x c‖ ≤ ‖S‖ * ‖e c‖ := by
    let ext (F : Finset ι) (c : F → ℂ) : ι →₀ ℂ := ∑ i : F, Finsupp.single i.1 (c i)
    have h4 (F : Finset ι) (n : ℕ) : ∀ᵐ x ∂μ,
        ‖t x (ext F (denseSeq (F → ℂ) n))‖ ≤ ‖S‖ * ‖e (ext F (denseSeq (F → ℂ) n))‖ := h2 _
    filter_upwards [ae_all_iff.mpr fun F ↦ ae_all_iff.mpr fun n ↦ h4 F n] with x hx c
    have h5 (F : Finset ι) (c : F → ℂ) : ‖t x (ext F c)‖ ≤ ‖S‖ * ‖e (ext F c)‖ := by
      have h6 : IsClosed {c : F → ℂ | ‖t x (ext F c)‖ ≤ ‖S‖ * ‖e (ext F c)‖} := by
        simp only [t, e, ext, map_sum, Finsupp.linearCombination_single]
        exact isClosed_le (by fun_prop) (by fun_prop)
      have h7 : Set.range (denseSeq (F → ℂ)) ⊆ {c | ‖t x (ext F c)‖ ≤ ‖S‖ * ‖e (ext F c)‖} := by
        rintro _ ⟨n, rfl⟩
        exact hx F n
      exact h6.closure_subset_iff.mpr h7 (denseRange_denseSeq (F → ℂ) c)
    have h6 : ext c.support (fun i ↦ c i) = c :=
      (Finset.sum_coe_sort c.support fun i ↦ Finsupp.single i (c i)).trans (Finsupp.sum_single c)
    rw [← h6]
    exact h5 _ _
  -- the field
  let Z : Set X := (toMeasurable μ {x | ¬ ∀ c, ‖t x c‖ ≤ ‖S‖ * ‖e c‖})ᶜ
  have hZ : MeasurableSet Z := (measurableSet_toMeasurable _ _).compl
  have hZμ : ∀ᵐ x ∂μ, x ∈ Z := by
    rw [ae_iff]
    simp only [Z, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact h3
  have hZt {x : X} (hx : x ∈ Z) (c : ι →₀ ℂ) : ‖t x c‖ ≤ ‖S‖ * ‖e c‖ := by
    by_contra h
    exact hx (subset_toMeasurable _ _ fun h4 ↦ h (h4 c))
  let T (x : X) : H →L[ℂ] K := Z.indicator (fun x ↦ (t x).extendOfNorm e) x
  have hTe (x : X) (c : ι →₀ ℂ) : T x (e c) = Z.indicator (fun x ↦ t x c) x := by
    by_cases hx : x ∈ Z
    · simp only [T, Set.indicator_of_mem hx]
      exact LinearMap.extendOfNorm_eq he ⟨‖S‖, hZt hx⟩ c
    · simp only [T, Set.indicator_of_notMem hx, zero_apply]
  have hTn (x : X) : ‖T x‖ ≤ ‖S‖ := by
    by_cases hx : x ∈ Z
    · simp only [T, Set.indicator_of_mem hx]
      exact LinearMap.opNorm_extendOfNorm_le he (norm_nonneg S) (hZt hx)
    · simp only [T, Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg S
  have hT : IsBoundedField μ T := by
    refine ⟨fun v ↦ ?_, ‖S‖, .of_forall hTn⟩
    obtain ⟨c, hc, hcv⟩ := mem_closure_iff_seq_limit.mp (he v)
    choose d hd using hc
    refine stronglyMeasurable_of_tendsto (f := fun n x ↦ T x (e (d n))) atTop (fun n ↦ ?_)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    · simp only [hTe]
      refine StronglyMeasurable.indicator ?_ hZ
      simp only [t, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hs i).const_smul _
    · simp only [hd]
      exact ((T x).continuous.tendsto v).comp hcv
  refine ⟨T, hT, hTn, ?_⟩
  -- the operator of the field
  have h4 (v : H) : fieldOperator hT (Lp.constL 2 μ ℂ v) = S (Lp.constL 2 μ ℂ v) := by
    have h5 : (fieldOperator hT).comp (Lp.constL 2 μ ℂ) = S.comp (Lp.constL 2 μ ℂ) := by
      refine ContinuousLinearMap.coeFn_injective (he.equalizer
        (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun c ↦ ?_))
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldOperator hT (Lp.constL 2 μ ℂ (e c)), h1 c, hZμ,
        Lp.coeFn_const (p := 2) (μ := μ) (e c)] with x h6 h7 h8 h9
      have h10 : (Lp.constL 2 μ ℂ (e c) : Lp H 2 μ) x = e c := h9
      change (fieldOperator hT (Lp.constL 2 μ ℂ (e c))) x = S (Lp.constL 2 μ ℂ (e c)) x
      rw [h6, h7, h10, hTe, Set.indicator_of_mem h8]
    exact congrArg (fun R : H →L[ℂ] Lp K 2 μ ↦ R v) h5
  refine ext_restriction_const fun A hA v ↦ ?_
  rw [hS A hA, ← h4]
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOperator hT (restriction H μ hA (Lp.constL 2 μ ℂ v)),
    coeFn_restriction hA (Lp.constL 2 μ ℂ v : Lp H 2 μ),
    coeFn_restriction hA (fieldOperator hT (Lp.constL 2 μ ℂ v)),
    coeFn_fieldOperator hT (Lp.constL 2 μ ℂ v)] with x h5 h6 h7 h8
  rw [h5, h6, h7]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h8]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]

end Toolkit.Foundations.Operator.MeasurableFields
