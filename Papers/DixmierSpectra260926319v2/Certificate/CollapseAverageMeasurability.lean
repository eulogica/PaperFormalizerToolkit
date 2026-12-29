module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseNaturalCodes
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Borel dependence of finite averages

The average Σ AⱼTAⱼ* of a trace-class operator T depends in a Borel way on T and on the operators
Aⱼ, if the vectors Aⱼv do so for each v. On operators of rank one the average is an explicit sum of
operators of rank one, and these span a dense subspace of the trace class.

It follows that an averaging of a C*-algebra by finite families of its elements satisfies all the
hypotheses of the collapse theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- For [a unit vector e](hyp:he) [the span of the operators of rank one is dense in the trace
class](goal). -/
theorem dense_span_traceRankOne {e : H} (he : ‖e‖ = 1) :
    Dense (Submodule.span ℂ (Set.range fun p : H × H ↦ traceRankOne e p.1 p.2) :
      Set (Schatten1 H)) := by
  refine (traceData H).finiteRank_dense.mono fun T hT ↦ ?_
  let W : Submodule ℂ H := LinearMap.range ((traceData H).toOperator T).toLinearMap
  have : FiniteDimensional ℂ W := hT
  let f := stdOrthonormalBasis ℂ W
  have h1 : T = ∑ i, traceRankOne e (f i : H) (star ((traceData H).toOperator T) (f i)) := by
    apply (traceData H).injective
    rw [map_sum]
    ext x
    simp only [traceRankOne_operator he, sum_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have h3 := congrArg (Subtype.val : W → H)
      (f.sum_repr' ⟨(traceData H).toOperator T x, ⟨x, rfl⟩⟩)
    rw [Submodule.coe_sum] at h3
    exact h3.symm
  rw [h1]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(_, _), rfl⟩

/-- The conjugate of [an operator of rank one](hyp:he) is [an operator of rank one](goal). -/
theorem traceSandwich_traceRankOne {e : H} (he : ‖e‖ = 1) (A : BoundedOperator H) (x y : H) :
    traceSandwich A (star A) (traceRankOne e x y) = traceRankOne e (A x) (A y) := by
  apply (traceData H).injective
  rw [traceSandwich_operator, traceRankOne_operator he, traceRankOne_operator he]
  ext z
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- [The trace class of a separable Hilbert space is separable](goal). -/
theorem separableSpace_schatten1 [Nontrivial H] : SeparableSpace (Schatten1 H) := by
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have h1 : IsSeparable (Set.range fun p : H × H ↦ traceRankOne e p.1 p.2) :=
    isSeparable_range (continuous_traceRankOne he)
  have h2 := h1.span (R := ℂ)
  have h3 := h2.closure
  rw [(dense_span_traceRankOne he).closure_eq] at h3
  exact isSeparable_univ_iff.mp h3

set_option maxHeartbeats 1200000 in
-- The measurable structures on the two Hilbert spaces are compared by unfolding.
/-- For [operators whose vector evaluations are measurable](hyp:hA) [the average of a fixed
trace-class operator is measurable](goal). -/
theorem measurable_traceFiniteMatrixAverage_apply [Nontrivial H] {ι : Type v} [Fintype ι]
    {X : Type w} [MeasurableSpace X] (d : ℕ) (A : X → ι → BoundedOperator H)
    (hA : ∀ i v, @Measurable X H _ (borel H) fun x ↦ A x i v) (T : Schatten1 H) :
    @Measurable X (Schatten1 H) _ (borel (Schatten1 H))
      fun x ↦ traceFiniteMatrixAverage d (A x) T := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (Schatten1 H) := borel _
  have : BorelSpace (Schatten1 H) := ⟨rfl⟩
  have := separableSpace_schatten1 (H := H)
  have : SecondCountableTopology (Schatten1 H) := UniformSpace.secondCountable_of_separable _
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  let V : Submodule ℂ (Schatten1 H) :=
    { carrier := {T | Measurable fun x ↦ traceFiniteMatrixAverage d (A x) T}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact measurable_const
      add_mem' := fun {T W} hT hW ↦ by
        simp only [Set.mem_ofPred_eq, map_add]
        exact Measurable.add hT hW
      smul_mem' := fun c T hT ↦ by
        simp only [Set.mem_ofPred_eq, map_smul]
        exact Measurable.const_smul hT c }
  have hV : IsClosed (V : Set (Schatten1 H)) := by
    refine isClosed_of_closure_subset fun T hT ↦ ?_
    obtain ⟨W, hW, hWT⟩ := mem_closure_iff_seq_limit.mp hT
    exact measurable_of_tendsto_metrizable (f := fun n x ↦ traceFiniteMatrixAverage d (A x) (W n))
      hW (tendsto_pi_nhds.mpr fun x ↦
        ((traceFiniteMatrixAverage d (A x)).continuous.tendsto T).comp hWT)
  have h4 : Submodule.span ℂ (Set.range fun p : H × H ↦ traceRankOne e p.1 p.2) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    let P (v : ι → H × H) : Schatten1 H := (d : ℂ)⁻¹ • ∑ i, traceRankOne e (v i).1 (v i).2
    have hP : Continuous P := by
      refine Continuous.const_smul (continuous_finsetSum _ fun i _ ↦ ?_) _
      exact (continuous_traceRankOne he).comp (continuous_apply i)
    have h5 : (fun x ↦ traceFiniteMatrixAverage d (A x) (traceRankOne e p.1 p.2)) =
        fun x ↦ P fun i ↦ (A x i p.1, A x i p.2) := by
      funext x
      simp only [P, traceFiniteMatrixAverage, smul_apply, sum_apply, traceSandwichCLM_apply,
        traceSandwich_traceRankOne he]
    have h3 : Measurable fun x ↦ fun i ↦ (A x i p.1, A x i p.2) :=
      measurable_pi_iff.mpr fun i ↦ (hA i p.1).prodMk (hA i p.2)
    change Measurable fun x ↦ traceFiniteMatrixAverage d (A x) (traceRankOne e p.1 p.2)
    rw [h5]
    exact hP.measurable.comp h3
  exact closure_minimal h4 hV (dense_span_traceRankOne he T)

set_option maxHeartbeats 1200000 in
-- The measurable structures on the two Hilbert spaces are compared by unfolding.
/-- **Borel dependence of the averages.** For [operators whose vector evaluations are
measurable](hyp:hA) [the average is measurable in the trace-class operator and the parameter
together](goal). -/
theorem measurable_traceFiniteMatrixAverage [Nontrivial H] {ι : Type v} [Fintype ι] {X : Type w}
    [MeasurableSpace X] (d : ℕ) (A : X → ι → BoundedOperator H)
    (hA : ∀ i v, @Measurable X H _ (borel H) fun x ↦ A x i v) :
    @Measurable (Schatten1 H × X) (Schatten1 H)
      (@Prod.instMeasurableSpace _ _ (borel (Schatten1 H)) _) (borel (Schatten1 H))
      fun p ↦ traceFiniteMatrixAverage d (A p.2) p.1 := by
  let _ : MeasurableSpace (Schatten1 H) := borel _
  have : BorelSpace (Schatten1 H) := ⟨rfl⟩
  have := separableSpace_schatten1 (H := H)
  have : SecondCountableTopology (Schatten1 H) := UniformSpace.secondCountable_of_separable _
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun T x ↦ traceFiniteMatrixAverage d (A x) T)
    (fun x ↦ (traceFiniteMatrixAverage d (A x)).continuous)
    fun T ↦ measurable_traceFiniteMatrixAverage_apply d A hA T

/-- [The average of a positive operator](hyp:hT) [is positive](goal). -/
theorem traceFiniteMatrixAverage_nonneg {ι : Type v} [Fintype ι] (A : ι → BoundedOperator H)
    {T : Schatten1 H} (hT : 0 ≤ (traceData H).toOperator T) :
    0 ≤ (traceData H).toOperator (traceFiniteMatrixAverage 1 A T) := by
  rw [traceFiniteMatrixAverage, Nat.cast_one, inv_one, one_smul, sum_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [traceSandwichCLM_apply, traceSandwich_operator]
  change 0 ≤ A i * ((traceData H).toOperator T * star (A i))
  rw [← mul_assoc]
  exact star_right_conjugate_nonneg hT (A i)

/-- [Normalised averages](hyp:hA) [preserve the trace](goal). -/
theorem trace_traceFiniteMatrixAverage {ι : Type v} [Fintype ι] (A : ι → BoundedOperator H)
    (hA : ∑ i, star (A i) * A i = 1) (T : Schatten1 H) :
    (traceData H).trace (traceFiniteMatrixAverage 1 A T) = (traceData H).trace T := by
  have h1 (V : Schatten1 H) : (traceData H).rightMultiply V 1 = V := by
    apply (traceData H).injective
    rw [(traceData H).rightMultiply_operator]
    exact mul_one _
  have h2 := trace_pair_finiteMatrixAverage 1 A 1 T
  have h3 : traceFiniteMatrixDualAverage 1 A 1 = 1 := by
    rw [traceFiniteMatrixDualAverage, Nat.cast_one, inv_one, one_smul]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [mul_one]).trans hA
  rwa [h3, h1, h1] at h2

/-- **The hypotheses of the collapse theorem.** [An averaging of D by finite families of its
elements](hyp:hD) gives, for the irreducible representations of D on the fixed Hilbert spaces, [maps
of the trace class that are positive, preserve the trace, do not increase the trace norm, are Borel
in the operator and the representation together, are natural for unitary equivalences, and tend to
zero in trace norm on every operator of trace zero](goal). -/
theorem HasTraceAveraging.exists_averages {D : Type} [CStarAlgebra D]
    (hD : HasTraceAveraging D) :
    ∃ avg : ∀ (d : Option ℕ) (_ : ℕ) (_ : GNSIrreducibleCode D d),
        Schatten1 (GNSModel (GNSPositiveDimensionIndex d)) →L[ℂ]
          Schatten1 (GNSModel (GNSPositiveDimensionIndex d)),
      (∀ d n π T, 0 ≤ (traceData _).toOperator T → 0 ≤ (traceData _).toOperator (avg d n π T)) ∧
      (∀ d n π T, (traceData _).trace (avg d n π T) = (traceData _).trace T) ∧
      (∀ d n π T, ‖avg d n π T‖ ≤ ‖T‖) ∧
      (∀ d n, @Measurable (Schatten1 (GNSModel (GNSPositiveDimensionIndex d)) ×
          GNSIrreducibleCode D d) (Schatten1 (GNSModel (GNSPositiveDimensionIndex d)))
        (@Prod.instMeasurableSpace _ _ (borel _) _) (borel _) fun p ↦ avg d n p.2 p.1) ∧
      (∀ d n (π ρ : GNSIrreducibleCode D d) (U : GNSModel (GNSPositiveDimensionIndex d) ≃ₗᵢ[ℂ]
          GNSModel (GNSPositiveDimensionIndex d)), (∀ a, ρ.val a = U.conjStarAlgEquiv (π.val a)) →
        ∀ T, avg d n ρ (collapseConjugateDensity T U) =
          collapseConjugateDensity (avg d n π T) U) ∧
      ∀ d π T, (traceData _).trace T = 0 → Tendsto (fun n ↦ ‖avg d n π T‖) atTop (𝓝 0) := by
  obtain ⟨N, b, hb, hMix⟩ := hD
  have h1 (d : Option ℕ) (n : ℕ) (π : GNSIrreducibleCode D d) :
      ∑ j, star (π.val (b n j)) * π.val (b n j) = 1 := by
    simpa using sum_star_mul_self_map (hb n) π.val
  refine ⟨fun d n π ↦ traceFiniteMatrixAverage 1 fun j ↦ π.val (b n j),
    fun d n π T hT ↦ traceFiniteMatrixAverage_nonneg _ hT,
    fun d n π T ↦ trace_traceFiniteMatrixAverage _ (h1 d n π) T,
    fun d n π T ↦ norm_traceFiniteMatrixAverage_le one_ne_zero _
      (sum_star_mul_self_map (hb n) π.val) T, fun d n ↦ ?_, fun d n π ρ U hU T ↦ ?_,
    fun d π T hT ↦ hMix _ π.val π.property T hT⟩
  · refine measurable_traceFiniteMatrixAverage 1
      (fun (π : GNSIrreducibleCode D d) j ↦ π.val (b n j)) fun j v ↦ ?_
    let H := GNSModel (GNSPositiveDimensionIndex d)
    let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
    let _ : MeasurableSpace (RepOn D H) := borel _
    have : BorelSpace (RepOn D H) := ⟨rfl⟩
    let _ : MeasurableSpace H := borel _
    have : BorelSpace H := ⟨rfl⟩
    exact (continuous_pointwiseSOTEval D H (b n j) v).measurable.comp measurable_subtype_coe
  · have h : (fun j ↦ ρ.val (b n j)) = fun j ↦ U.conjStarAlgEquiv (π.val (b n j)) :=
      funext fun j ↦ hU (b n j)
    simp only [h]
    exact traceFiniteMatrixAverage_natural 1 _ _ U

end Papers.DixmierSpectra260926319v2.Certificate
