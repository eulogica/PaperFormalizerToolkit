module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Filter Function
open scoped BigOperators Topology

/-- The real Hilbert space of square-summable sequences. -/
abbrev RealSequenceHilbert := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def hilbertSingle (n : ℕ) : ℝ →L[ℝ] RealSequenceHilbert :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 n

private noncomputable def hilbertEval (n : ℕ) : RealSequenceHilbert →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n

private theorem hilbertEval_single_same (n : ℕ) (t : ℝ) :
    hilbertEval n (hilbertSingle n t) = t := by
  change lp.single (E := fun _ : ℕ ↦ ℝ) 2 n t n = t
  rw [lp.coeFn_single, Pi.single_eq_same]

private theorem hilbertEval_single_ne {n m : ℕ} (h : n ≠ m) (t : ℝ) :
    hilbertEval n (hilbertSingle m t) = 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℝ) 2 m t n = 0
  rw [lp.coeFn_single, Pi.single_eq_of_ne h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def coordinateWeight (φ : ℕ → StrongDual ℝ E) (n : ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ n / (1 + ‖φ n‖)

private theorem coordinateWeight_pos (φ : ℕ → StrongDual ℝ E) (n : ℕ) :
    0 < coordinateWeight φ n := by
  unfold coordinateWeight
  positivity

private noncomputable def coordinateOperator (φ : ℕ → StrongDual ℝ E) (n : ℕ) :
    E →L[ℝ] RealSequenceHilbert :=
  coordinateWeight φ n • (hilbertSingle n).comp (φ n)

private theorem summable_coordinateOperator (φ : ℕ → StrongDual ℝ E) :
    Summable (coordinateOperator φ) := by
  refine summable_geometric_two.of_norm_bounded fun n ↦ ?_
  have hSingle : ‖hilbertSingle n‖ ≤ 1 := by
    apply (hilbertSingle n).opNorm_le_bound zero_le_one
    intro x
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n x‖ ≤ 1 * ‖x‖
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), one_mul]
  have hComp : ‖(hilbertSingle n).comp (φ n)‖ ≤ ‖φ n‖ :=
    ((hilbertSingle n).opNorm_comp_le (φ n)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hSingle (norm_nonneg (φ n)))
  calc
    ‖coordinateOperator φ n‖ = coordinateWeight φ n * ‖(hilbertSingle n).comp (φ n)‖ := by
      rw [coordinateOperator, norm_smul, Real.norm_of_nonneg (coordinateWeight_pos φ n).le]
    _ ≤ coordinateWeight φ n * (1 + ‖φ n‖) :=
      mul_le_mul_of_nonneg_left (hComp.trans (by linarith)) (coordinateWeight_pos φ n).le
    _ = ((1 : ℝ) / 2) ^ n := by
      rw [coordinateWeight, div_mul_cancel₀ _ (by positivity)]

private theorem eval_comp_tsum_coordinateOperator (φ : ℕ → StrongDual ℝ E) (n : ℕ) :
    (hilbertEval n).comp (∑' m, coordinateOperator φ m) = coordinateWeight φ n • φ n := by
  change (ContinuousLinearMap.compL ℝ E RealSequenceHilbert ℝ (hilbertEval n))
      (∑' m, coordinateOperator φ m) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_coordinateOperator φ), tsum_eq_single n]
  · ext x
    change hilbertEval n (coordinateWeight φ n • hilbertSingle n (φ n x)) =
      coordinateWeight φ n • φ n x
    rw [map_smul, hilbertEval_single_same]
  · intro m hm
    ext x
    change hilbertEval n (coordinateWeight φ m • hilbertSingle m (φ m x)) = 0
    rw [map_smul, hilbertEval_single_ne hm.symm, smul_zero]

private theorem zero_comp_coordinateOperator (φ : ℕ → StrongDual ℝ E)
    (k : StrongBidual E) (hk : ∀ n, k (φ n) = 0) (ψ : StrongDual ℝ RealSequenceHilbert)
    (n : ℕ) : k (ψ.comp (coordinateOperator φ n)) = 0 := by
  have h : ψ.comp (coordinateOperator φ n) =
      (coordinateWeight φ n * ψ (hilbertSingle n 1)) • φ n := by
    ext x
    have hSingle : hilbertSingle n (φ n x) = φ n x • hilbertSingle n 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    change ψ (coordinateWeight φ n • hilbertSingle n (φ n x)) = _
    rw [hSingle, map_smul, map_smul]
    change coordinateWeight φ n * (φ n x * ψ (hilbertSingle n 1)) =
      (coordinateWeight φ n * ψ (hilbertSingle n 1)) * φ n x
    ring
  rw [h, map_smul, hk n, smul_zero]

/-- A geometrically weighted sequence of functionals defines a compact Hilbert-valued
operator. The kernel of its second adjoint is exactly the common evaluation kernel. -/
theorem exists_compact_hilbert_operator_with_bidual_kernel (φ : ℕ → StrongDual ℝ E) :
    ∃ R : E →L[ℝ] RealSequenceHilbert, IsCompactOperator R ∧
      ∀ k : StrongBidual E, strongBidualAdjoint R k = 0 ↔ ∀ n, k (φ n) = 0 := by
  classical
  let R := ∑' n, coordinateOperator φ n
  have hSum := summable_coordinateOperator φ
  refine ⟨R, ?_, ?_⟩
  · apply isCompactOperator_of_tendsto hSum.hasSum
    apply Eventually.of_forall
    intro s
    change (∑ n ∈ s, coordinateOperator φ n) ∈
      compactOperator (RingHom.id ℝ) E RealSequenceHilbert
    apply Submodule.sum_mem
    intro n _
    change IsCompactOperator (coordinateWeight φ n • ((hilbertSingle n) ∘ (φ n)))
    exact ((isCompactOperator_of_locallyCompactSpace_dom (φ n)).clm_comp
      (hilbertSingle n)).smul _
  · intro k
    constructor
    · intro hk n
      have h := congrArg (fun z : StrongBidual RealSequenceHilbert ↦ z (hilbertEval n)) hk
      change k ((hilbertEval n).comp R) = 0 at h
      rw [eval_comp_tsum_coordinateOperator, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (coordinateWeight_pos φ n).ne'
    · intro hk
      ext ψ
      let A : (E →L[ℝ] RealSequenceHilbert) →L[ℝ] ℝ :=
        k.comp (ContinuousLinearMap.compL ℝ E RealSequenceHilbert ℝ ψ)
      change A R = 0
      rw [show R = ∑' n, coordinateOperator φ n from rfl, A.map_tsum hSum]
      have hZero : (fun n ↦ A (coordinateOperator φ n)) = fun _ ↦ 0 :=
        funext (zero_comp_coordinateOperator φ k hk ψ)
      rw [hZero, tsum_zero]

/-- Finite linear combinations of the coordinate vectors are dense in ℓ². Their
span is separable since the coordinate vectors are countable and ℝ is separable. -/
theorem realSequenceHilbert_separable : TopologicalSpace.SeparableSpace RealSequenceHilbert := by
  classical
  let v : ℕ → RealSequenceHilbert := fun n ↦ hilbertSingle n 1
  let V := Submodule.span ℝ (Set.range v)
  have hV : TopologicalSpace.IsSeparable (V : Set RealSequenceHilbert) :=
    (Set.countable_range v).isSeparable.span
  have hDense : Dense (V : Set RealSequenceHilbert) := by
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x) ?_
    apply Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro n _
    have hv : hilbertSingle n (x n) = x n • v n := by
      change hilbertSingle n (x n) = x n • hilbertSingle n 1
      rw [← map_smul, smul_eq_mul, mul_one]
    change hilbertSingle n (x n) ∈ V
    rw [hv]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self n))
  exact TopologicalSpace.isSeparable_univ_iff.mp (hDense.closure_eq ▸ hV.closure)

end Papers.ComplexityPolishSubgroups20261115.BidualImages
