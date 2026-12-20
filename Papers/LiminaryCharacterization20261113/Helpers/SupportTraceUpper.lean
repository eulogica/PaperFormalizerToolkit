module

public import Papers.LiminaryCharacterization20261113.Helpers.SupportTraceLower
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Finite support bounds for positive contraction traces -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Helpers InnerProductSpace
open scoped Topology ENNReal CStarAlgebra NNReal

/-- If [a finite family of vectors is orthonormal](hyp:he), then [the sum of the squared
norms of its orthogonal projections onto a finite-dimensional subspace is at most the
dimension of that subspace](goal). -/
-- @node: sum_norm_projection_le_finrank
lemma sum_norm_projection_le_finrank {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e) :
    ∑ j, ‖V.orthogonalProjectionOnto (e j)‖ ^ 2 ≤ Module.finrank ℂ V := by
  classical
  let b := stdOrthonormalBasis ℂ V
  calc
    ∑ j, ‖V.orthogonalProjectionOnto (e j)‖ ^ 2 =
        ∑ j, ∑ k, ‖inner ℂ (e j) (b k : H)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← b.sum_sq_norm_inner_left]
      apply Finset.sum_congr rfl
      intro k _
      rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ = ∑ k, ∑ j, ‖inner ℂ (e j) (b k : H)‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k : Fin (Module.finrank ℂ V), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Submodule.norm_coe, b.orthonormal.norm_eq_one, one_pow] using
        he.sum_inner_products_le (s := Finset.univ) (b k : H)
    _ = Module.finrank ℂ V := by simp

/-- If [an operator is self-adjoint](hyp:hS), [has norm at most one](hyp:hnorm), and
[maps every vector into a given finite-dimensional subspace](hyp:hrange), then [the real
part of its inner product with any input vector is at most the squared norm of that
vector's orthogonal projection onto the subspace](goal). -/
-- @node: re_inner_le_norm_projection_sq
lemma re_inner_le_norm_projection_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Submodule ℂ H)
    [FiniteDimensional ℂ V] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hnorm : ‖S‖ ≤ 1) (hrange : ∀ x, S x ∈ V) (x : H) :
    (inner ℂ (S x) x).re ≤ ‖V.orthogonalProjectionOnto x‖ ^ 2 := by
  let p := V.orthogonalProjectionOnto x
  have hinner (y : H) : inner ℂ (S y) x = inner ℂ (S y) (p : H) := by
    exact (V.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨S y, hrange y⟩ x).symm
  have hSp : S x = S (p : H) := by
    apply ext_inner_left ℂ
    intro y
    exact (hS.isSymmetric y x).symm.trans
      ((hinner y).trans (hS.isSymmetric y (p : H)))
  rw [hinner, hSp]
  calc
    (inner ℂ (S (p : H)) (p : H)).re ≤ ‖S (p : H)‖ * ‖(p : H)‖ :=
      re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖(p : H)‖ * ‖(p : H)‖ := by
      gcongr
      exact (S.le_opNorm _).trans (by
        simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (p : H)))
    _ = ‖p‖ ^ 2 := by rw [Submodule.norm_coe]; ring

/-- If [an operator is self-adjoint](hyp:hS), [has norm at most one](hyp:hnorm), and
[has range contained in a given finite-dimensional subspace](hyp:hrange), then [its
positive-operator trace is at most the dimension of that subspace](goal). -/
-- @node: positiveOperatorTrace_le_finrank_of_supported_contraction
lemma positiveOperatorTrace_le_finrank_of_supported_contraction {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hnorm : ‖S‖ ≤ 1) (hrange : ∀ x, S x ∈ V) :
    positiveOperatorTrace S ≤ (Module.finrank ℂ V : ℝ≥0∞) := by
  unfold positiveOperatorTrace
  refine iSup_le fun n ↦ iSup_le fun e ↦ iSup_le fun he ↦ ?_
  calc
    ∑ j, ENNReal.ofReal (inner ℂ (S (e j)) (e j)).re ≤
        ∑ j, ENNReal.ofReal (‖V.orthogonalProjectionOnto (e j)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact ENNReal.ofReal_le_ofReal (re_inner_le_norm_projection_sq V hS hnorm hrange (e j))
    _ = ENNReal.ofReal (∑ j, ‖V.orthogonalProjectionOnto (e j)‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    _ ≤ ENNReal.ofReal (Module.finrank ℂ V) :=
      ENNReal.ofReal_le_ofReal (sum_norm_projection_le_finrank V e he)
    _ = (Module.finrank ℂ V : ℝ≥0∞) := by simp

/-- For [a positive integer m](hyp:m) and [a nonnegative real number s](hyp:s), [the
scalar rank cutoff equals s times the ratio of m to the maximum of one and m times
s](goal). -/
-- @node: rankCutoff_factor
lemma rankCutoff_factor (m : {m : ℕ // 0 < m}) (s : ℝ≥0) :
    rankCutoff m s = s * ((m.1 : ℝ≥0) / max 1 ((m.1 : ℝ≥0) * s)) := by
  by_cases hs : (m.1 : ℝ≥0) * s ≤ 1
  · rw [rankCutoff, min_eq_right hs, max_eq_left hs, div_one, mul_comm]
  · have hpos : 0 < (m.1 : ℝ≥0) * s := lt_trans zero_lt_one (lt_of_not_ge hs)
    rw [rankCutoff, min_eq_left (le_of_not_ge hs), max_eq_right (le_of_not_ge hs)]
    rw [← mul_div_assoc, mul_comm s, div_self (ne_of_gt hpos)]

/-- If [an operator T is positive](hyp:hT), then [applying any of its rank cutoffs to
any vector produces a vector in the range of T](goal). -/
-- @node: rankCutoffElement_apply_mem_range
lemma rankCutoffElement_apply_mem_range {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : Positive T) (m : ℕ) (x : H) :
    rankCutoffElement T m x ∈ LinearMap.range T.toLinearMap := by
  let := CStarAlgebra.spectralOrder (H →L[ℂ] H)
  have := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
  let k : {m : ℕ // 0 < m} := ⟨m + 1, Nat.succ_pos m⟩
  let g : ℝ≥0 → ℝ≥0 := fun s ↦ (k.1 : ℝ≥0) / max 1 ((k.1 : ℝ≥0) * s)
  have hg : Continuous g := by
    dsimp [g]
    first
    | fun_prop
    | fun_prop (disch := intro s; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have heq : rankCutoffElement T m = T * cfc g T := by
    change cfcₙ (rankCutoff k) T = _
    rw [cfcₙ_eq_cfc (continuous_rankCutoff k).continuousOn (rankCutoff_zero k)]
    have hf : rankCutoff k = fun s ↦ s * g s := funext (rankCutoff_factor k)
    rw [hf, cfc_mul (fun s : ℝ≥0 ↦ s) g T continuous_id.continuousOn hg.continuousOn]
    have hid : cfc (fun s : ℝ≥0 ↦ s) T = T := cfc_id' ℝ≥0 T hT
    rw [hid]
  exact ⟨cfc g T x, by rw [heq]; rfl⟩

/-- If [an operator T is positive](hyp:hT), then [the positive-operator trace of each
rank cutoff of T is at most the extended Hilbert dimension of the closure of its
range](goal). -/
-- @node: positiveOperatorTrace_rankCutoffElement_le_supportDimension
lemma positiveOperatorTrace_rankCutoffElement_le_supportDimension {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : Positive T) (m : ℕ) :
    positiveOperatorTrace (rankCutoffElement T m) ≤
      (hilbertDimension ((LinearMap.range T.toLinearMap).topologicalClosure)).toENNReal := by
  classical
  let V := (LinearMap.range T.toLinearMap).topologicalClosure
  change _ ≤ (hilbertDimension V).toENNReal
  by_cases hfd : FiniteDimensional ℂ V
  · let := hfd
    have hself : IsSelfAdjoint (rankCutoffElement T m) := by
      let := CStarAlgebra.spectralOrder (H →L[ℂ] H)
      have := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
      exact IsSelfAdjoint.of_nonneg (rankCutoffElement_positive T m)
    have h := positiveOperatorTrace_le_finrank_of_supported_contraction V hself
      (rankCutoffElement_norm_le_one T m)
      (fun x ↦ Submodule.le_topologicalClosure _ (rankCutoffElement_apply_mem_range hT m x))
    simpa [hilbertDimension, hfd] using h
  · simp [hilbertDimension, hfd]

/-- If [an operator T is positive](hyp:hT), then [the supremum of the positive-operator
traces of its rank cutoffs equals the extended Hilbert dimension of the closure of its
range](goal). -/
-- @node: iSup_rankCutoff_trace_eq_supportDimension
lemma iSup_rankCutoff_trace_eq_supportDimension {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Positive T) :
    (⨆ m, positiveOperatorTrace (rankCutoffElement T m)) =
      (hilbertDimension ((LinearMap.range T.toLinearMap).topologicalClosure)).toENNReal := by
  exact le_antisymm (iSup_le fun m ↦
    positiveOperatorTrace_rankCutoffElement_le_supportDimension hT m)
    (supportDimension_le_iSup_rankCutoff_trace hT)

/-- If [an algebra element a is positive](hyp:ha), then [at every point of the spectrum,
the representation trace of each rank cutoff of a is at most the dimension of the
closed range of the operator representing a](goal). -/
-- @node: representationTrace_rankCutoffElement_le_elementWeight
lemma representationTrace_rankCutoffElement_le_elementWeight
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a)
    (m : ℕ) (t : Spectrum A) :
    representationTrace (rankCutoffElement a m) t ≤ (elementWeight a t).toENNReal := by
  let π := Quotient.out t
  have hpos : Positive (π.ρ a) := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    let := CStarAlgebra.spectralOrder (π.H →L[ℂ] π.H)
    have := CStarAlgebra.spectralOrderedRing (π.H →L[ℂ] π.H)
    exact map_nonneg π.ρ ha
  have hrank : elementWeight a t =
      hilbertDimension ((LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) := by
    change elementRank a t = π.closedRangeDimension a
    conv_lhs => rw [← Quotient.out_eq t]
    rfl
  rw [hrank]
  change positiveOperatorTrace (π.ρ (rankCutoffElement a m)) ≤ _
  rw [representation_map_rankCutoffElement π ha]
  exact positiveOperatorTrace_rankCutoffElement_le_supportDimension hpos m

/-- If [an algebra element a is positive](hyp:ha), then [at each point of the spectrum,
the supremum of its rank cutoff representation traces equals the dimension of the
closed range of the operator representing a](goal). -/
-- @node: iSup_representationTrace_rankCutoffElement_eq_elementWeight
lemma iSup_representationTrace_rankCutoffElement_eq_elementWeight
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a) (t : Spectrum A) :
    (⨆ m, representationTrace (rankCutoffElement a m) t) = (elementWeight a t).toENNReal := by
  exact le_antisymm (iSup_le fun m ↦
    representationTrace_rankCutoffElement_le_elementWeight ha m t)
    (elementWeight_le_iSup_representationTrace_rankCutoffElement ha t)

/-- If [an algebra element a is positive](hyp:ha) and [the Archbold–Somerset trace estimate
holds](hyp:htrace), then [for every sequence in the spectrum, the sum of the closed-range
dimensions of a over all limits of the sequence is at most the lower limit of those
dimensions along the sequence](goal). -/
-- @node: elementWeight_weightInequality_of_positive
lemma elementWeight_weightInequality_of_positive
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    WeightInequality (elementWeight a) := by
  exact elementWeight_inequality_of_trace_approximants a (rankCutoffElement a)
    (rankCutoffElement_positive a) (representationTrace_rankCutoffElement_monotone a)
    (iSup_representationTrace_rankCutoffElement_eq_elementWeight ha) htrace

/-- On a second-countable spectrum, if [an algebra element a is positive](hyp:ha) and
[the Archbold–Somerset trace estimate holds](hyp:htrace), then [the closed-range dimension
function of a is a weight: its values are extended natural numbers, and its sum over
all limits of any sequence is at most its lower limit along that sequence](goal). -/
-- @node: elementWeight_isWeight_of_positive
lemma elementWeight_isWeight_of_positive
    {A : Type u} [NonUnitalCStarAlgebra A] [SecondCountableTopology (Spectrum A)]
    {a : A} (ha : Positive a) (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (elementWeight a) := by
  exact elementWeight_isWeight_of_rankCutoff_trace_le ha
    (representationTrace_rankCutoffElement_le_elementWeight ha) htrace

end Papers.LiminaryCharacterization20261113
