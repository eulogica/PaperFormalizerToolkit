module

public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Positive functional-calculus cutoffs and increasing represented traces -/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped NNReal CStarAlgebra InnerProductSpace Topology

/-- For [a positive integer m](hyp:m) and [a nonnegative scalar s](hyp:s),
[the scalar cutoff](goal) is the smaller of one and m times s. -/
-- @node: rankCutoff
def rankCutoff (m : {m : ℕ // 0 < m})
    (s : ℝ≥0) : ℝ≥0 := -- @realizes s(nonnegative scalar argument)
  min 1 ((m.1 : ℝ≥0) * s)

-- @node: continuous_rankCutoff
/-- For each [positive integer m](hyp:m), [the scalar cutoff is continuous](goal). -/
@[fun_prop] lemma continuous_rankCutoff (m : {m : ℕ // 0 < m}) :
    Continuous (rankCutoff m) := by
  unfold rankCutoff
  fun_prop

-- @node: rankCutoff_zero
/-- For each [positive integer m](hyp:m), [the scalar cutoff at zero equals zero](goal). -/
lemma rankCutoff_zero (m : {m : ℕ // 0 < m}) : rankCutoff m 0 = 0 := by
  simp [rankCutoff]

-- @node: rankCutoff_le_one
/-- For any [positive integer m](hyp:m) and [nonnegative scalar s](hyp:s),
[the scalar cutoff at s is at most one](goal). -/
lemma rankCutoff_le_one (m : {m : ℕ // 0 < m}) (s : ℝ≥0) : rankCutoff m s ≤ 1 :=
  min_le_left _ _

-- @node: rankCutoff_mono_index
/-- If [the positive integer m is at most n](hyp:hmn), then at any [nonnegative scalar s](hyp:s),
[the cutoff with multiplier m is at most the cutoff with multiplier n](goal). -/
lemma rankCutoff_mono_index {m n : {m : ℕ // 0 < m}} (hmn : m.1 ≤ n.1)
    (s : ℝ≥0) : rankCutoff m s ≤ rankCutoff n s := by
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (show 0 ≤ s from bot_le))

/-- If [s is strictly positive](hyp:hs), then [the cutoff with multiplier m + 1 equals
one for all sufficiently large natural numbers m](goal). -/
-- @node: rankCutoff_eventually_one
lemma rankCutoff_eventually_one {s : ℝ≥0} (hs : 0 < s) :
    ∀ᶠ m : ℕ in Filter.atTop, rankCutoff ⟨m + 1, Nat.succ_pos m⟩ s = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (s⁻¹)
  apply Filter.eventually_atTop.mpr
  refine ⟨N, fun m hm ↦ ?_⟩
  apply min_eq_left
  calc
    1 = s⁻¹ * s := (inv_mul_cancel₀ (ne_of_gt hs)).symm
    _ ≤ ((m + 1 : ℕ) : ℝ≥0) * s := by
      apply mul_le_mul_of_nonneg_right (hN.trans ?_) (show 0 ≤ s from bot_le)
      exact_mod_cast Nat.le_succ_of_le hm

/-- For [a possibly nonunital C*-algebra A](hyp:A), [an element a of A](hyp:a), and
[a natural-number index m](hyp:m), [the cutoff element](goal) is obtained by choosing
[the spectral order on A](step:1), using [its compatible ordered-ring structure](step:2),
and [applying continuous functional calculus to the scalar cutoff with multiplier m + 1
at a](step:3). -/
-- @node: rankCutoffElement
noncomputable def rankCutoffElement {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (m : ℕ) : A := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) a

-- @node: rankCutoffElement_positive
/-- For any element a of a possibly nonunital C*-algebra and any natural-number index m,
[the cutoff element of a at index m is positive](goal). -/
lemma rankCutoffElement_positive {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (m : ℕ) : Positive (rankCutoffElement a m) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  change 0 ≤ cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) a
  exact cfcₙ_nonneg_of_predicate (R := ℝ≥0)

-- @node: rankCutoffElement_sub_positive
/-- If [m is at most n](hyp:hmn), then for any element a of a possibly nonunital
C*-algebra, [the cutoff element at index n minus the cutoff element at index m is
positive](goal). -/
lemma rankCutoffElement_sub_positive {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) {m n : ℕ} (hmn : m ≤ n) :
    Positive (rankCutoffElement a n - rankCutoffElement a m) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  change 0 ≤ rankCutoffElement a n - rankCutoffElement a m
  apply sub_nonneg.mpr
  change cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) a ≤
    cfcₙ (rankCutoff ⟨n + 1, Nat.succ_pos n⟩) a
  apply cfcₙ_mono (fun s _ ↦ rankCutoff_mono_index (Nat.add_le_add_right hmn 1) s)
    (continuous_rankCutoff _).continuousOn (continuous_rankCutoff _).continuousOn
    (rankCutoff_zero _) (rankCutoff_zero _)

-- @node: rankCutoffElement_norm_le_one
/-- For any element a of a possibly nonunital C*-algebra and any natural-number index m,
[the cutoff element of a at index m has norm at most one](goal). -/
lemma rankCutoffElement_norm_le_one {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (m : ℕ) : ‖rankCutoffElement a m‖ ≤ 1 := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  change (‖cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) a‖₊ : ℝ) ≤ (1 : ℝ≥0)
  apply NNReal.coe_le_coe.mpr
  exact nnnorm_cfcₙ_nnreal_le (fun s _ ↦ rankCutoff_le_one _ s)

/-- If [a is positive](hyp:ha), then for any Hilbert-space representation and any
natural-number index m, [the image of the cutoff element of a equals the cutoff element
of the image of a](goal). -/
-- @node: representation_map_rankCutoffElement
lemma representation_map_rankCutoffElement {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) {a : A} (ha : Positive a) (m : ℕ) :
    π.ρ (rankCutoffElement a m) = rankCutoffElement (π.ρ a) m := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder (π.H →L[ℂ] π.H)
  have := CStarAlgebra.spectralOrderedRing (π.H →L[ℂ] π.H)
  change π.ρ (cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) a) =
    cfcₙ (rankCutoff ⟨m + 1, Nat.succ_pos m⟩) (π.ρ a)
  exact π.ρ.map_cfcₙ _ a (continuous_rankCutoff _).continuousOn
    (rankCutoff_zero _) (map_continuous π.ρ) ha (map_nonneg π.ρ ha)

/-- If [a is positive](hyp:ha), then in any Hilbert-space representation and for every
vector x, [the real part of the inner product of the image of a applied to x with x is
nonnegative](goal). -/
-- @node: represented_positive_re_inner_nonneg
lemma represented_positive_re_inner_nonneg {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) {a : A} (ha : Positive a) (x : π.H) :
    0 ≤ (inner ℂ (π.ρ a x) x).re := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  obtain ⟨b, hb, _, hba⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    (IsSelfAdjoint.of_nonneg ha) (QuasispectrumRestricts.nnreal_of_nonneg ha)
  have hab : a = star b * b := by rw [hb.star_eq, hba]
  rw [hab, map_mul, map_star]
  change 0 ≤ (inner ℂ ((ContinuousLinearMap.adjoint (π.ρ b) ∘L π.ρ b) x) x).re
  have hn := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (π.ρ b) x
  exact (sq_nonneg ‖π.ρ b x‖).trans_eq hn

/-- If [the real quadratic form of S is at most that of T at every vector](hyp:hST),
then [the positive-operator trace of S is at most that of T](goal). -/
-- @node: positiveOperatorTrace_mono_quadratic
lemma positiveOperatorTrace_mono_quadratic {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S T : H →L[ℂ] H}
    (hST : ∀ x, (inner ℂ (S x) x).re ≤ (inner ℂ (T x) x).re) :
    positiveOperatorTrace S ≤ positiveOperatorTrace T := by
  unfold positiveOperatorTrace
  apply iSup_mono
  intro n
  apply iSup_mono
  intro e
  apply iSup_mono
  intro he
  exact Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal (hST (e j))

-- @node: representationTrace_mono_positive_sub
/-- If [b minus a is positive](hyp:hab), then at any point of the representation
spectrum, [the representation trace of a is at most the representation trace of b](goal). -/
lemma representationTrace_mono_positive_sub {A : Type u} [NonUnitalCStarAlgebra A]
    {a b : A} (hab : Positive (b - a)) (t : Spectrum A) :
    representationTrace a t ≤ representationTrace b t := by
  apply positiveOperatorTrace_mono_quadratic
  intro x
  have h := represented_positive_re_inner_nonneg (Quotient.out t) hab x
  simp only [map_sub, sub_apply, inner_sub_left, Complex.sub_re] at h
  exact sub_nonneg.mp h

/-- For any element a and any point of the representation spectrum,
[the representation traces of the cutoff elements of a increase with their
natural-number index](goal). -/
-- @node: representationTrace_rankCutoffElement_monotone
lemma representationTrace_rankCutoffElement_monotone
    {A : Type u} [NonUnitalCStarAlgebra A] (a : A) (t : Spectrum A) :
    Monotone (fun m ↦ representationTrace (rankCutoffElement a m) t) := by
  intro m n hmn
  exact representationTrace_mono_positive_sub (rankCutoffElement_sub_positive a hmn) t

/-- For [a positive integer m](hyp:m) and [a nonnegative scalar s](hyp:s),
[s minus the product of its scalar cutoff with s is at most the reciprocal of m](goal). -/
-- @node: rankCutoff_mul_error_le
lemma rankCutoff_mul_error_le (m : {m : ℕ // 0 < m}) (s : ℝ≥0) :
    s - rankCutoff m s * s ≤ (m.1 : ℝ≥0)⁻¹ := by
  have hm : (0 : ℝ≥0) < m.1 := by exact_mod_cast m.2
  by_cases hs : 1 ≤ (m.1 : ℝ≥0) * s
  · simp [rankCutoff, min_eq_left hs]
  · have hsmall : s ≤ (m.1 : ℝ≥0)⁻¹ := by
      have hms : (m.1 : ℝ≥0) * s ≤ 1 := by
        exact le_of_lt (lt_of_not_ge hs)
      calc
        s = s * ((m.1 : ℝ≥0) * (m.1 : ℝ≥0)⁻¹) := by
          rw [mul_inv_cancel₀ (ne_of_gt hm), mul_one]
        _ = ((m.1 : ℝ≥0) * s) * (m.1 : ℝ≥0)⁻¹ := by ring
        _ ≤ 1 * (m.1 : ℝ≥0)⁻¹ :=
          mul_le_mul_of_nonneg_right hms (inv_nonneg.mpr hm.le)
        _ = (m.1 : ℝ≥0)⁻¹ := by simp
    exact (tsub_le_self).trans hsmall

/-- If [a is positive](hyp:ha), then for each natural-number index m,
[the norm of a minus its cutoff element multiplied by a is at most the reciprocal
of m + 1](goal). -/
-- @node: rankCutoffElement_mul_error_norm_le
lemma rankCutoffElement_mul_error_norm_le {A : Type u} [NonUnitalCStarAlgebra A]
    {a : A} (ha : Positive a) (m : ℕ) :
    ‖a - rankCutoffElement a m * a‖ ≤ ((m : ℝ) + 1)⁻¹ := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let f := rankCutoff ⟨m + 1, Nat.succ_pos m⟩
  have hf : Continuous f := continuous_rankCutoff _
  have hf0 : f 0 = 0 := rankCutoff_zero _
  have hmul (s : ℝ≥0) : f s * s ≤ s := by
    simpa using mul_le_mul_of_nonneg_right (rankCutoff_le_one _ s) (show 0 ≤ s from bot_le)
  have heq : cfcₙ (fun s : ℝ≥0 ↦ s - f s * s) a =
      a - rankCutoffElement a m * a := by
    rw [cfcₙ_tsub (fun s : ℝ≥0 ↦ s) (fun s ↦ f s * s) a
      (fun s _ ↦ hmul s) ha continuous_id.continuousOn rfl
      (hf.mul continuous_id).continuousOn (by simp [hf0])]
    rw [cfcₙ_mul f (fun s : ℝ≥0 ↦ s) a hf.continuousOn hf0
      continuous_id.continuousOn rfl]
    rw [cfcₙ_id' ℝ≥0 a]
    rfl
  rw [← heq]
  have hb : ‖cfcₙ (fun s : ℝ≥0 ↦ s - f s * s) a‖₊ ≤
      ((m + 1 : ℕ) : ℝ≥0)⁻¹ :=
    nnnorm_cfcₙ_nnreal_le (fun s _ ↦ rankCutoff_mul_error_le _ s)
  exact_mod_cast hb

/-- If [a is positive](hyp:ha), then [the products of its cutoff elements with a
converge in norm to a as the natural-number index tends to infinity](goal). -/
-- @node: rankCutoffElement_mul_tendsto
lemma rankCutoffElement_mul_tendsto {A : Type u} [NonUnitalCStarAlgebra A]
    {a : A} (ha : Positive a) :
    Filter.Tendsto (fun m ↦ rankCutoffElement a m * a) Filter.atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun m ↦ norm_nonneg _)
    (fun m ↦ ?_) (by simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  simpa only [norm_sub_rev] using rankCutoffElement_mul_error_norm_le ha m

/-- For any bounded linear operator T on a complex Hilbert space,
[the actions of all cutoff elements of T form an equicontinuous family](goal). -/
-- @node: rankCutoffElement_apply_equicontinuous
lemma rankCutoffElement_apply_equicontinuous {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    Equicontinuous (fun m x ↦ rankCutoffElement T m x) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, fun y hy m ↦ ?_⟩
  have hLip : LipschitzWith 1 (fun y : H ↦ (rankCutoffElement T m : H →L[ℂ] H) y) :=
    ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := (rankCutoffElement T m : H →L[ℂ] H)) (by
      simpa using rankCutoffElement_norm_le_one T m)
  have hd : dist (rankCutoffElement T m x) (rankCutoffElement T m y) ≤ dist x y := by
    simpa using hLip.dist_le_mul x y
  exact hd.trans_lt (by simpa only [dist_comm] using hy)

/-- If [T is positive](hyp:hT), then for any vector y, [the cutoff elements of T
applied to T y converge in norm to T y as the index tends to infinity](goal). -/
-- @node: rankCutoffElement_apply_tendsto_on_range
lemma rankCutoffElement_apply_tendsto_on_range {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : Positive T) (y : H) :
    Filter.Tendsto (fun m ↦ rankCutoffElement T m (T y)) Filter.atTop (𝓝 (T y)) := by
  have h := (rankCutoffElement_mul_tendsto hT)
  exact (continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp h

/-- If [T is positive](hyp:hT) and [x belongs to the closure of the range of T](hyp:hx),
then [the cutoff elements of T applied to x converge in norm to x as the index tends
to infinity](goal). -/
-- @node: rankCutoffElement_apply_tendsto_on_closedRange
lemma rankCutoffElement_apply_tendsto_on_closedRange {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : Positive T) {x : H}
    (hx : x ∈ (LinearMap.range T.toLinearMap).topologicalClosure) :
    Filter.Tendsto (fun m ↦ rankCutoffElement T m x) Filter.atTop (𝓝 x) := by
  have hclosed : IsClosed {y : H | Filter.Tendsto (fun m ↦ rankCutoffElement T m y)
      Filter.atTop (𝓝 y)} :=
    (rankCutoffElement_apply_equicontinuous T).isClosed_setOfPred_tendsto continuous_id
  have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆
      {y : H | Filter.Tendsto (fun m ↦ rankCutoffElement T m y) Filter.atTop (𝓝 y)} := by
    rintro _ ⟨y, rfl⟩
    exact rankCutoffElement_apply_tendsto_on_range hT y
  exact closure_minimal hsub hclosed hx

/-- In any Hilbert-space representation, if [a is positive](hyp:ha) and
[x belongs to the closure of the range of the represented operator a](hyp:hx), then
[the represented cutoff elements of a applied to x converge in norm to x as the index
tends to infinity](goal). -/
-- @node: representation_rankCutoffElement_apply_tendsto_on_closedRange
lemma representation_rankCutoffElement_apply_tendsto_on_closedRange
    {A : Type u} [NonUnitalCStarAlgebra A] (π : HilbertRepresentation.{u, v} A)
    {a : A} (ha : Positive a) {x : π.H}
    (hx : x ∈ (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure) :
    Filter.Tendsto (fun m ↦ π.ρ (rankCutoffElement a m) x) Filter.atTop (𝓝 x) := by
  have hpos : Positive (π.ρ a) := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    let := CStarAlgebra.spectralOrder (π.H →L[ℂ] π.H)
    have := CStarAlgebra.spectralOrderedRing (π.H →L[ℂ] π.H)
    exact map_nonneg π.ρ ha
  simpa only [representation_map_rankCutoffElement π ha] using
    rankCutoffElement_apply_tendsto_on_closedRange hpos hx

end Papers.LiminaryCharacterization20261113
