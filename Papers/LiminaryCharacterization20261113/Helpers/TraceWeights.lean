module

public import Papers.LiminaryCharacterization20261113.Helpers.RankCutoffs
public import Mathlib.Topology.Instances.ENNReal.ENatENNReal
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.ULift

/-! # Passing the trace estimate to representation rank weights -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter
open scoped Topology ENNReal

/-- If [T is a positive operator](hyp:hT), [a finite family of n vectors is
orthonormal](hyp:he), and [each vector lies in the closure of the range of T](hyp:hsupport),
then [the sum of the nonnegative real parts of the inner products of their cutoff images
with the original vectors converges to n as the cutoff index increases](goal). -/
-- @node: rankCutoff_orthonormal_traceSum_tendsto
lemma rankCutoff_orthonormal_traceSum_tendsto {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Positive T)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e)
    (hsupport : ∀ j, e j ∈ (LinearMap.range T.toLinearMap).topologicalClosure) :
    Tendsto (fun m ↦ ∑ j : Fin n,
      ENNReal.ofReal (inner ℂ (rankCutoffElement T m (e j)) (e j)).re)
      atTop (𝓝 (n : ℝ≥0∞)) := by
  have hlim (j : Fin n) : Tendsto (fun m ↦
      ENNReal.ofReal (inner ℂ (rankCutoffElement T m (e j)) (e j)).re)
      atTop (𝓝 1) := by
    have hi : Tendsto (fun m ↦ inner ℂ (rankCutoffElement T m (e j)) (e j))
        atTop (𝓝 (inner ℂ (e j) (e j))) :=
      (rankCutoffElement_apply_tendsto_on_closedRange hT (hsupport j)).inner
        tendsto_const_nhds
    have h := ENNReal.tendsto_ofReal
      (Complex.continuous_re.continuousAt.tendsto.comp hi)
    simpa [inner_self_eq_norm_sq_to_K, he.norm_eq_one] using h
  simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hlim j)

/-- If [T is a positive operator](hyp:hT), [a family of n vectors is
orthonormal](hyp:he), and [all its vectors lie in the closure of the range of T](hyp:hsupport),
then [n is at most the supremum of the positive-operator traces of the rank cutoffs of
T](goal). -/
-- @node: natCast_le_iSup_rankCutoff_trace_of_orthonormal
lemma natCast_le_iSup_rankCutoff_trace_of_orthonormal {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Positive T)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e)
    (hsupport : ∀ j, e j ∈ (LinearMap.range T.toLinearMap).topologicalClosure) :
    (n : ℝ≥0∞) ≤ ⨆ m, positiveOperatorTrace (rankCutoffElement T m) := by
  apply le_of_tendsto (rankCutoff_orthonormal_traceSum_tendsto hT e he hsupport)
  apply Eventually.of_forall
  intro m
  have hsum : (∑ j : Fin n,
      ENNReal.ofReal (inner ℂ (rankCutoffElement T m (e j)) (e j)).re) ≤
      positiveOperatorTrace (rankCutoffElement T m) := by
    unfold positiveOperatorTrace
    exact le_iSup_of_le n (le_iSup_of_le e (le_iSup_of_le he le_rfl))
  exact hsum.trans (le_iSup (fun m ↦ positiveOperatorTrace (rankCutoffElement T m)) m)

/-- For any sequence of natural numbers with infinity allowed, [embedding its lower limit
into the nonnegative extended real numbers gives the same result as taking the lower
limit after embedding each term](goal). -/
-- @node: enat_toENNReal_liminf_sequence
lemma enat_toENNReal_liminf_sequence (v : ℕ → ℕ∞) :
    (liminf v atTop).toENNReal = liminf (fun i ↦ (v i).toENNReal) atTop := by
  exact ENat.toENNReal_mono.map_liminf_of_continuousAt v
    ENat.continuous_toENNReal.continuousAt

/-- Let w take extended natural-number values and let [q be a sequence of nonnegative
extended real-valued functions on the same space](hyp:q). If [q increases at each
point](hyp:hmono), [its pointwise supremum equals w](hyp:hsup), and [each q satisfies the
bound that its sum over any finite set of limits of a sequence is at most its lower limit
along that sequence](hyp:htrace), then [the same bound holds for w on any finite set of
limits of any sequence, with values viewed as extended real numbers](goal). -/
-- @node: finite_limit_sum_le_of_trace_approximants
lemma finite_limit_sum_le_of_trace_approximants {X : Type u} [TopologicalSpace X]
    (w : X → ℕ∞) (q : ℕ → X → ℝ≥0∞)
    (hmono : ∀ x, Monotone (fun m ↦ q m x))
    (hsup : ∀ x, (⨆ m, q m x) = (w x).toENNReal)
    (htrace : ∀ (z : ℕ → X) (F : Finset (sequenceLimits z)) (m : ℕ),
      (∑ t ∈ F, q m t.1) ≤ liminf (fun i ↦ q m (z i)) atTop)
    (z : ℕ → X) (F : Finset (sequenceLimits z)) :
    (∑ t ∈ F, (w t.1).toENNReal) ≤
      liminf (fun i ↦ (w (z i)).toENNReal) atTop := by
  have hconv (x : X) : Tendsto (fun m ↦ q m x) atTop (𝓝 (w x).toENNReal) := by
    rw [← hsup x]
    exact tendsto_atTop_iSup (hmono x)
  have hsum := tendsto_finsetSum F (fun t _ ↦ hconv t.1)
  apply le_of_tendsto hsum
  exact Eventually.of_forall fun m ↦ (htrace z F m).trans
    (liminf_le_liminf (Eventually.of_forall fun i ↦
      (le_iSup (fun n ↦ q n (z i)) m).trans_eq (hsup (z i))))

/-- Let w take extended natural-number values and let [q be a sequence of nonnegative
extended real-valued functions on the same space](hyp:q). If [q increases at each
point](hyp:hmono), [its pointwise supremum equals w](hyp:hsup), and [each q has its sum
over any finite set of limits of a sequence bounded by its lower limit along that
sequence](hyp:htrace), then [the sum of w over all limits of any sequence is at most
its lower limit along that sequence](goal). -/
-- @node: weightInequality_of_trace_approximants
lemma weightInequality_of_trace_approximants {X : Type u} [TopologicalSpace X]
    (w : X → ℕ∞) (q : ℕ → X → ℝ≥0∞)
    (hmono : ∀ x, Monotone (fun m ↦ q m x))
    (hsup : ∀ x, (⨆ m, q m x) = (w x).toENNReal)
    (htrace : ∀ (z : ℕ → X) (F : Finset (sequenceLimits z)) (m : ℕ),
      (∑ t ∈ F, q m t.1) ≤ liminf (fun i ↦ q m (z i)) atTop) :
    WeightInequality w := by
  intro z
  apply iSup_le
  intro F
  apply ENat.toENNReal_le.mp
  rw [enat_toENNReal_liminf_sequence]
  have hsum : (∑ t ∈ F, w t.1).toENNReal = ∑ t ∈ F, (w t.1).toENNReal :=
    map_sum ENat.toENNRealRingHom _ F
  rw [hsum]
  exact finite_limit_sum_le_of_trace_approximants w q hmono hsup htrace z F

/-- If [the Archbold–Somerset trace estimate holds](hyp:htrace) and [an algebra element
a is positive](hyp:ha), then [the sum of its representation traces over any finite set
of limits of a sequence in the spectrum is at most the lower limit of its representation
traces along that sequence](goal). -/
-- @node: finite_representationTrace_sum_le_liminf
lemma finite_representationTrace_sum_le_liminf
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1})
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a)
    (z : ℕ → Spectrum A) (F : Finset (sequenceLimits z)) :
    (∑ t ∈ F, representationTrace a t.1) ≤
      liminf (fun i ↦ representationTrace a (z i)) atTop := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨t, _⟩ := hF
    let e : ULift.{u + 1} ℕ ≃o ℕ :=
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    have hL : {s : Spectrum A | Tendsto (z ∘ e) atTop (𝓝 s)} =
        sequenceLimits z := by
      ext s
      change Tendsto (z ∘ e) atTop (𝓝 s) ↔ Tendsto z atTop (𝓝 s)
      rw [← tendsto_map'_iff, e.map_atTop]
    have h := htrace A inferInstance (ULift.{u + 1} ℕ) inferInstance
      ⟨fun i j ↦ ⟨e.symm (max (e i) (e j)), le_max_left _ _, le_max_right _ _⟩⟩
      inferInstance (z ∘ e) ⟨t.1, t.2.comp e.tendsto_atTop⟩ a ha
    rw [hL] at h
    have hlim : liminf (fun i ↦ representationTrace a ((z ∘ e) i)) atTop =
        liminf (fun i ↦ representationTrace a (z i)) atTop := by
      change liminf ((fun i ↦ representationTrace a (z i)) ∘ e) atTop = _
      rw [liminf_comp, e.map_atTop]
    rw [hlim] at h
    exact (le_iSup (fun G : Finset (sequenceLimits z) ↦
      ∑ s ∈ G, representationTrace a s.1) F).trans h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
    exact bot_le

/-- Given an algebra element a and a sequence of algebra elements b, suppose [every b
is positive](hyp:hb), [their representation traces increase at each spectrum
point](hyp:hmono), [their trace supremum at each point equals the closed-range dimension
of a there](hyp:hsup), and [the Archbold–Somerset trace estimate holds](hyp:htrace).
Then [the sum of these dimensions over all limits of any sequence in the spectrum is
at most their lower limit along that sequence](goal). -/
-- @node: elementWeight_inequality_of_trace_approximants
lemma elementWeight_inequality_of_trace_approximants
    {A : Type u} [NonUnitalCStarAlgebra A] (a : A) (b : ℕ → A)
    (hb : ∀ m, Positive (b m))
    (hmono : ∀ t : Spectrum A, Monotone (fun m ↦ representationTrace (b m) t))
    (hsup : ∀ t : Spectrum A,
      (⨆ m, representationTrace (b m) t) = (elementWeight a t).toENNReal)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    WeightInequality (elementWeight a) := by
  apply weightInequality_of_trace_approximants (elementWeight a)
    (fun m t ↦ representationTrace (b m) t) hmono hsup
  intro z F m
  exact finite_representationTrace_sum_le_liminf htrace (hb m) z F

/-- On a second-countable spectrum, given an element a and a sequence b, suppose [each
element of b is positive](hyp:hb), [their representation traces increase at every
point](hyp:hmono), [their pointwise trace supremum equals the closed-range dimension
function of a](hyp:hsup), and [the Archbold–Somerset trace estimate holds](hyp:htrace).
Then [the closed-range dimension function of a is a weight: it takes extended
natural-number values and its sum over all limits of any sequence is at most its lower
limit along that sequence](goal). -/
-- @node: elementWeight_isWeight_of_trace_approximants
lemma elementWeight_isWeight_of_trace_approximants
    {A : Type u} [NonUnitalCStarAlgebra A] [SecondCountableTopology (Spectrum A)]
    (a : A) (b : ℕ → A) (hb : ∀ m, Positive (b m))
    (hmono : ∀ t : Spectrum A, Monotone (fun m ↦ representationTrace (b m) t))
    (hsup : ∀ t : Spectrum A,
      (⨆ m, representationTrace (b m) t) = (elementWeight a t).toENNReal)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (elementWeight a) := by
  refine { domain := ?_, inequality :=
    elementWeight_inequality_of_trace_approximants a b hb hmono hsup htrace }
  intro t
  exact ⟨elementWeight a t, rfl⟩

/-- On a second-countable spectrum, if [the supremum of the representation traces of
the rank cutoffs of a equals its closed-range dimension at every point](hyp:hsup) and
[the Archbold–Somerset trace estimate holds](hyp:htrace), then [the closed-range dimension
function of a is a weight: it takes extended natural-number values and its sum over
all limits of any sequence is at most its lower limit along that sequence](goal). -/
-- @node: elementWeight_isWeight_of_rankCutoff_sup
lemma elementWeight_isWeight_of_rankCutoff_sup
    {A : Type u} [NonUnitalCStarAlgebra A] [SecondCountableTopology (Spectrum A)]
    (a : A)
    (hsup : ∀ t : Spectrum A,
      (⨆ m, representationTrace (rankCutoffElement a m) t) = (elementWeight a t).toENNReal)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (elementWeight a) := by
  exact elementWeight_isWeight_of_trace_approximants a (rankCutoffElement a)
    (rankCutoffElement_positive a) (representationTrace_rankCutoffElement_monotone a) hsup htrace

end Papers.LiminaryCharacterization20261113
