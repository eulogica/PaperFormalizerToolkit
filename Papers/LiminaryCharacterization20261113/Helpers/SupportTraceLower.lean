module

public import Papers.LiminaryCharacterization20261113.Helpers.TraceWeights
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Lower bounds for support cutoff traces -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Helpers InnerProductSpace
open scoped Topology ENNReal

/-- If [a natural number is at most the Hilbert dimension of a complex inner product
space](hyp:hn), then [that space contains an orthonormal family of that size](goal). -/
-- @node: exists_orthonormal_fin_of_le_hilbertDimension
lemma exists_orthonormal_fin_of_le_hilbertDimension {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : (n : ℕ∞) ≤ hilbertDimension H) :
    ∃ e : Fin n → H, Orthonormal ℂ e := by
  classical
  have hrank : (n : Cardinal) ≤ Module.rank ℂ H := by
    by_cases hfd : FiniteDimensional ℂ H
    · have hn' : n ≤ Module.finrank ℂ H := by
        simpa [hilbertDimension, hfd] using hn
      exact (Nat.cast_le.mpr hn').trans_eq (Module.finrank_eq_rank ℂ H)
    · have hinf : Cardinal.aleph0 ≤ Module.rank ℂ H := by
        exact not_lt.mp (fun h ↦ hfd ((Module.rank_lt_aleph0_iff).mp h))
      exact (Cardinal.natCast_lt_aleph0 (n := n)).le.trans hinf
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  exact ⟨gramSchmidtNormed ℂ f, gramSchmidtNormed_orthonormal hf⟩

/-- If [a bounded operator on a complex Hilbert space is positive](hyp:hT) and [a natural
number is at most the dimension of the closure of its range](hyp:hn), then [that number is
at most the supremum of the traces of the operator's rank cutoffs](goal). -/
-- @node: natCast_le_iSup_rankCutoff_trace_of_le_supportDimension
lemma natCast_le_iSup_rankCutoff_trace_of_le_supportDimension {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : Positive T) {n : ℕ}
    (hn : (n : ℕ∞) ≤ hilbertDimension
      ((LinearMap.range T.toLinearMap).topologicalClosure)) :
    (n : ℝ≥0∞) ≤ ⨆ m, positiveOperatorTrace (rankCutoffElement T m) := by
  obtain ⟨e, he⟩ := exists_orthonormal_fin_of_le_hilbertDimension hn
  exact natCast_le_iSup_rankCutoff_trace_of_orthonormal hT
    (fun j ↦ (e j : H))
    (he.comp_linearIsometry (LinearMap.range T.toLinearMap).topologicalClosure.subtypeₗᵢ)
    (fun j ↦ (e j).property)

/-- If [a bounded operator on a complex Hilbert space is positive](hyp:hT), then [the
dimension of the closure of its range, viewed as an extended nonnegative real number, is
at most the supremum of the traces of its rank cutoffs](goal). -/
-- @node: supportDimension_le_iSup_rankCutoff_trace
lemma supportDimension_le_iSup_rankCutoff_trace {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Positive T) :
    (hilbertDimension ((LinearMap.range T.toLinearMap).topologicalClosure)).toENNReal ≤
      ⨆ m, positiveOperatorTrace (rankCutoffElement T m) := by
  classical
  let V := (LinearMap.range T.toLinearMap).topologicalClosure
  by_cases hfd : FiniteDimensional ℂ V
  · have h := natCast_le_iSup_rankCutoff_trace_of_le_supportDimension hT
      (n := Module.finrank ℂ V) (by change _ ≤ hilbertDimension V; simp [hilbertDimension, hfd])
    change (hilbertDimension V).toENNReal ≤ _
    simpa [hilbertDimension, hfd] using h
  · have htop : (⨆ n : ℕ, (n : ℝ≥0∞)) ≤
        ⨆ m, positiveOperatorTrace (rankCutoffElement T m) := by
      apply iSup_le
      intro n
      apply natCast_le_iSup_rankCutoff_trace_of_le_supportDimension hT
      change _ ≤ hilbertDimension V
      simp [hilbertDimension, hfd]
    change (hilbertDimension V).toENNReal ≤ _
    simpa [ENNReal.iSup_natCast, hilbertDimension, hfd] using htop

/-- If [a bounded operator on a complex Hilbert space is positive](hyp:hT) and [the closure
of its range is infinite dimensional](hyp:hinf), then [the supremum of the traces of its
rank cutoffs is infinite](goal). -/
-- @node: iSup_rankCutoff_trace_eq_top_of_supportDimension_eq_top
lemma iSup_rankCutoff_trace_eq_top_of_supportDimension_eq_top {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : Positive T)
    (hinf : hilbertDimension ((LinearMap.range T.toLinearMap).topologicalClosure) = ⊤) :
    (⨆ m, positiveOperatorTrace (rankCutoffElement T m)) = ∞ := by
  have h := supportDimension_le_iSup_rankCutoff_trace hT
  rw [hinf] at h
  exact top_le_iff.mp h

/-- If [an algebra element is positive](hyp:ha), then [at every spectrum point its element
weight, viewed as an extended nonnegative real number, is at most the supremum of the
traces of its rank cutoffs in that representation](goal). -/
-- @node: elementWeight_le_iSup_representationTrace_rankCutoffElement
lemma elementWeight_le_iSup_representationTrace_rankCutoffElement
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a) (t : Spectrum A) :
    (elementWeight a t).toENNReal ≤
      ⨆ m, representationTrace (rankCutoffElement a m) t := by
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
  have h := supportDimension_le_iSup_rankCutoff_trace hpos
  change _ ≤ ⨆ m, positiveOperatorTrace (π.ρ (rankCutoffElement a m))
  simpa only [representation_map_rankCutoffElement π ha] using h

/-- If [an algebra element is positive](hyp:ha) and [its element weight at a spectrum point
is infinite](hyp:hinf), then [the supremum of the traces of its rank cutoffs in that
representation is infinite](goal). -/
-- @node: iSup_representationTrace_rankCutoffElement_eq_top_of_elementWeight_eq_top
lemma iSup_representationTrace_rankCutoffElement_eq_top_of_elementWeight_eq_top
    {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : Positive a) {t : Spectrum A}
    (hinf : elementWeight a t = ⊤) :
    (⨆ m, representationTrace (rankCutoffElement a m) t) = ∞ := by
  have h := elementWeight_le_iSup_representationTrace_rankCutoffElement ha t
  rw [hinf] at h
  exact top_le_iff.mp h

/-- For an algebra whose spectrum has a countable base, suppose [an element is positive](hyp:ha),
[at every spectrum point each rank cutoff has trace at most the element weight there](hyp:hupper),
and [the Archbold–Somerset estimate bounds finite sums of traces at limits of a convergent
net by the lower limit of traces along that net](hyp:htrace). Then [the element weight is
a weight on the spectrum: for every sequence, each finite sum of weights at distinct limits
of the whole sequence is bounded by the lower limit of weights along the sequence](goal). -/
-- @node: elementWeight_isWeight_of_rankCutoff_trace_le
lemma elementWeight_isWeight_of_rankCutoff_trace_le
    {A : Type u} [NonUnitalCStarAlgebra A] [SecondCountableTopology (Spectrum A)]
    {a : A} (ha : Positive a)
    (hupper : ∀ m (t : Spectrum A), representationTrace (rankCutoffElement a m) t ≤
      (elementWeight a t).toENNReal)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    IsWeight (elementWeight a) := by
  apply elementWeight_isWeight_of_rankCutoff_sup a _ htrace
  intro t
  exact le_antisymm (iSup_le fun m ↦ hupper m t)
    (elementWeight_le_iSup_representationTrace_rankCutoffElement ha t)

end Papers.LiminaryCharacterization20261113
