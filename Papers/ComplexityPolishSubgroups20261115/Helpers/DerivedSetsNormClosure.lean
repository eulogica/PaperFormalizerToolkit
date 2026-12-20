module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

@[expose] public section

namespace WeakStarDerivative

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Approximation in the strong dual can enlarge the norm bound by one.
The image of that bounded set is weak-star dense at the given point. -/
private theorem mem_weakClosure_of_normClosure_and_bounded
    (L : Set (StrongDual ℝ E)) (R : ℝ) (φ : WeakDual ℝ E)
    (hL : WeakDual.toStrongDual φ ∈ closure L) (hR : φ ∈ bounded R) :
    φ ∈ closure ((WeakDual.toStrongDual ⁻¹' L) ∩ bounded (R + 1)) := by
  let p := WeakDual.toStrongDual φ
  have hNorm : ‖p‖ ≤ R := hR
  have hc : p ∈ closure (L ∩ Metric.closedBall (0 : StrongDual ℝ E) (R + 1)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp hL (min ε 1) (lt_min hε zero_lt_one)
    refine ⟨q, ⟨hq, ?_⟩, hd.trans_le (min_le_left _ _)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := dist_triangle q p 0
    rw [dist_zero_right, dist_zero_right, dist_comm q p] at ht
    have hp : dist p q < 1 := hd.trans_le (min_le_right _ _)
    linarith
  have hw := mem_closure_image
    (NormedSpace.Dual.toWeakDual_continuous (𝕜 := ℝ) (E := E)).continuousAt hc
  have hsub : StrongDual.toWeakDual '' (L ∩ Metric.closedBall (0 : StrongDual ℝ E) (R + 1)) ⊆
      (WeakDual.toStrongDual ⁻¹' L) ∩ bounded (R + 1) := by
    rintro _ ⟨q, ⟨hq, hqball⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual] using hq
    · simpa only [bounded, mem_setOf_eq, StrongDual.toStrongDual_toWeakDual,
        Metric.mem_closedBall, dist_zero_right] using hqball
  simpa only [p, WeakDual.toWeakDual_toStrongDual] using closure_mono hsub hw

/-- The first derived set is invariant under norm closure. This is an equality
of the full first stages, with the norm cutoff allowed to increase. -/
theorem first_weakification_normClosure (L : Set (StrongDual ℝ E)) :
    first (WeakDual.toStrongDual ⁻¹' closure L) = first (WeakDual.toStrongDual ⁻¹' L) := by
  ext φ
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    have hsub : (WeakDual.toStrongDual ⁻¹' closure L) ∩ bounded ((n + 1 : ℕ) : ℝ) ⊆
        closure ((WeakDual.toStrongDual ⁻¹' L) ∩ bounded (((n + 1) + 1 : ℕ) : ℝ)) := by
      rintro ψ ⟨hL, hR⟩
      simpa only [Nat.cast_add, Nat.cast_one] using
        mem_weakClosure_of_normClosure_and_bounded L ((n + 1 : ℕ) : ℝ) ψ hL hR
    exact mem_iUnion.mpr ⟨n + 1, closure_minimal hsub isClosed_closure hn⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n, closure_mono
      (inter_subset_inter_left _ (preimage_mono subset_closure)) hn⟩

/-- Equality of first derived sets gives equality at every positive stage of
the cumulative recursion, including countable limits. -/
theorem transfinite_eq_of_first_eq {L K : Set (WeakDual ℝ E)} (hFirst : first L = first K)
    (a : CountableOrdinal) (ha : a.val ≠ 0) : transfinite L a = transfinite K a := by
  revert ha
  refine WellFoundedLT.induction (motive := fun b ↦ b.val ≠ 0 → transfinite L b = transfinite K b)
    a ?_
  intro b ih hb
  rw [transfinite_eq L b, transfinite_eq K b, if_neg hb, if_neg hb]
  congr 1
  funext c
  by_cases hc : c.val.val = 0
  · rw [transfinite_eq L c.val, transfinite_eq K c.val, if_pos hc, if_pos hc]
    exact hFirst
  · rw [ih c.val c.property hc]

/-- Strong sets with the same norm closure have the same positive weak-star
derived sets. -/
theorem transfinite_weakification_eq_of_normClosure_eq
    {L K : Set (StrongDual ℝ E)} (hClosure : closure L = closure K)
    (a : CountableOrdinal) (ha : a.val ≠ 0) :
    transfinite (WeakDual.toStrongDual ⁻¹' L) a =
      transfinite (WeakDual.toStrongDual ⁻¹' K) a := by
  apply transfinite_eq_of_first_eq _ a ha
  rw [← first_weakification_normClosure L, hClosure, first_weakification_normClosure]

end WeakStarDerivative
