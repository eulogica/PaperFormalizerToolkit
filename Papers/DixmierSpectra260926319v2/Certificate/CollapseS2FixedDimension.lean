module
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
PF-037: the fixed-dimension reduction at the start of the proof of Theorem 4.1 in
arXiv:2609.26319v2. For an ergodic probability-preserving group action, a measurable,
pointwise invariant map into a countable discrete space is almost everywhere constant.

This is a paper-owned inference from ergodicity, proved here. It does not construct the dimension
map on the paper's representation-code space; that representation-space bridge remains open.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimension

open Filter MeasureTheory Set

variable {G X D : Type*}
variable [Group G] [MulAction G X] [MeasurableSpace X]
variable [MeasurableSpace D] [MeasurableSingletonClass D] [Encodable D] [Nonempty D]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]

/-- The fiber of a measurable countably-valued invariant. -/
def dimensionFiber (d : D) (dimension : X → D) : Set X :=
  {x | dimension x = d}

/-- Under an ergodic group action, any measurable pointwise invariant with countable discrete
range is almost everywhere constant. The proof applies ergodicity to each fiber and uses the
countable fiber cover of the probability space to find a conull fiber. -/
theorem exists_ae_constant_of_invariant_countable_map
    (dimension : X → D) (hMeasurable : Measurable dimension)
    (hInvariant : ∀ (g : G) (x : X), dimension (g • x) = dimension x) :
    ∃ d, ∀ᵐ x ∂μ, dimension x = d := by
  classical
  by_contra h
  push Not at h
  have hFiberZero : ∀ d, μ (dimensionFiber d dimension) = 0 := by
    intro d
    have hFiberMeasurable : MeasurableSet (dimensionFiber d dimension) := by
      exact hMeasurable (measurableSet_singleton d)
    have hFiberInvariant :
        ∀ g : G, (fun x : X => g • x) ⁻¹' dimensionFiber d dimension =
          dimensionFiber d dimension := by
      intro g
      ext x
      simp only [mem_preimage, dimensionFiber, mem_ofPred_eq]
      rw [hInvariant]
    have hEventuallyConst : EventuallyConst (dimensionFiber d dimension) (ae μ) := by
      apply MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq G
        hFiberMeasurable.nullMeasurableSet
      intro g
      exact Filter.EventuallyEq.of_eq (hFiberInvariant g)
    rw [eventuallyConst_set] at hEventuallyConst
    rcases hEventuallyConst with hEventuallyMem | hEventuallyNotMem
    · have hNotMeasurable : ¬ (∃ᵐ x ∂μ, dimension x ≠ d) := by
        apply Filter.not_frequently.mpr
        filter_upwards [hEventuallyMem] with x hx
        exact fun hneq => hneq hx
      exact False.elim (hNotMeasurable (h d))
    · exact (measure_eq_zero_iff_ae_notMem).2 hEventuallyNotMem
  let d₀ : D := Classical.choice ‹Nonempty D›
  have hCover : (Set.univ : Set X) =
      ⋃ n : ℕ, dimensionFiber ((Encodable.decode n).getD d₀) dimension := by
    ext x
    constructor
    · intro _
      refine mem_iUnion.2 ⟨Encodable.encode (dimension x), ?_⟩
      simp [dimensionFiber]
    · intro _
      exact mem_univ x
  have hUnivZero : μ (Set.univ : Set X) = 0 := by
    rw [hCover]
    apply le_antisymm
    · calc
        μ (⋃ n : ℕ, dimensionFiber ((Encodable.decode n).getD d₀) dimension) ≤
            ∑' n : ℕ, μ (dimensionFiber ((Encodable.decode n).getD d₀) dimension) :=
          measure_iUnion_le _
        _ = 0 := by simp [hFiberZero]
    · exact zero_le
  have hprob : μ (Set.univ : Set X) = 1 := by simp
  rw [hUnivZero] at hprob
  norm_num at hprob

/-- The fixed-dimension fiber can be chosen as a measurable, exactly invariant conull carrier,
matching the restriction used in the proof of Theorem 4.1. -/
theorem exists_invariant_conull_dimension_fiber
    (dimension : X → D) (hMeasurable : Measurable dimension)
    (hInvariant : ∀ (g : G) (x : X), dimension (g • x) = dimension x) :
    ∃ d, MeasurableSet (dimensionFiber d dimension) ∧
      (∀ g : G, (fun x : X => g • x) ⁻¹' dimensionFiber d dimension =
        dimensionFiber d dimension) ∧
      ∀ᵐ x ∂μ, x ∈ dimensionFiber d dimension := by
  obtain ⟨d, hd⟩ := exists_ae_constant_of_invariant_countable_map
    (μ := μ) dimension hMeasurable hInvariant
  refine ⟨d, hMeasurable (measurableSet_singleton d), ?_, ?_⟩
  · intro g
    ext x
    simp only [mem_preimage, dimensionFiber, mem_ofPred_eq]
    rw [hInvariant]
  · simpa [dimensionFiber] using hd

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimension

end
