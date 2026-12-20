module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy
open scoped Pointwise

/-- The second additive class of a Banach range is characterized by containment
of the ambient closure of the image of its closed unit ball in the range. -/
-- @node: lem:lim-lem-ball
lemma lim_lem_ball {N H : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [ContinuousSMul ℝ H] (R : N →L[ℝ] H) :
    IsSigma H 2 (range R) ↔ closure (R '' Metric.closedBall 0 1) ⊆ range R := by
  constructor
  · intro hSigma
    obtain ⟨F, hF, hRange⟩ := isSigma_two_iff_exists_closed.mp hSigma
    have hCover : ⋃ j, R ⁻¹' F j = univ := by
      rw [← preimage_iUnion, ← hRange]
      exact preimage_range R
    obtain ⟨j, a, ha⟩ := nonempty_interior_of_iUnion_of_closed
      (fun j ↦ (hF j).preimage R.continuous) hCover
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
    let s : ℝ := r / 2
    have hs : 0 < s := by dsimp [s]; positivity
    have hs_lt : s < r := by dsimp [s]; linarith
    let g : H → H := fun z ↦ R a + s • z
    have hPreimage : R '' Metric.closedBall 0 1 ⊆ g ⁻¹' F j := by
      rintro _ ⟨x, hx, rfl⟩
      have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      have hClose : a + s • x ∈ Metric.closedBall a s := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.le]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hxnorm hs.le
      have hFmem : a + s • x ∈ R ⁻¹' F j :=
        interior_subset (hBall (Metric.closedBall_subset_ball hs_lt hClose))
      change R (a + s • x) ∈ F j at hFmem
      simpa only [mem_preimage, g, map_add, map_smul] using hFmem
    have hClosure : closure (R '' Metric.closedBall 0 1) ⊆ g ⁻¹' F j :=
      closure_minimal hPreimage ((hF j).preimage (continuous_const.add
        (continuous_id.const_smul s)))
    intro y hy
    have hyF : g y ∈ F j := hClosure hy
    have hyRange : g y ∈ range R := by
      rw [hRange]
      exact mem_iUnion.mpr ⟨j, hyF⟩
    obtain ⟨b, hb⟩ := hyRange
    refine ⟨s⁻¹ • (b - a), ?_⟩
    rw [map_smul, map_sub, hb]
    change s⁻¹ • (R a + s • y - R a) = y
    rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
  · intro hClosure
    let C := closure (R '' Metric.closedBall 0 1)
    let D (m : ℕ) := ((m : ℝ) + 1) • C
    refine isSigma_two_iff_exists_closed.mpr ⟨D, ?_, ?_⟩
    · intro m
      exact (Homeomorph.smulOfNeZero ((m : ℝ) + 1) (by positivity)).isClosedMap C isClosed_closure
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
        let r : ℝ := (m : ℝ) + 1
        have hr : 0 < r := by dsimp [r]; positivity
        have hxnorm : ‖x‖ ≤ r := by dsimp [r]; linarith
        refine mem_iUnion.mpr ⟨m, mem_smul_set.mpr ?_⟩
        refine ⟨R (r⁻¹ • x), subset_closure ⟨r⁻¹ • x, ?_, rfl⟩, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          simpa only [inv_mul_cancel₀ hr.ne'] using
            mul_le_mul_of_nonneg_left hxnorm (inv_nonneg.mpr hr.le)
        · change r • R (r⁻¹ • x) = R x
          rw [map_smul, smul_inv_smul₀ hr.ne']
      · intro hy
        obtain ⟨m, hm⟩ := mem_iUnion.mp hy
        obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp (show y ∈ ((m : ℝ) + 1) • C from hm)
        obtain ⟨x, rfl⟩ := hClosure hz
        exact ⟨((m : ℝ) + 1) • x, map_smul _ _ _⟩

end Papers.ComplexityPolishSubgroups20261115
