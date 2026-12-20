module
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.SpecificLimits.Normed
/-! # Positive C0 functions with prescribed open positivity locus -/
public section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Papers.LiminaryCharacterization20261113

-- @node: exists_nonnegative_c0_pos_iff_mem_open
/-- In a locally compact second-countable Hausdorff space, if [a subset is open](hyp:hU)
and [a real bound is positive](hyp:hε), then [there is a nonnegative continuous real
function vanishing at infinity that is positive exactly on that subset and whose
supremum norm is at most the bound](goal). -/
lemma exists_nonnegative_c0_pos_iff_mem_open
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C₀(X, ℝ), (∀ x, 0 ≤ f x ∧ (0 < f x ↔ x ∈ U)) ∧ ‖f‖ ≤ ε := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set X := Subtype.val '' compactCovering U n
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  choose g hg1 hg0 hgc hgr using fun n ↦
    exists_continuous_one_zero_of_isCompact (hK n) hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hKU n))
  let b (n : ℕ) : C₀(X, ℝ) := ⟨g n, (hgc n).is_zero_at_infty⟩
  let c (n : ℕ) : ℝ := ε / 2 / 2 ^ n
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hcs : Summable c := summable_geometric_two' ε
  have hct : ∑' n, c n = ε := tsum_geometric_two' ε
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := by
    change ‖(b n).toBCF‖ ≤ 1
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro x
    exact (Real.norm_of_nonneg (hgr n x).1).trans_le (hgr n x).2
  have hnorm (n : ℕ) : ‖c n • b n‖ ≤ c n := by
    rw [norm_smul, Real.norm_of_nonneg (hc n).le]
    exact mul_le_of_le_one_right (hc n).le (hb n)
  have hns : Summable (fun n ↦ ‖c n • b n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hnorm hcs
  have hs : Summable (fun n ↦ c n • b n) := hns.of_norm
  let f : C₀(X, ℝ) := ∑' n, c n • b n
  have hfx (x : X) : f x = ∑' n, c n * g n x := by
    let ev : C₀(X, ℝ) →+ ℝ :=
      { toFun := fun f ↦ f x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hev : Continuous ev := by
      first
      | fun_prop
      | exact (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
          ZeroAtInftyContinuousMap.isometry_toBCF.continuous
    exact (hs.hasSum.map ev hev).tsum_eq.symm
  have hpoint (x : X) : Summable (fun n ↦ c n * g n x) :=
    hcs.of_norm_bounded fun n ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hc n).le,
        Real.norm_of_nonneg (hgr n x).1]
      exact mul_le_of_le_one_right (hc n).le (hgr n x).2
  refine ⟨f, ?_, ?_⟩
  · intro x
    rw [hfx]
    refine ⟨tsum_nonneg (fun n ↦ mul_nonneg (hc n).le (hgr n x).1), ?_⟩
    constructor
    · intro hx
      by_contra hxU
      have hz : ∀ n, g n x = 0 := fun n ↦ hg0 n hxU
      simp only [hz, mul_zero, tsum_zero, lt_self_iff_false] at hx
    · intro hxU
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hxU⟩ : U)
      have hg : g n x = 1 := hg1 n ⟨⟨x, hxU⟩, hn, rfl⟩
      calc
        0 < c n * g n x := by rw [hg, mul_one]; exact hc n
        _ ≤ ∑' j, c j * g j x :=
          (hpoint x).le_tsum n (fun j _ ↦ mul_nonneg (hc j).le (hgr j x).1)
  · calc
      ‖f‖ ≤ ∑' n, ‖c n • b n‖ := norm_tsum_le_tsum_norm hns
      _ ≤ ∑' n, c n := hns.tsum_le_tsum hnorm hcs
      _ = ε := hct

end Papers.LiminaryCharacterization20261113
