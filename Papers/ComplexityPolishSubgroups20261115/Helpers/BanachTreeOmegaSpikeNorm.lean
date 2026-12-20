module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeMembership
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeApproximation

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Filter Set Topology TopologicalSpace
open scoped Ordinal

noncomputable section

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank
local notation "Node" => SequenceGroups.CofinalSystem.Node spikeCofinalSystem spikeOmegaRank

theorem omegaSpikeValue_sub (a b : ℕ → ℝ) (u : Node) :
    omegaSpikeValue (a - b) u = omegaSpikeValue a u - omegaSpikeValue b u := by
  by_cases h : ∃ k, OmegaSpikeBelow u k
  · obtain ⟨k, hk⟩ := h
    rw [omegaSpikeValue_of_hasBelow _ hk, omegaSpikeValue_of_hasBelow _ hk,
      omegaSpikeValue_of_hasBelow _ hk]
    exact mul_sub _ _ _
  · rw [omegaSpikeValue_of_noBelow _ h, omegaSpikeValue_of_noBelow _ h,
      omegaSpikeValue_of_noBelow _ h, sub_zero]

theorem omegaSpikeValue_abs_le (a : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hTail : ∀ k, |a k| / (2 : ℝ) ^ (k + 1) ≤ R) (u : Node) :
    |omegaSpikeValue a u| ≤ R := by
  by_cases h : ∃ k, OmegaSpikeBelow u k
  · obtain ⟨k, hk⟩ := h
    exact (omegaSpikeValue_bound a hk).trans (hTail k)
  · rw [omegaSpikeValue_of_noBelow a h, abs_zero]
    exact hR

/-- Earlier norms see each active branch's full pulse and every deeper part
with its dyadic factor. -/
theorem omegaSpike_prescribedNorm_le (a : ℕ → ℝ) {δ : Ordinal}
    (x : treeSpace sω (Z := ℝ) (α := ωc) δ) (hx : x.val = omegaSpikeLeaves a)
    {R : ℝ} (hR : 0 ≤ R)
    (hActive : ∀ k, ((sω).level (omegaBranchRoot k)).val ≤ δ → |a k| ≤ R)
    (hTail : ∀ k, |a k| / (2 : ℝ) ^ (k + 1) ≤ R) :
    prescribedNorm sω x ≤ R := by
  by_cases hZero : δ = 0
  · rw [prescribedNorm, dif_pos hZero]
    apply (norm_discreteC0_le_iff _ hR).mpr
    intro u
    rw [leafRepresentative_eval, hx, Real.norm_eq_abs]
    exact omegaSpikeValue_abs_le a hR hTail u.val
  · rw [prescribedNorm, dif_neg hZero]
    apply max_le_iff.mpr
    constructor
    · apply (norm_discreteC0_le_iff _ hR).mpr
      intro u
      apply (convergentRow_norm_le_iff _ _).mpr
      intro j
      rw [rowRepresentative_apply, rowFunction_nat, hx, Real.norm_eq_abs]
      rcases omegaNode_eq_root_or_branch_or_deep u.val with he | ⟨k, he⟩ | hDeep
      · rw [he, row_omegaSpike_root, abs_zero]
        exact hR
      · rw [he, row_omegaSpike_branch]
        split_ifs
        · exact hActive k (he ▸ u.property)
        · simpa only [abs_zero] using hR
      · rw [row_omegaSpike_deep a _ hDeep]
        exact omegaSpikeValue_abs_le a hR hTail u.val
    · apply (norm_discreteC0_le_iff _ hR).mpr
      intro p
      rw [crossingRepresentative_eval, hx, crossingValue_omegaSpike, norm_zero]
      exact hR

theorem omegaSpike_prescribedNorm_ge_branch (a : ℕ → ℝ) {δ : Ordinal}
    (x : treeSpace sω (Z := ℝ) (α := ωc) δ) (hx : x.val = omegaSpikeLeaves a)
    (k : ℕ) (hk : ((sω).level (omegaBranchRoot k)).val ≤ δ) :
    |a k| ≤ prescribedNorm sω x := by
  have hkPos := lt_of_le_of_ne zero_le (omegaBranchRoot_pos k).symm
  have h0 : δ ≠ 0 := (hkPos.trans_le hk).ne'
  rw [prescribedNorm, dif_neg h0]
  let u : LevelNode sω (α := ωc) δ := ⟨omegaBranchRoot k, hk⟩
  have hU := (norm_discreteC0_le_iff (rowRepresentative sω h0 x) (norm_nonneg _)).mp le_rfl u
  refine (le_trans ?_ hU).trans (le_max_left _ _)
  have hRow := (convergentRow_norm_le_iff (rowRepresentative sω h0 x u) _).mp le_rfl
    (omegaSpikeIndex k)
  simpa only [rowRepresentative_apply, rowFunction_nat, hx, u, row_omegaSpike_branch,
    if_true, Real.norm_eq_abs] using hRow

/-- The literal real cube with its product topology. -/
abbrev OmegaSpikeCube := ℕ → Set.Icc (-1 : ℝ) 1

def omegaSpikeCoefficients (a : OmegaSpikeCube) : ℕ → ℝ := fun k ↦ (a k).val

theorem omegaSpikeCoefficients_bound (a : OmegaSpikeCube) (k : ℕ) :
    |omegaSpikeCoefficients a k| ≤ 1 :=
  abs_le.mpr (a k).property

/-- The spike assignment lies in the actual projective strict-before space. -/
def omegaSpikeMap (a : OmegaSpikeCube) : beforeSpace sω (Z := ℝ) (α := ωc) (ωc).val :=
  ⟨omegaSpikeLeaves (omegaSpikeCoefficients a),
    omegaSpike_mem_before (omegaSpikeCoefficients a) zero_le_one (omegaSpikeCoefficients_bound a)⟩

theorem omegaSpike_predecessorNorm_iSup (a : OmegaSpikeCube) :
    (⨆ j : {δ : Ordinal.{0} // δ < (ωc).val},
      prescribedNorm sω (beforeInclusion sω j (omegaSpikeMap a))) =
      ⨆ k, |omegaSpikeCoefficients a k| := by
  let n (j : {δ : Ordinal.{0} // δ < (ωc).val}) :=
    prescribedNorm sω (beforeInclusion sω j (omegaSpikeMap a))
  let g (k : ℕ) := |omegaSpikeCoefficients a k|
  change (⨆ j, n j) = ⨆ k, g k
  have hBg : BddAbove (range g) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact omegaSpikeCoefficients_bound a k
  have hN (j : {δ : Ordinal.{0} // δ < (ωc).val}) : n j ≤ ⨆ k, g k := by
    apply omegaSpike_prescribedNorm_le (omegaSpikeCoefficients a) _ rfl
    · exact (abs_nonneg (omegaSpikeCoefficients a 0)).trans (le_ciSup hBg 0)
    · exact fun k _ ↦ le_ciSup hBg k
    · intro k
      refine (div_le_self (abs_nonneg _) ?_).trans (le_ciSup hBg k)
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hBn : BddAbove (range n) := by
    refine ⟨⨆ k, g k, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hN j
  let : Nonempty {δ : Ordinal.{0} // δ < (ωc).val} := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  refine le_antisymm (ciSup_le hN) (ciSup_le ?_)
  intro k
  let j : {δ : Ordinal.{0} // δ < (ωc).val} :=
    ⟨(spikeFiniteRank (k + 1)).val, Ordinal.natCast_lt_omega0 _⟩
  refine (le_trans ?_ (le_ciSup hBn j))
  apply omegaSpike_prescribedNorm_ge_branch (omegaSpikeCoefficients a) _ rfl k
  rw [rank_omegaBranchRoot]

theorem omegaSpike_sub_bound (a b : OmegaSpikeCube) (k : ℕ) :
    |(omegaSpikeCoefficients a - omegaSpikeCoefficients b) k| ≤ 2 := by
  simpa using (abs_sub _ _).trans
    ((add_le_add (omegaSpikeCoefficients_bound a k) (omegaSpikeCoefficients_bound b k)).trans
      (show (1 : ℝ) + 1 ≤ 2 by norm_num))

theorem continuous_omegaSpikeBeforeInclusion (δ : {δ : Ordinal.{0} // δ < (ωc).val}) :
    @Continuous OmegaSpikeCube (treeSpace sω (Z := ℝ) (α := ωc) δ.val) inferInstance
      (treeTopology sω δ.val) (fun a ↦ beforeInclusion sω δ (omegaSpikeMap a)) := by
  let m := allStageNormedAddCommGroup sω (Z := ℝ) (α := ωc) δ.val
  let : NormedAddCommGroup (treeSpace sω (Z := ℝ) (α := ωc) δ.val) := m
  let : TopologicalSpace (treeSpace sω (Z := ℝ) (α := ωc) δ.val) :=
    m.toMetricSpace.toUniformSpace.toTopologicalSpace
  rw [← allStage_topology sω (Z := ℝ) (α := ωc) δ.val]
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp δ.property
  obtain ⟨M, hM⟩ := exists_nat_ge (4 / ε)
  let K := max M j
  let S : ℕ → Set OmegaSpikeCube := fun k ↦
    {b | |(omegaSpikeCoefficients b - omegaSpikeCoefficients a) k| < ε / 2}
  have hS (k : ℕ) : S k ∈ 𝓝 a := by
    have hc : Continuous (fun b : OmegaSpikeCube ↦
        |(omegaSpikeCoefficients b - omegaSpikeCoefficients a) k|) :=
      ((continuous_subtype_val.comp (continuous_apply k)).sub continuous_const).abs
    exact (isOpen_lt hc continuous_const).mem_nhds (by
      change |omegaSpikeCoefficients a k - omegaSpikeCoefficients a k| < ε / 2
      simpa only [sub_self, abs_zero] using half_pos hε)
  have hEv : (⋂ k ∈ {k : ℕ | k < K}, S k) ∈ 𝓝 a :=
    (Filter.biInter_mem (Set.finite_lt_nat K)).mpr fun k _ ↦ hS k
  filter_upwards [hEv] with b hb
  let x := beforeInclusion sω δ (omegaSpikeMap b)
  let y := beforeInclusion sω δ (omegaSpikeMap a)
  let d := omegaSpikeCoefficients b - omegaSpikeCoefficients a
  have hPeak (k : ℕ) (hk : k < K) : |d k| ≤ ε / 2 :=
    (Set.mem_iInter.mp (Set.mem_iInter.mp hb k) hk).le
  have hDiff : (differenceTree sω x y).val = omegaSpikeLeaves d :=
    funext fun u ↦ (omegaSpikeValue_sub (omegaSpikeCoefficients b) (omegaSpikeCoefficients a) u.val).symm
  have hNorm : prescribedNorm sω (differenceTree sω x y) ≤ ε / 2 := by
    apply omegaSpike_prescribedNorm_le d _ hDiff (half_pos hε).le
    · intro k hk
      rw [rank_omegaBranchRoot, hj] at hk
      have hk' : k + 1 ≤ j := Nat.cast_le.mp hk
      exact hPeak k ((Nat.lt_of_succ_le hk').trans_le (le_max_right _ _))
    · intro k
      by_cases hk : k < K
      · exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
          (hPeak k hk)
      · have hkM : M ≤ k := (le_max_left _ _).trans (not_lt.mp hk)
        have hPow : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.le_succ k).trans ((k + 1).lt_two_pow_self).le
        have hR : (4 : ℝ) / ε ≤ (2 : ℝ) ^ (k + 1) := hM.trans
          ((show (M : ℝ) ≤ k by exact_mod_cast hkM).trans hPow)
        have hMul := (div_le_iff₀ hε).mp hR
        apply (div_le_iff₀ (by positivity)).mpr
        exact (omegaSpike_sub_bound b a k).trans (by linarith)
  change dist x y < ε
  rw [allStage_dist_eq_difference]
  exact hNorm.trans_lt (half_lt_self hε)

theorem continuous_omegaSpikeMap :
    @Continuous OmegaSpikeCube (beforeSpace sω (Z := ℝ) (α := ωc) (ωc).val) inferInstance
      (beforeTopology sω (ωc).val) omegaSpikeMap := by
  apply continuous_iff_coinduced_le.mpr
  unfold beforeTopology
  apply le_iInf
  intro δ
  apply continuous_iff_coinduced_le.mp
  apply continuous_induced_rng.mpr
  exact continuous_omegaSpikeBeforeInclusion δ

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
