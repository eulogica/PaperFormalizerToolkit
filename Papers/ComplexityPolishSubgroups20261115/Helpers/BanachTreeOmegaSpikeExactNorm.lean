module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeNorm

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set SequenceGroups
open scoped Ordinal

noncomputable section

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank
local notation "Node" => CofinalSystem.Node spikeCofinalSystem spikeOmegaRank

/-- Following children with positive printed index 1 preserves the path
product and reaches a leaf by strict rank descent. -/
theorem exists_spike_leaf_samePathScale (v : Node) :
    ∃ l : (sω).Leaf ωc, v.val <+: l.val.val ∧
      printedPathScale l.val.val = printedPathScale v.val := by
  induction v using ((sω).node_wellFounded ωc).induction with
  | h v ih =>
    by_cases hv : ((sω).level v).val = 0
    · exact ⟨⟨v, hv⟩, List.prefix_rfl, rfl⟩
    · let u := (sω).child v hv 0
      obtain ⟨l, hl, hScale⟩ := ih u ((sω).child_lt v hv 0)
      refine ⟨l, (show v.val <+: u.val from ⟨[0], rfl⟩).trans hl, ?_⟩
      exact hScale.trans (by
        change printedPathScale ((sω).child v hv 0).val = _
        rw [printedPathScale_child, weight_zero, mul_one])

theorem exists_spike_leaf_exactValue (a : ℕ → ℝ) (k : ℕ) :
    ∃ l : (sω).Leaf ωc, |omegaSpikeLeaves a l| = |a k| / (2 : ℝ) ^ (k + 1) := by
  obtain ⟨l, hl, hScale⟩ := exists_spike_leaf_samePathScale (omegaSpikeNode k)
  refine ⟨l, ?_⟩
  change |omegaSpikeValue a l.val| = _
  have h : OmegaSpikeBelow l.val k := hl
  have hScale' : printedPathScale (omegaSpikeNode k).val =
      printedPathScale [k] * (2 : ℝ) ^ (k + 1) := by
    rw [omegaSpikeNode, printedPathScale_child, omegaBranchRoot_path, omegaSpikeIndex_weight]
  rw [omegaSpikeValue_abs_of_below a h, hScale, hScale']
  field_simp [(printedPathScale_pos [k]).ne']

theorem omegaSpike_leafValue_le_stageNorm (a : ℕ → ℝ) {δ : Ordinal}
    (x : treeSpace sω (Z := ℝ) (α := ωc) δ) (hx : x.val = omegaSpikeLeaves a)
    (l : (sω).Leaf ωc) : |omegaSpikeLeaves a l| ≤ prescribedNorm sω x := by
  have hZero (y : treeSpace sω (Z := ℝ) (α := ωc) 0) (hy : y.val = omegaSpikeLeaves a) :
      |omegaSpikeLeaves a l| ≤ prescribedNorm sω y := by
    have h := (norm_discreteC0_le_iff (leafRepresentative sω y)
      (norm_nonneg _)).mp le_rfl l
    rw [prescribedNorm, dif_pos rfl]
    simpa only [leafRepresentative_eval, hy, Real.norm_eq_abs] using h
  by_cases hδ : δ = 0
  · subst δ
    exact hZero x hx
  · exact (hZero (treeInclusion sω zero_le x) hx).trans
      (prescribedNorm_inclusion_le sω (lt_of_le_of_ne zero_le (Ne.symm hδ)) x)

/-- The individual branch contribution to any finite predecessor norm.
The full pulse is present exactly when its rank is reached. -/
def omegaSpikeBranchGauge (a : ℕ → ℝ) (δ : Ordinal) (k : ℕ) : ℝ :=
  if ((sω).level (omegaBranchRoot k)).val ≤ δ then |a k| else |a k| / (2 : ℝ) ^ (k + 1)

/-- The exact finite-stage norm formula in the proof of Example 11.11.
The supremum combines a finite maximum of active coordinates and the
supremum over the remaining dyadically attenuated coordinates. -/
theorem omegaSpike_prescribedNorm_iSup_gauge (a : ℕ → ℝ) {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    {δ : Ordinal} (x : treeSpace sω (Z := ℝ) (α := ωc) δ) (hx : x.val = omegaSpikeLeaves a) :
    prescribedNorm sω x = ⨆ k, omegaSpikeBranchGauge a δ k := by
  let g := omegaSpikeBranchGauge a δ
  have hAtt (k : ℕ) : |a k| / (2 : ℝ) ^ (k + 1) ≤ |a k| :=
    div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hBg : BddAbove (range g) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : ((sω).level (omegaBranchRoot k)).val ≤ δ
    · simpa only [g, omegaSpikeBranchGauge, if_pos hk] using ha k
    · simpa only [g, omegaSpikeBranchGauge, if_neg hk] using (hAtt k).trans (ha k)
  have hgPos (k : ℕ) : 0 ≤ g k := by
    unfold g omegaSpikeBranchGauge
    split_ifs
    · exact abs_nonneg _
    · positivity
  refine le_antisymm ?_ (ciSup_le ?_)
  · apply omegaSpike_prescribedNorm_le a x hx ((hgPos 0).trans (le_ciSup hBg 0))
    · intro k hk
      simpa only [g, omegaSpikeBranchGauge, if_pos hk] using le_ciSup hBg k
    · intro k
      by_cases hk : ((sω).level (omegaBranchRoot k)).val ≤ δ
      · exact (hAtt k).trans (by
          simpa only [g, omegaSpikeBranchGauge, if_pos hk] using le_ciSup hBg k)
      · simpa only [g, omegaSpikeBranchGauge, if_neg hk] using le_ciSup hBg k
  · intro k
    by_cases hk : ((sω).level (omegaBranchRoot k)).val ≤ δ
    · simpa only [g, omegaSpikeBranchGauge, if_pos hk] using
        omegaSpike_prescribedNorm_ge_branch a x hx k hk
    · obtain ⟨l, hl⟩ := exists_spike_leaf_exactValue a k
      simpa only [g, omegaSpikeBranchGauge, if_neg hk, ← hl] using
        omegaSpike_leafValue_le_stageNorm a x hx l

/-- Equation (limit-spike-norm), expressed with zero-based indices.
The head supremum contains only the first j terms and zeros, so it gives
the finite maximum with value zero when j is zero. -/
theorem omegaSpike_exactFinite_norm (a : ℕ → ℝ) {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    (j : ℕ) (x : treeSpace sω (Z := ℝ) (α := ωc) (spikeFiniteRank j).val)
    (hx : x.val = omegaSpikeLeaves a) :
    prescribedNorm sω x =
      max (⨆ k, if k < j then |a k| else 0)
        (⨆ k, if k < j then 0 else |a k| / (2 : ℝ) ^ (k + 1)) := by
  let f (k : ℕ) := if k < j then |a k| else 0
  let g (k : ℕ) := if k < j then 0 else |a k| / (2 : ℝ) ^ (k + 1)
  let p := omegaSpikeBranchGauge a (spikeFiniteRank j).val
  have hC := (abs_nonneg (a 0)).trans (ha 0)
  have hAtt (k : ℕ) : |a k| / (2 : ℝ) ^ (k + 1) ≤ C :=
    (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (ha k)
  have hfC (k : ℕ) : f k ≤ C := by
    unfold f
    split_ifs
    · exact ha k
    · exact hC
  have hgC (k : ℕ) : g k ≤ C := by
    unfold g
    split_ifs
    · exact hC
    · exact hAtt k
  have hf : BddAbove (range f) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hfC k
  have hg : BddAbove (range g) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hgC k
  have hp (k : ℕ) : p k = max (f k) (g k) := by
    have hEq : ((sω).level (omegaBranchRoot k)).val ≤ (spikeFiniteRank j).val ↔ k < j := by
      rw [rank_omegaBranchRoot]
      change ((k + 1 : ℕ) : Ordinal.{0}) ≤ (j : Ordinal.{0}) ↔ _
      exact Nat.cast_le.trans Nat.succ_le_iff
    by_cases hk : k < j
    · unfold p omegaSpikeBranchGauge
      rw [if_pos (hEq.mpr hk)]
      simp only [f, g, if_pos hk]
      exact (max_eq_left (abs_nonneg (a k))).symm
    · unfold p omegaSpikeBranchGauge
      rw [if_neg (fun h ↦ hk (hEq.mp h))]
      simp only [f, g, if_neg hk]
      exact (max_eq_right (show 0 ≤ |a k| / (2 : ℝ) ^ (k + 1) from
        div_nonneg (abs_nonneg _) (by positivity))).symm
  have hpBdd : BddAbove (range p) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [hp]
    exact max_le (hfC k) (hgC k)
  rw [omegaSpike_prescribedNorm_iSup_gauge a ha x hx]
  change (⨆ k, p k) = max (⨆ k, f k) (⨆ k, g k)
  refine le_antisymm (ciSup_le ?_) (max_le (ciSup_le ?_) (ciSup_le ?_))
  · intro k
    rw [hp]
    exact max_le_max (le_ciSup hf k) (le_ciSup hg k)
  · intro k
    exact (le_max_left _ _).trans (hp k ▸ le_ciSup hpBdd k)
  · intro k
    exact (le_max_right _ _).trans (hp k ▸ le_ciSup hpBdd k)

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
