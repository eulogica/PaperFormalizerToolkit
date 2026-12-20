module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeGeometry
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeRelativePiThreeUpper

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace Order SequenceGroups
open scoped Ordinal

noncomputable section

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank
local notation "Node" => CofinalSystem.Node spikeCofinalSystem spikeOmegaRank

theorem omegaNode_root_or_finite (u : Node) :
    u = (sω).root ωc ∨ ((sω).level u).val < (ωc).val := by
  obtain ⟨p, hp⟩ := u
  cases p with
  | nil => exact Or.inl (Subtype.ext rfl)
  | cons k t =>
    right
    have hPref : (omegaBranchRoot k).val <+: (k :: t) := by
      exact ⟨t, rfl⟩
    exact ((sω).level_le_of_path_prefix hPref).trans_lt
      ((sω).child_lt ((sω).root ωc) Ordinal.omega0_ne_zero k)

theorem crossingValue_omegaSpike (a : ℕ → ℝ) {δ : Ordinal}
    (p : Crossing sω (α := ωc) δ) :
    crossingValue sω (omegaSpikeLeaves a) p = 0 := by
  let u := p.val.1
  let i := p.val.2
  have hu := crossing_parent_positive sω p
  change weight i • nodeValue sω (omegaSpikeLeaves a) ((sω).child u hu i) = 0
  obtain hRoot | hFinite := omegaNode_root_or_finite u
  · have hChild : (sω).child u hu i = omegaBranchRoot i :=
      Subtype.ext (congrArg (fun v : Node ↦ v.val ++ [i]) hRoot)
    rw [hChild, nodeValue_omegaSpike_branch, smul_zero]
  · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hFinite
    cases n with
    | zero => exact (hu (by simpa using hn)).elim
    | succ n =>
      have hU : (sω).level u = (spikeFiniteRank n).succ := by
        apply Subtype.ext
        rw [← spikeFiniteRank_succ]
        exact hn
      have hChild : (sω).childLevel ((sω).level u) i = spikeFiniteRank n := by
        rw [hU, (sω).child_succ]
      have hLower : (n : Ordinal.{0}) < δ := by
        have h := p.property.1
        change ((sω).childLevel ((sω).level u) i).val < δ at h
        rw [hChild] at h
        exact h
      have hUpper : δ < (n : Ordinal.{0}) + 1 := by
        have h := p.property.2
        change δ < ((sω).level u).val at h
        rw [hU] at h
        exact h
      exact ((not_le_of_gt hUpper) (Order.add_one_le_of_lt hLower)).elim

theorem omegaSpikeValue_abs_of_below (a : ℕ → ℝ) {u : Node} {k : ℕ}
    (h : OmegaSpikeBelow u k) :
    |omegaSpikeValue a u| =
      (printedPathScale [k] / printedPathScale u.val) * |a k| := by
  rw [omegaSpikeValue_of_hasBelow a h, abs_mul,
    abs_of_pos (div_pos (printedPathScale_pos _) (printedPathScale_pos _))]

theorem omegaSpikeValue_bound (a : ℕ → ℝ) {u : Node} {k : ℕ}
    (h : OmegaSpikeBelow u k) :
    |omegaSpikeValue a u| ≤ |a k| / (2 : ℝ) ^ (k + 1) := by
  rw [omegaSpikeValue_abs_of_below a h]
  have hP := printedPathScale_le_of_prefix h
  have hK : printedPathScale (omegaSpikeNode k).val =
      printedPathScale [k] * (2 : ℝ) ^ (k + 1) := by
    rw [omegaSpikeNode, printedPathScale_child, omegaBranchRoot_path, omegaSpikeIndex_weight]
  rw [hK] at hP
  calc
    _ ≤ (printedPathScale [k] / (printedPathScale [k] * (2 : ℝ) ^ (k + 1))) * |a k| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (printedPathScale_pos _).le
        (mul_pos (printedPathScale_pos _) (by positivity)) hP) (abs_nonneg _)
    _ = _ := by field_simp [(printedPathScale_pos [k]).ne']

theorem omegaSpikeDeepLarge_finite (a : ℕ → ℝ) {C ε : ℝ} (_hC : 0 ≤ C)
    (ha : ∀ k, |a k| ≤ C) (hε : 0 < ε) :
    {u : Node | ε < |omegaSpikeValue a u|}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge (C / ε)
  let U (k : ℕ) := {u : Node | (omegaSpikeNode k).val <+: u.val ∧
    printedPathScale u.val ≤ printedPathScale [k] * |a k| / ε}
  have hFin : (⋃ k ∈ {k : ℕ | k < M}, U k).Finite :=
    (Set.finite_lt_nat M).biUnion fun k _ ↦ finite_printedPathScale_descendants sω _ _
  apply hFin.subset
  intro u hu
  change ε < |omegaSpikeValue a u| at hu
  have h : ∃ k, OmegaSpikeBelow u k := by
    by_contra hn
    rw [omegaSpikeValue_of_noBelow a hn, abs_zero] at hu
    exact hε.not_gt hu
  obtain ⟨k, hk⟩ := h
  have hLt : ε < C / (2 : ℝ) ^ (k + 1) :=
    (hu.trans_le (omegaSpikeValue_bound a hk)).trans_le
      (div_le_div_of_nonneg_right (ha k) (by positivity))
  have hkSmall : k < M := by
    by_contra! hMk
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.le_succ k).trans ((k + 1).lt_two_pow_self).le
    have hMk' : (M : ℝ) ≤ k := by exact_mod_cast hMk
    have hInv : C / ε ≤ (2 : ℝ) ^ (k + 1) := hM.trans (hMk'.trans hpow)
    have hCross := (div_le_iff₀ hε).mp hInv
    have hCross' := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (k + 1))).mp hLt
    linarith
  rw [omegaSpikeValue_abs_of_below a hk, div_mul_eq_mul_div] at hu
  have hWeight : printedPathScale u.val ≤ printedPathScale [k] * |a k| / ε :=
    (lt_div_iff₀ hε).mpr (by
      have h := (lt_div_iff₀ (printedPathScale_pos u.val)).mp hu
      rwa [mul_comm] at h)
    |>.le
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkSmall, hk, hWeight⟩⟩

theorem omegaSpike_leafCondition (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, |a k| ≤ C) :
    HasC0Representative (omegaSpikeLeaves a) := by
  apply (hasC0Representative_iff_tendsto_cofinite _).mpr
  apply (tendsto_cofinite_zero_iff_printedThresholds _).mpr
  intro m
  have hε : 0 < printedSmallThreshold m := by unfold printedSmallThreshold; positivity
  have hF := (omegaSpikeDeepLarge_finite a hC ha hε).preimage Subtype.val_injective.injOn
    (f := fun u : (sω).Leaf ωc ↦ u.val)
  refine ⟨hF.toFinset, ?_⟩
  intro u hu
  rw [Real.norm_eq_abs]
  apply le_of_not_gt
  intro h
  apply hu
  exact hF.mem_toFinset.mpr h

theorem omegaSpike_rowTendsto (a : ℕ → ℝ) (u : Node) :
    ∃ z, Tendsto (row sω (omegaSpikeLeaves a) u) atTop (𝓝 z) := by
  obtain rfl | ⟨k, rfl⟩ | hDeep := omegaNode_eq_root_or_branch_or_deep u
  · exact ⟨0, by simp only [show row sω (omegaSpikeLeaves a) ((sω).root ωc) =
        fun _ ↦ 0 from funext (row_omegaSpike_root a)]; exact tendsto_const_nhds⟩
  · have he : (fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[atTop] row sω (omegaSpikeLeaves a) (omegaBranchRoot k) := by
      filter_upwards [eventually_gt_atTop (omegaSpikeIndex k)] with i hi
      simp [row_omegaSpike_branch, hi.ne']
    exact ⟨0, tendsto_const_nhds.congr' he⟩
  · exact ⟨_, by rw [show row sω (omegaSpikeLeaves a) u = fun _ ↦ omegaSpikeValue a u
        from funext (row_omegaSpike_deep a u hDeep)]; exact tendsto_const_nhds⟩

theorem omegaSpike_rowCondition (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, |a k| ≤ C) (δ : Ordinal)
    (hActive : ∀ m, {k : ℕ | ((sω).level (omegaBranchRoot k)).val ≤ δ ∧
      printedSmallThreshold m < |a k|}.Finite) :
    RowCondition sω δ (omegaSpikeLeaves a) := by
  apply (printedRowCondition_iff sω _ _).mpr
  refine ⟨fun u ↦ omegaSpike_rowTendsto a u.val, ?_⟩
  intro m
  have hε : 0 < printedSmallThreshold m := by unfold printedSmallThreshold; positivity
  let K := {k : ℕ | ((sω).level (omegaBranchRoot k)).val ≤ δ ∧ printedSmallThreshold m < |a k|}
  let M := omegaBranchRoot '' K ∪ {u : Node | printedSmallThreshold m < |omegaSpikeValue a u|}
  have hM : M.Finite := ((hActive m).image _).union (omegaSpikeDeepLarge_finite a hC ha hε)
  have hF := hM.preimage Subtype.val_injective.injOn (f := fun u : LevelNode sω (α := ωc) δ ↦ u.val)
  refine ⟨hF.toFinset, ?_⟩
  intro u hu i
  rw [Real.norm_eq_abs]
  apply le_of_not_gt
  intro h
  apply hu
  apply hF.mem_toFinset.mpr
  rcases omegaNode_eq_root_or_branch_or_deep u.val with hr | ⟨k, hk⟩ | hDeep
  · exfalso
    rw [hr, row_omegaSpike_root, abs_zero] at h
    exact hε.not_gt h
  · apply Or.inl
    refine ⟨k, ⟨hk ▸ u.property, ?_⟩, hk.symm⟩
    rw [hk, row_omegaSpike_branch] at h
    split_ifs at h
    · exact h
    · rw [abs_zero] at h
      exact (hε.not_gt h).elim
  · apply Or.inr
    rwa [row_omegaSpike_deep a _ hDeep] at h

theorem omegaSpike_crossingCondition (a : ℕ → ℝ) (δ : Ordinal) :
    CrossingCondition sω δ (omegaSpikeLeaves a) := by
  apply (hasC0Representative_iff_tendsto_cofinite _).mpr
  rw [show crossingValue sω (γ := δ) (omegaSpikeLeaves a) = fun _ ↦ 0
    from funext (crossingValue_omegaSpike a)]
  exact tendsto_const_nhds

theorem omegaSpike_finiteActive (a : ℕ → ℝ) {δ : Ordinal} (hδ : δ < (ωc).val) (m : ℕ) :
    {k : ℕ | ((sω).level (omegaBranchRoot k)).val ≤ δ ∧
      printedSmallThreshold m < |a k|}.Finite := by
  obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hδ
  apply (Set.finite_lt_nat j).subset
  intro k hk
  have hk' := hk.1
  rw [rank_omegaBranchRoot, hj] at hk'
  change ((k + 1 : ℕ) : Ordinal.{0}) ≤ (j : Ordinal.{0}) at hk'
  exact (Nat.cast_le.mp hk')

theorem omegaSpike_mem_before (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) :
    omegaSpikeLeaves a ∈ beforeCarrier sω (ωc).val := by
  intro δ hδ
  have hCurrent (ξ : Ordinal) (hξ : ξ < (ωc).val) :
      CurrentCondition sω ξ (omegaSpikeLeaves a) := by
    by_cases hZero : ξ = 0
    · rw [CurrentCondition, if_pos hZero]
      exact omegaSpike_leafCondition a hC ha
    · rw [CurrentCondition, if_neg hZero]
      exact ⟨omegaSpike_rowCondition a hC ha ξ (omegaSpike_finiteActive a hξ),
        omegaSpike_crossingCondition a ξ⟩
  exact fun ξ hξ ↦ hCurrent ξ (hξ.trans_lt hδ)

theorem omegaBranchRoot_injective : Function.Injective omegaBranchRoot := by
  intro k l he
  have h : [k] = [l] := congrArg Subtype.val he
  exact (List.cons.inj h).1

theorem tendsto_omegaSpike_of_mem_top (a : ℕ → ℝ)
    (ha : omegaSpikeLeaves a ∈ treeCarrier sω (ωc).val) :
    Tendsto a cofinite (𝓝 0) := by
  have hRow : RowCondition sω (ωc).val (omegaSpikeLeaves a) := by
    have h := ((mem_treeCarrier_iff sω (ωc).val (omegaSpikeLeaves a)).mp ha).2
    rw [CurrentCondition, if_neg (show (ωc).val ≠ 0 from Ordinal.omega0_ne_zero)] at h
    exact h.1
  have hCond := ((printedRowCondition_iff sω _ _).mp hRow).2
  apply (tendsto_cofinite_zero_iff_printedThresholds a).mpr
  intro m
  obtain ⟨F, hF⟩ := hCond m
  let f (k : ℕ) : LevelNode sω (α := ωc) (ωc).val :=
    ⟨omegaBranchRoot k, by rw [rank_omegaBranchRoot]; exact (Ordinal.natCast_lt_omega0 (k + 1)).le⟩
  have hf : Function.Injective f := fun _ _ h ↦ omegaBranchRoot_injective (congrArg Subtype.val h)
  have hA := F.finite_toSet.preimage hf.injOn
  refine ⟨hA.toFinset, ?_⟩
  intro k hk
  have hFk : f k ∉ F := fun h ↦ hk (hA.mem_toFinset.mpr h)
  have h := hF (f k) hFk (omegaSpikeIndex k)
  simpa [f, row_omegaSpike_branch] using h

theorem omegaSpike_mem_top_iff (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k, |a k| ≤ C) :
    omegaSpikeLeaves a ∈ treeCarrier sω (ωc).val ↔ Tendsto a cofinite (𝓝 0) := by
  refine ⟨tendsto_omegaSpike_of_mem_top a, ?_⟩
  intro h
  apply (mem_treeCarrier_iff sω (ωc).val (omegaSpikeLeaves a)).mpr
  refine ⟨omegaSpike_mem_before a hC ha, ?_⟩
  rw [CurrentCondition, if_neg (show (ωc).val ≠ 0 from Ordinal.omega0_ne_zero)]
  refine ⟨omegaSpike_rowCondition a hC ha _ ?_, omegaSpike_crossingCondition a _⟩
  intro m
  obtain ⟨F, hF⟩ := (tendsto_cofinite_zero_iff_printedThresholds a).mp h m
  apply F.finite_toSet.subset
  intro k hk
  by_contra! hFk
  exact (not_lt_of_ge (by simpa [Real.norm_eq_abs] using hF k hFk)) hk.2

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
