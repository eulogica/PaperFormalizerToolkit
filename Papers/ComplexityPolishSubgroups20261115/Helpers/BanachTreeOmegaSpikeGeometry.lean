module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedPathWeights

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology Order SequenceGroups
open scoped Ordinal

noncomputable section

/-- The finite rank written as a countable ordinal. -/
def spikeFiniteRank (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

/-- The height of the literal limit example. -/
def spikeOmegaRank : CountableOrdinal := ⟨ω, Ordinal.omega0_lt_omega_one⟩

/-- Choose the prescribed cofinal sequence at ω. Child indices in Lean are
zero based, so the printed positive index k corresponds to k - 1. -/
def spikeCofinalSystem : CofinalSystem := by
  classical
  let child (α : CountableOrdinal) (n : ℕ) :=
    if α = spikeOmegaRank then spikeFiniteRank (n + 1)
    else chosenCofinalSystem.childLevel α n
  refine ⟨child, ?_, ?_, ?_, ?_⟩
  · intro α hα n
    by_cases h : α = spikeOmegaRank
    · subst α
      simpa [child, spikeFiniteRank, spikeOmegaRank] using Ordinal.natCast_lt_omega0 (n + 1)
    · simpa [child, h] using chosenCofinalSystem.childLevel_lt α hα n
  · intro α n
    have h : CountableOrdinal.succ α ≠ spikeOmegaRank := by
      intro hEq
      have hval : α.val + 1 = ω := congrArg Subtype.val hEq
      apply Order.not_isSuccLimit_succ α.val
      simpa only [succ_eq_add_one, hval] using Ordinal.isSuccLimit_omega0
    simpa [child, h] using chosenCofinalSystem.child_succ α n
  · intro α hα
    by_cases h : α = spikeOmegaRank
    · subst α
      intro m n hmn
      change (child spikeOmegaRank m).val < (child spikeOmegaRank n).val
      simpa [child, spikeFiniteRank] using
        (show ((m + 1 : ℕ) : Ordinal.{0}) < (n + 1 : ℕ) from
          Nat.cast_lt.mpr (Nat.add_lt_add_right hmn 1))
    · simpa [child, h] using chosenCofinalSystem.increasing α hα
  · intro α hα β hβ
    by_cases h : α = spikeOmegaRank
    · subst α
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hβ
      refine ⟨n, ?_⟩
      simp [child, spikeFiniteRank, hn]
    · simpa [child, h] using chosenCofinalSystem.cofinal α hα β hβ

@[simp]
theorem spikeCofinalSystem_childLevel_omega (k : ℕ) :
    spikeCofinalSystem.childLevel spikeOmegaRank k = spikeFiniteRank (k + 1) := by
  simp [spikeCofinalSystem]

theorem spikeFiniteRank_succ (k : ℕ) :
    spikeFiniteRank (k + 1) = (spikeFiniteRank k).succ := by
  apply Subtype.ext
  change ((k + 1 : ℕ) : Ordinal.{0}) = (k : Ordinal.{0}) + 1
  simp

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank
local notation "Node" => CofinalSystem.Node spikeCofinalSystem spikeOmegaRank

/-- The node immediately below the root in branch k. -/
def omegaBranchRoot (k : ℕ) : Node :=
  (sω).child ((sω).root ωc) Ordinal.omega0_ne_zero k

@[simp] theorem omegaBranchRoot_path (k : ℕ) : (omegaBranchRoot k).val = [k] := rfl

@[simp] theorem rank_omegaBranchRoot (k : ℕ) :
    (sω).level (omegaBranchRoot k) = spikeFiniteRank (k + 1) := by
  exact (CofinalSystem.level_child sω ((sω).root ωc) Ordinal.omega0_ne_zero k).trans
    (spikeCofinalSystem_childLevel_omega k)

theorem omegaBranchRoot_pos (k : ℕ) : ((sω).level (omegaBranchRoot k)).val ≠ 0 := by
  rw [rank_omegaBranchRoot]
  simp [spikeFiniteRank]

/-- Lean's zero-based child index for the printed coordinate M_k = 2^k. -/
def omegaSpikeIndex (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

theorem omegaSpikeIndex_weight (k : ℕ) :
    weight (omegaSpikeIndex k) = (2 : ℝ) ^ (k + 1) := by
  unfold omegaSpikeIndex weight
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  norm_cast

/-- The grandchild below the selected branch at which the spike is placed. -/
def omegaSpikeNode (k : ℕ) : Node :=
  (sω).child (omegaBranchRoot k) (omegaBranchRoot_pos k) (omegaSpikeIndex k)

@[simp] theorem omegaSpikeNode_path (k : ℕ) :
    (omegaSpikeNode k).val = [k, omegaSpikeIndex k] := rfl

@[simp] theorem rank_omegaSpikeNode (k : ℕ) :
    (sω).level (omegaSpikeNode k) = spikeFiniteRank k := by
  rw [omegaSpikeNode, (sω).level_child, rank_omegaBranchRoot, spikeFiniteRank_succ, (sω).child_succ]

def OmegaSpikeBelow (u : Node) (k : ℕ) : Prop := (omegaSpikeNode k).val <+: u.val

theorem omegaSpikeBelow_unique {u : Node} {k l : ℕ}
    (hk : OmegaSpikeBelow u k) (hl : OmegaSpikeBelow u l) : k = l := by
  obtain ⟨t, ht⟩ := hk
  obtain ⟨r, hr⟩ := hl
  change [k, omegaSpikeIndex k] ++ t = u.val at ht
  change [l, omegaSpikeIndex l] ++ r = u.val at hr
  exact (List.cons.inj (ht.trans hr.symm)).1

theorem omegaSpikeBelow_at_branch_child (k i l : ℕ) :
    OmegaSpikeBelow ((sω).child (omegaBranchRoot k) (omegaBranchRoot_pos k) i) l ↔
      k = l ∧ i = omegaSpikeIndex k := by
  change [l, omegaSpikeIndex l] <+: [k, i] ↔ _
  constructor
  · intro h
    have he := h.eq_of_length_le (by simp)
    simp only [List.cons.injEq, and_true] at he
    exact ⟨he.1.symm, he.2.symm.trans (congrArg omegaSpikeIndex he.1)⟩
  · rintro ⟨rfl, rfl⟩
    exact List.prefix_rfl

theorem omegaSpikeBelow_at_child_deep {u : Node} (hu : ((sω).level u).val ≠ 0)
    (hDeep : 2 ≤ u.val.length) (i k : ℕ) :
    OmegaSpikeBelow ((sω).child u hu i) k ↔ OmegaSpikeBelow u k := by
  change [k, omegaSpikeIndex k] <+: (u.val ++ [i]) ↔ [k, omegaSpikeIndex k] <+: u.val
  exact List.isPrefix_append_of_length (by simpa using hDeep)

theorem omegaNode_eq_root_or_branch_or_deep (u : Node) :
    u = (sω).root ωc ∨ (∃ k, u = omegaBranchRoot k) ∨ 2 ≤ u.val.length := by
  obtain ⟨p, hp⟩ := u
  cases p with
  | nil => exact Or.inl (Subtype.ext rfl)
  | cons k t =>
    cases t with
    | nil => exact Or.inr (Or.inl ⟨k, Subtype.ext rfl⟩)
    | cons i t => exact Or.inr (Or.inr (by simp))

/-- Explicit values on the deeper descendants. At leaves this is the printed
product formula, with all leaf coordinates outside the disjoint supports zero. -/
def omegaSpikeValue (a : ℕ → ℝ) (u : Node) : ℝ := by
  classical
  exact if h : ∃ k, OmegaSpikeBelow u k then
    (printedPathScale [h.choose] / printedPathScale u.val) * a h.choose
    else 0

theorem omegaSpikeValue_of_hasBelow (a : ℕ → ℝ) {u : Node} {k : ℕ}
    (h : OmegaSpikeBelow u k) :
    omegaSpikeValue a u = (printedPathScale [k] / printedPathScale u.val) * a k := by
  classical
  have hk : ∃ k, OmegaSpikeBelow u k := ⟨k, h⟩
  rw [omegaSpikeValue, dif_pos hk, omegaSpikeBelow_unique hk.choose_spec h]

theorem omegaSpikeValue_of_noBelow (a : ℕ → ℝ) {u : Node}
    (h : ¬ ∃ k, OmegaSpikeBelow u k) : omegaSpikeValue a u = 0 := by
  classical
  rw [omegaSpikeValue, dif_neg h]

theorem omegaSpikeValue_child_deep (a : ℕ → ℝ) {u : Node} (hu : ((sω).level u).val ≠ 0)
    (hDeep : 2 ≤ u.val.length) (i : ℕ) :
    weight i * omegaSpikeValue a ((sω).child u hu i) = omegaSpikeValue a u := by
  by_cases h : ∃ k, OmegaSpikeBelow u k
  · obtain ⟨k, hk⟩ := h
    have hChild := (omegaSpikeBelow_at_child_deep hu hDeep i k).mpr hk
    rw [omegaSpikeValue_of_hasBelow a hChild, omegaSpikeValue_of_hasBelow a hk,
      printedPathScale_child]
    field_simp [(printedPathScale_pos u.val).ne', (weight_pos i).ne']
  · rw [omegaSpikeValue_of_noBelow a h, omegaSpikeValue_of_noBelow a ?_, mul_zero]
    rintro ⟨k, hk⟩
    exact h ⟨k, (omegaSpikeBelow_at_child_deep hu hDeep i k).mp hk⟩

theorem omegaSpikeValue_at_branch_child (a : ℕ → ℝ) (k i : ℕ) :
    weight i * omegaSpikeValue a ((sω).child (omegaBranchRoot k) (omegaBranchRoot_pos k) i) =
      if i = omegaSpikeIndex k then a k else 0 := by
  by_cases h : i = omegaSpikeIndex k
  · subst i
    rw [if_pos rfl, omegaSpikeValue_of_hasBelow a
      ((omegaSpikeBelow_at_branch_child k (omegaSpikeIndex k) k).mpr ⟨rfl, rfl⟩),
      printedPathScale_child, omegaBranchRoot_path]
    field_simp [(printedPathScale_pos [k]).ne', (weight_pos (omegaSpikeIndex k)).ne']
  · rw [if_neg h, omegaSpikeValue_of_noBelow a ?_, mul_zero]
    rintro ⟨l, hl⟩
    exact h ((omegaSpikeBelow_at_branch_child k i l).mp hl).2

def omegaSpikeLeaves (a : ℕ → ℝ) : (sω).Ambient ωc ℝ :=
  fun u ↦ omegaSpikeValue a u.val

theorem nodeValue_omegaSpike_deep (a : ℕ → ℝ) (u : Node) (hDeep : 2 ≤ u.val.length) :
    nodeValue sω (omegaSpikeLeaves a) u = omegaSpikeValue a u := by
  induction u using ((sω).node_wellFounded ωc).induction with
  | h u ih =>
    by_cases hu : ((sω).level u).val = 0
    · exact nodeValue_leaf sω _ ⟨u, hu⟩
    · rw [nodeValue_positive sω _ _ hu]
      have hRow : row sω (omegaSpikeLeaves a) u = fun _ ↦ omegaSpikeValue a u := by
        funext i
        have hChild : 2 ≤ ((sω).child u hu i).val.length := by
          change 2 ≤ (u.val ++ [i]).length
          simpa using Nat.le_succ_of_le hDeep
        rw [row_positive sω _ _ hu, ih _ ((sω).child_lt u hu i) hChild]
        exact omegaSpikeValue_child_deep a hu hDeep i
      rw [hRow]
      exact tendsto_const_nhds.limUnder_eq

theorem row_omegaSpike_deep (a : ℕ → ℝ) (u : Node) (hDeep : 2 ≤ u.val.length) (i : ℕ) :
    row sω (omegaSpikeLeaves a) u i = omegaSpikeValue a u := by
  by_cases hu : ((sω).level u).val = 0
  · exact row_leaf sω _ ⟨u, hu⟩ i
  · have hChild : 2 ≤ ((sω).child u hu i).val.length := by
      change 2 ≤ (u.val ++ [i]).length
      simpa using Nat.le_succ_of_le hDeep
    rw [row_positive sω _ _ hu, nodeValue_omegaSpike_deep a _ hChild]
    exact omegaSpikeValue_child_deep a hu hDeep i

theorem row_omegaSpike_branch (a : ℕ → ℝ) (k i : ℕ) :
    row sω (omegaSpikeLeaves a) (omegaBranchRoot k) i =
      if i = omegaSpikeIndex k then a k else 0 := by
  have hChild : 2 ≤ ((sω).child (omegaBranchRoot k) (omegaBranchRoot_pos k) i).val.length := by
    change 2 ≤ ([k] ++ [i]).length
    simp
  rw [row_positive sω _ _ (omegaBranchRoot_pos k), nodeValue_omegaSpike_deep a _ hChild]
  exact omegaSpikeValue_at_branch_child a k i

theorem nodeValue_omegaSpike_branch (a : ℕ → ℝ) (k : ℕ) :
    nodeValue sω (omegaSpikeLeaves a) (omegaBranchRoot k) = 0 := by
  rw [nodeValue_positive sω _ _ (omegaBranchRoot_pos k)]
  apply Tendsto.limUnder_eq
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (0 : ℝ)))
  filter_upwards [eventually_gt_atTop (omegaSpikeIndex k)] with i hi
  simp [row_omegaSpike_branch, hi.ne']

theorem row_omegaSpike_root (a : ℕ → ℝ) (i : ℕ) :
    row sω (omegaSpikeLeaves a) ((sω).root ωc) i = 0 := by
  rw [row_positive sω _ ((sω).root ωc) Ordinal.omega0_ne_zero]
  change weight i • nodeValue sω (omegaSpikeLeaves a) (omegaBranchRoot i) = 0
  rw [nodeValue_omegaSpike_branch, smul_zero]

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
