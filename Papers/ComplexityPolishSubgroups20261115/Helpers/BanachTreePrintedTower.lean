module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedSuccessor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Topology TopologicalSpace BorelHierarchy Order
open SequenceGroups
open scoped Ordinal

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z] [SeparableSpace Z] {α : CountableOrdinal}

local notation "A" => TreeAmbient s (Z := Z) (α := α)

/-- The displayed index 1 + β, with countability from the tree height. -/
def treePrintedIndex (β : CountableOrdinal) (hβα : 1 + β.val ≤ α.val) :
    CountableOrdinal :=
  ⟨1 + β.val, hβα.trans_lt α.property⟩

theorem treePrintedIndex_pos (β : CountableOrdinal) (hβα : 1 + β.val ≤ α.val) :
    0 < (treePrintedIndex β hβα).val :=
  zero_lt_one.trans_le le_self_add

theorem treePolishBefore_of_succ (γ : CountableOrdinal) (hγ : γ.val ≠ 0)
    (δ : Ordinal) (hEq : γ.val = δ + 1) :
    (treePolishBefore s (Z := Z) (α := α) hγ).subgroup =
      (treePolishStage s δ).subgroup := by
  apply le_antisymm
  · exact treePolishBefore_le_stage s hγ (hEq ▸ lt_add_one δ)
  · intro x hx
    rw [mem_treePolishStage] at hx
    rw [mem_treePolishBefore]
    intro ξ hξ
    have hle : ξ ≤ δ := by
      by_contra! h
      exact (not_lt_of_ge (Order.add_one_le_of_lt h)) (hEq ▸ hξ)
    exact (treeInclusion s hle ⟨_, hx⟩).property

theorem treePolishStage_zero :
    (treePolishStage s (Z := Z) (α := α) 0).subgroup = ⊤ := by
  ext x
  exact iff_true_intro ((mem_treePolishStage s 0 x).mpr
    (show treeSpace s 0 from Multiplicative.toAdd x).property)

theorem treePolishStage_top_dense :
    Dense ((treePolishStage s (Z := Z) (α := α) α.val).subgroup : Set A) := by
  change DenseRange (treeZeroHom s (Z := Z) (α := α) α.val)
  exact denseRange_treeInclusion s zero_le

/-- The exact tower of every source between the full top stage and the
strict-before top stage. Equality of bundles includes the canonical topology. -/
theorem treeSoleckiStage_eq_before (hα : 0 < α.val) (N : PolishSubgroup A)
    (hTN : (treePolishStage s α.val).subgroup ≤ N.subgroup)
    (hNT : N.subgroup ≤ (treePolishBefore s hα.ne').subgroup)
    (β : CountableOrdinal) (hβα : 1 + β.val ≤ α.val) :
    soleckiStage N β =
      treePolishBefore s (treePrintedIndex_pos β hβα).ne' := by
  apply PolishSubgroup.eq_of_subgroup_eq
  refine (@Ordinal.limitRecOn
    (fun b : Ordinal.{0} ↦ ∀ hb : b < ω₁, ∀ hba : 1 + b ≤ α.val,
      (soleckiStage N ⟨b, hb⟩).subgroup =
        (treePolishBefore s (treePrintedIndex_pos ⟨b, hb⟩ hba).ne').subgroup)
    β.val ?_ ?_ ?_) β.property hβα
  · intro hb hba
    let z : CountableOrdinal := ⟨0, hb⟩
    let q := treePrintedIndex z hba
    have hQ : q.val = 0 + 1 := by simp [q, treePrintedIndex, z]
    have hZ := treePolishBefore_of_succ (Z := Z) (α := α) s q
      (treePrintedIndex_pos z hba).ne' 0 hQ
    rw [hZ, treePolishStage_zero, soleckiStage_zero_subgroup]
    ext x
    have hD := (treePolishStage_top_dense (Z := Z) (α := α) s).mono hTN
    change x ∈ closure (N.subgroup : Set A) ↔ x ∈ (⊤ : Subgroup A)
    rw [hD.closure_eq]
    exact iff_true_intro (Subgroup.mem_top x)
  · intro b ih hb hba
    have hb' : b < ω₁ := (lt_add_one b).trans hb
    let prev : CountableOrdinal := ⟨b, hb'⟩
    have hlt : 1 + prev.val < α.val := by
      change (1 : Ordinal.{0}) + b < α.val
      exact (lt_add_one _).trans_le (by rwa [add_assoc])
    let q := treePrintedIndex prev hlt.le
    have hq : 0 < q.val := treePrintedIndex_pos prev hlt.le
    let B := treePolishBefore s (Z := Z) (α := α) hq.ne'
    have hEq : soleckiStage N prev = B :=
      PolishSubgroup.eq_of_subgroup_eq _ _ (ih hb' hlt.le)
    have hSource := soleckiStage_contains N prev
    have hNB : N.subgroup ≤ B.subgroup := by rwa [← hEq]
    change (soleckiStage N prev.succ).subgroup =
      (treePolishBefore s (treePrintedIndex_pos prev.succ hba).ne').subgroup
    rw [soleckiStage_succ_subgroup_eq_firstInIntermediate N prev hSource,
      firstInIntermediate_congr N _ B hEq hSource hNB]
    rw [treeFirstInIntermediate_eq s hq hlt hα.ne' N hTN hNT hNB]
    symm
    apply treePolishBefore_of_succ
    exact (add_assoc 1 b 1).symm
  · intro l hLim ih hb hba
    let lim : CountableOrdinal := ⟨l, hb⟩
    let sys := chosenCofinalSystem
    have hOne : (1 : Ordinal.{0}) + l = l :=
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
    have hne : l ≠ 0 := hLim.ne_bot
    rw [soleckiStage_limit_stage N lim hLim, PolishSubgroup.intersection_subgroup]
    ext x
    rw [Subgroup.mem_iInf, mem_treePolishBefore]
    change (∀ n, x ∈ (soleckiStage N (sys.childLevel lim n)).subgroup) ↔
      ∀ d < (1 : Ordinal.{0}) + l, treeAmbientLeaf s x ∈ treeCarrier s d
    rw [hOne]
    have hChild (n : ℕ) : (sys.childLevel lim n).val < l := sys.childLevel_lt lim hne n
    have hLeft (n : ℕ) : 1 + (sys.childLevel lim n).val < l :=
      (add_lt_add_right (hChild n) 1).trans_le hOne.le
    have hBound (n : ℕ) : 1 + (sys.childLevel lim n).val ≤ α.val :=
      (hLeft n).le.trans (hOne ▸ hba)
    have hStep (n : ℕ) : (soleckiStage N (sys.childLevel lim n)).subgroup =
        (treePolishBefore s (treePrintedIndex_pos (sys.childLevel lim n) (hBound n)).ne').subgroup :=
      ih _ (hChild n) (sys.childLevel lim n).property (hBound n)
    constructor
    · intro hx d hd
      have hd' : d + 1 < l := by simpa only [succ_eq_add_one] using hLim.succ_lt hd
      obtain ⟨n, hn⟩ := sys.cofinal lim hLim _ hd'
      have h := hx n
      rw [hStep n, mem_treePolishBefore] at h
      exact h d ((lt_add_one d).trans_le (hn.trans le_add_self))
    · intro hx n
      rw [hStep n, mem_treePolishBefore]
      exact fun d hd ↦ hx d (hd.trans (hLeft n))

theorem treePolishBefore_congr {γ δ : CountableOrdinal} (h : γ.val = δ.val)
    (hγ : γ.val ≠ 0) (hδ : δ.val ≠ 0) :
    treePolishBefore s (Z := Z) (α := α) hγ = treePolishBefore s hδ := by
  apply PolishSubgroup.eq_of_subgroup_eq
  ext x
  rw [mem_treePolishBefore, mem_treePolishBefore, h]

/-- Relative non-Σ₃ yields genuine strictness of the inclusive stage inside
the corresponding positive projective stage. -/
theorem treePolishStage_ne_before (γ : CountableOrdinal) (hγ : 0 < γ.val)
    (hNonadd : ¬ @IsSigma (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeTopology s γ.val) 3 (printedRelativeStage (Z := Z) (α := α) s γ)) :
    (treePolishStage s (Z := Z) (α := α) γ.val).subgroup ≠
      (treePolishBefore s hγ.ne').subgroup := by
  intro hEq
  apply hNonadd
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  have hFull : printedRelativeStage (Z := Z) (α := α) s γ = Set.univ := by
    ext x
    apply iff_true_intro
    let e := treePolishBeforeHomeomorph s (Z := Z) (α := α) hγ.ne'
    let a : A := (e x).val
    have h : a ∈ (treePolishStage s γ.val).subgroup :=
      (congrArg (fun K : Subgroup A ↦ a ∈ K) hEq).mpr (e x).property
    change x.val ∈ treeCarrier s γ.val
    exact (congrArg (fun z : s.Ambient α Z ↦ z ∈ treeCarrier s γ.val)
      (treePolishBeforeHomeomorph_val s hγ.ne' x)).mp
        ((mem_treePolishStage s γ.val a).mp h)
  rw [hFull]
  exact IsSigma.univ_of_pos (by norm_num)

/-- Terminal ranks once the literal relative complexity gives strictness. -/
theorem treePrintedTerminalRanks (hα : 0 < α.val) (ρ : CountableOrdinal)
    (hαρ : α.val = 1 + ρ.val)
    (hStrict : ∀ γ : CountableOrdinal, ∀ hγ : 0 < γ.val, γ.val ≤ α.val →
      (treePolishStage s (Z := Z) (α := α) γ.val).subgroup ≠
        (treePolishBefore s hγ.ne').subgroup) :
    soleckiRank (treePolishStage s (Z := Z) (α := α) α.val) = ρ.val + 1 ∧
      soleckiRank (treePolishBefore s (Z := Z) (α := α) hα.ne') = ρ.val := by
  let T := treePolishStage s (Z := Z) (α := α) α.val
  let B := treePolishBefore s (Z := Z) (α := α) hα.ne'
  have hTB : T.subgroup ≤ B.subgroup := treePolishStage_le_before s hα.ne' le_rfl
  have hρα : 1 + ρ.val ≤ α.val := hαρ.ge
  have hEqT : soleckiStage T ρ = B :=
    (treeSoleckiStage_eq_before s hα T le_rfl hTB ρ hρα).trans
      (treePolishBefore_congr s hαρ.symm _ _)
  have hEqB : soleckiStage B ρ = B :=
    (treeSoleckiStage_eq_before s hα B hTB le_rfl ρ hρα).trans
      (treePolishBefore_congr s hαρ.symm _ _)
  constructor
  · apply soleckiRank_eq_succ_of_stage_eq_of_stage_ne
    · apply soleckiStage_succ_eq_of_relative_isPi_three
      rw [hEqT]
      exact treePolishStage_in_before_isPi_three s hα
    · intro h
      exact hStrict α hα le_rfl (congrArg PolishSubgroup.subgroup (h.symm.trans hEqT))
  · unfold soleckiRank
    apply IsLeast.csInf_eq
    refine ⟨⟨ρ, rfl, hEqB⟩, ?_⟩
    rintro _ ⟨β, rfl, hEqβ⟩
    by_contra! hβ
    have hlt : (1 : Ordinal.{0}) + β.val < α.val := hαρ ▸ add_lt_add_right hβ 1
    let q := treePrintedIndex β hlt.le
    have hq : 0 < q.val := treePrintedIndex_pos β hlt.le
    have hEqβ' : (treePolishBefore s (Z := Z) (α := α) hq.ne').subgroup = B.subgroup :=
      congrArg PolishSubgroup.subgroup
        ((treeSoleckiStage_eq_before s hα B hTB le_rfl β hlt.le).symm.trans hEqβ)
    have hBP : B.subgroup ≤ (treePolishStage s q.val).subgroup :=
      treePolishBefore_le_stage s hα.ne' hlt
    have hPB : (treePolishStage s (Z := Z) (α := α) q.val).subgroup ≤
        (treePolishBefore s hq.ne').subgroup :=
      treePolishStage_le_before s hq.ne' le_rfl
    rw [← hEqβ'] at hBP
    exact hStrict q hq hlt.le (le_antisymm hPB hBP)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
