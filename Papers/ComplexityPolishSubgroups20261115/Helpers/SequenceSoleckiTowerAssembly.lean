module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology Order
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  (s : CofinalSystem) {α : CountableOrdinal}

omit [CompleteSpace G] [SecondCountableTopology G] in
/-- The strict-before stage at a successor is exactly the preceding inclusive stage. -/
theorem beforeSubgroup_add_one_eq_stageSubgroup (γ : Ordinal.{0}) :
    s.beforeSubgroup (G := G) (α := α) (γ + 1) = s.stageSubgroup γ := by
  ext x
  rw [s.mem_beforeSubgroup, s.mem_stageSubgroup]
  constructor
  · intro hx u hu hle
    exact hx u hu (hle.trans_lt (lt_add_one γ))
  · intro hx u hu hlt
    have hle : (s.level u).val ≤ γ := le_of_not_gt fun hgt ↦
      (not_lt_of_ge (Order.add_one_le_of_lt hgt)) hlt
    exact hx u hu hle

/-- The ordinal recurrence assembles the specified successor containment into
the exact carrier identity. The first step is ambient density and the limit
step works through the actual cofinal family used by the Solecki tower. The identity holds up to
any bound `δ` below which the successor step holds. -/
theorem soleckiStage_subgroup_eq_before_of_successor_step
    {δ : Ordinal.{0}} (N : PolishSubgroup (s.Ambient α G))
    (hDense : Dense (N.subgroup : Set (s.Ambient α G)))
    (hSucc : ∀ a : CountableOrdinal, 1 + a.val < δ →
      (soleckiStage N a).subgroup = s.beforeSubgroup (1 + a.val) →
      (soleckiStage N a.succ).subgroup = s.stageSubgroup (1 + a.val))
    (a : CountableOrdinal) (ha : 1 + a.val ≤ δ) :
    (soleckiStage N a).subgroup = s.beforeSubgroup (1 + a.val) := by
  refine (@Ordinal.limitRecOn
    (fun ξ : Ordinal.{0} ↦ ∀ (hξ : ξ < ω₁), 1 + ξ ≤ δ →
      (soleckiStage N ⟨ξ, hξ⟩).subgroup = s.beforeSubgroup (1 + ξ))
    a.val ?_ ?_ ?_) a.property ha
  · intro h₀ _
    have hZero : s.beforeSubgroup (G := G) (α := α) 1 = s.stageSubgroup 0 := by
      simpa only [zero_add] using s.beforeSubgroup_add_one_eq_stageSubgroup
        (G := G) (α := α) 0
    rw [soleckiStage_zero_subgroup, add_zero, hZero]
    ext x
    change x ∈ closure (N.subgroup : Set (s.Ambient α G)) ↔ x ∈ s.stageSubgroup 0
    rw [s.mem_stageSubgroup, s.stageCarrier_zero, hDense.closure_eq]
  · intro η ih hCount hLe
    have hEta : η < ω₁ := (lt_add_one η).trans hCount
    let prev : CountableOrdinal := ⟨η, hEta⟩
    have hlt : (1 : Ordinal.{0}) + η < δ := by
      have hEq : (1 : Ordinal.{0}) + (η + 1) = (1 + η) + 1 := (add_assoc 1 η 1).symm
      rw [hEq] at hLe
      exact (lt_add_one _).trans_le hLe
    change (soleckiStage N prev.succ).subgroup = s.beforeSubgroup (1 + (η + 1))
    rw [← add_assoc, s.beforeSubgroup_add_one_eq_stageSubgroup]
    exact hSucc prev hlt (ih hEta hlt.le)
  · intro l hLim ih hCount hLe
    let lim : CountableOrdinal := ⟨l, hCount⟩
    let sys := chosenCofinalSystem
    have hOne : (1 : Ordinal.{0}) + l = l :=
      Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
    have hBound : l ≤ δ := by simpa only [hOne] using hLe
    have hne : l ≠ 0 := fun h₀ ↦ Ordinal.not_isSuccLimit_zero (h₀ ▸ hLim)
    rw [soleckiStage_limit_stage N lim hLim, PolishSubgroup.intersection_subgroup, hOne]
    have hStage (n : ℕ) :
        (soleckiStage N (sys.childLevel lim n)).subgroup =
          s.beforeSubgroup (1 + (sys.childLevel lim n).val) := by
      have hChild : (sys.childLevel lim n).val < l := sys.childLevel_lt lim hne n
      have hLeft : (1 : Ordinal.{0}) + (sys.childLevel lim n).val < l := by
        exact (add_lt_add_right hChild 1).trans_le hOne.le
      exact ih _ hChild (sys.childLevel lim n).property (hLeft.le.trans hBound)
    ext x
    simp only [Subgroup.mem_iInf, s.mem_beforeSubgroup]
    constructor
    · intro hx u hu hlt
      have hNext : (s.level u).val + 1 < l := by
        simpa only [succ_eq_add_one] using hLim.succ_lt hlt
      obtain ⟨n, hn⟩ := sys.cofinal lim hLim _ hNext
      have hIndex : (s.level u).val < (1 : Ordinal.{0}) + (sys.childLevel lim n).val :=
        ((lt_add_one _).trans_le hn).trans_le le_add_self
      have hN : x ∈ (soleckiStage N (sys.childLevel lim n)).subgroup := hx n
      rw [hStage n, s.mem_beforeSubgroup] at hN
      exact hN u hu hIndex
    · intro hx n
      change x ∈ (soleckiStage N (sys.childLevel lim n)).subgroup
      rw [hStage n, s.mem_beforeSubgroup]
      intro u hu hlt
      have hChild : (sys.childLevel lim n).val < l := sys.childLevel_lt lim hne n
      have hLeft : (1 : Ordinal.{0}) + (sys.childLevel lim n).val < l := by
        exact (add_lt_add_right hChild 1).trans_le hOne.le
      exact hx u hu (hlt.trans hLeft)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
