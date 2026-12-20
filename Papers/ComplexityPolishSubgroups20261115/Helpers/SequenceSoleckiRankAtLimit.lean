module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionRows
public import Papers.ComplexityPolishSubgroups20261115.TPropositionSoleckiSubgroupsP0
public import Papers.ComplexityPolishSubgroups20261115.TThmSaintRaymondRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology Order
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  [Nontrivial G] (s : CofinalSystem) {α : CountableOrdinal}

/-- At a positive limit height the final strict-before group has exactly
that Solecki rank. The other stages are strict by the interior insertion. -/
theorem soleckiRank_exactBefore_of_isSuccLimit (hLim : IsSuccLimit α.val) :
    soleckiRank (s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)) = α.val := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)
  have hα : α.val ≠ 0 := fun h0 ↦ Ordinal.not_isSuccLimit_zero (h0 ▸ hLim)
  have hOne : (1 : Ordinal.{0}) + α.val = α.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hSB : (s.summableRootPolishSubgroup (G := G) hα).subgroup ≤ B.subgroup :=
    s.summableRoot_subgroup_le_final_before hα
  have hEq : soleckiStage B α = B := by
    have h := s.soleckiStage_eq_before_of_summable_sandwich hα B hSB le_rfl α hOne.le
    have hId : (⟨1 + α.val, hOne.le.trans_lt α.property⟩ : CountableOrdinal) = α :=
      Subtype.ext hOne
    rwa [hId] at h
  change soleckiRank B = α.val
  unfold soleckiRank
  apply IsLeast.csInf_eq
  refine ⟨⟨α, rfl, hEq⟩, ?_⟩
  rintro _ ⟨a, rfl, ha⟩
  apply le_of_not_gt
  intro haα
  have hγlt : (1 : Ordinal.{0}) + a.val < α.val :=
    (add_lt_add_right haα 1).trans_le hOne.le
  let γ : CountableOrdinal := ⟨1 + a.val, hγlt.trans α.property⟩
  have hγpos : 0 < γ.val := (show (0 : Ordinal.{0}) < 1 from zero_lt_one).trans_le le_self_add
  have hS := s.soleckiStage_eq_before_of_summable_sandwich hα B hSB le_rfl a hγlt.le
  have hB : s.beforeSubgroup (G := G) (α := α) γ.val = B.subgroup :=
    congrArg PolishSubgroup.subgroup (hS.symm.trans ha)
  have hn : ¬ s.beforeCarrier (G := G) (α := α) γ.val ⊆ s.stageCarrier γ.val :=
    not_le_of_gt (s.stageCarrier_ssubset_beforeCarrier hγpos hγlt.le)
  apply hn
  intro x hx
  have hxB : x ∈ B.subgroup := hB ▸ (s.mem_beforeSubgroup x γ.val).2 hx
  exact (s.mem_beforeCarrier_iff x α.val).1
    ((s.mem_beforeSubgroup x α.val).1 hxB) γ.val hγlt

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
