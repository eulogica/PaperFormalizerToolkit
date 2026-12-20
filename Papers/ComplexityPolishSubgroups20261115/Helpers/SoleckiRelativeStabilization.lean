module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiSuccessorCriterion
public import Papers.ComplexityPolishSubgroups20261115.TThmSaintRaymondRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem soleckiRank_le_of_stage_eq (H : PolishSubgroup G) (a : CountableOrdinal)
    (hEq : soleckiStage H a = H) : soleckiRank H ≤ a.val := by
  unfold soleckiRank
  exact csInf_le (OrderBot.bddBelow _) ⟨a, rfl, hEq⟩

/-- A source of relative multiplicative class three in its current stage
is reached at the next stage of the actual recursion. -/
theorem soleckiStage_succ_eq_of_relative_isPi_three
    (H : PolishSubgroup G) (a : CountableOrdinal)
    (hPi : let B := soleckiStage H a
      @IsPi B.subgroup B.topology 3 {x : B.subgroup | (x : G) ∈ H.subgroup}) :
    soleckiStage H a.succ = H := by
  apply PolishSubgroup.eq_of_subgroup_eq
  let B := soleckiStage H a
  let _ : TopologicalSpace B.subgroup := B.topology
  let _ : IsTopologicalGroup B.subgroup := B.topologicalGroup
  let _ : PolishSpace B.subgroup := B.polish
  have hHB := soleckiStage_contains H a
  let Q := H.inIntermediate B hHB
  have hQ (x : B.subgroup) : x ∈ Q.subgroup ↔ (x : G) ∈ H.subgroup :=
    H.mem_inIntermediate B hHB x
  have hQPi : IsPi B.subgroup 3 (Q.subgroup : Set B.subgroup) := by
    rw [show (Q.subgroup : Set B.subgroup) = {x : B.subgroup | (x : G) ∈ H.subgroup} from Set.ext hQ]
    exact hPi
  have hEq : (soleckiFirstPolishSubgroup Q).subgroup = Q.subgroup :=
    le_antisymm (soleckiFirstPolishSubgroup_le_of_isPi_three Q Q.subgroup le_rfl hQPi)
      (soleckiFirstPolishSubgroup_contains Q)
  rw [soleckiStage_succ_subgroup_eq_firstInIntermediate H a hHB]
  change (soleckiFirstPolishSubgroup Q).subgroup.map B.subgroup.subtype = H.subgroup
  rw [hEq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hQ y).1 hy
  · intro hx
    let y : B.subgroup := ⟨x, hHB hx⟩
    exact ⟨y, (hQ y).2 hx, rfl⟩

/-- Stabilization at a successor and strictness at its predecessor determine
the exact Solecki rank. -/
theorem soleckiRank_eq_succ_of_stage_eq_of_stage_ne (H : PolishSubgroup G)
    (a : CountableOrdinal) (hEq : soleckiStage H a.succ = H) (hNe : soleckiStage H a ≠ H) :
    soleckiRank H = a.val + 1 := by
  unfold soleckiRank
  apply IsLeast.csInf_eq
  refine ⟨⟨a.succ, rfl, hEq⟩, ?_⟩
  rintro _ ⟨b, rfl, hbeq⟩
  have hab : a.val < b.val := lt_of_not_ge fun hba ↦
    hNe (soleckiStage_eq_source_of_le_of_eq H b a hba (congrArg PolishSubgroup.subgroup hbeq))
  exact Order.add_one_le_of_lt hab

end Papers.ComplexityPolishSubgroups20261115
