module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceSoleckiRankAtLimit
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences
public import Papers.ComplexityPolishSubgroups20261115.TLemmaLimitComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology BorelHierarchy Order
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  [Nontrivial G] (s : CofinalSystem) {α : CountableOrdinal}

/-- At every positive limit the actual strict-before subgroup has the exact
ambient multiplicative class at that limit. -/
theorem exactPi_ambient_exactBefore_of_isSuccLimit (hLim : IsSuccLimit α.val) :
    IsPi (s.Ambient α G) α.val (s.beforeCarrier α.val) ∧
      ¬ IsSigma (s.Ambient α G) α.val (s.beforeCarrier α.val) := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := α)
  let _ : PseudoMetricSpace (s.Ambient α G) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have hRank := s.soleckiRank_exactBefore_of_isSuccLimit (G := G) hLim
  have hα : α.val ≠ 0 := hLim.ne_bot
  have hOne : (1 : Ordinal.{0}) + α.val = α.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hStage : soleckiStage B α = B :=
    s.soleckiStage_eq_before_of_summable_sandwich hα B
      (s.summableRoot_subgroup_le_final_before hα) le_rfl α hOne.le |>.trans
      (congrArg (fun a : CountableOrdinal ↦
        s.exactBeforePolishSubgroup (G := G) (α := α) (γ := a)) (Subtype.ext hOne))
  have hCarrier : (B.subgroup : Set (s.Ambient α G)) = s.beforeCarrier α.val := by
    ext x
    exact s.mem_beforeSubgroup x α.val
  rw [← hCarrier]
  refine ⟨?_, ?_⟩
  · have hPi := soleckiStage_limit_isPi_of_earlier B α hLim (fun b _ ↦
      (soleckiStage_isLeast_cumulative_and_pi B b).2.1.2)
    rwa [hOne, hStage] at hPi
  · intro hSi
    obtain ⟨b, hb, hPi⟩ := limit_complexity B α hLim hSi
    have positive : ∀ {c : Ordinal.{0}} {A : Set (s.Ambient α G)},
        IsSigma (s.Ambient α G) c A → 0 < c := by
      intro c A h
      cases h with
      | openSet _ => exact zero_lt_one
      | lowerUnion _ _ hBound _ => exact (hBound 0).1.trans (hBound 0).2
    have hbPos : 0 < b.val := positive hPi
    have hBB : b.val ≤ 1 + b.val + 1 := by
      calc
        b.val = 0 + b.val := (zero_add _).symm
        _ ≤ 1 + b.val := add_le_add_left (show (0 : Ordinal.{0}) ≤ 1 by norm_num) _
        _ ≤ 1 + b.val + 1 := (lt_add_one _).le
    have hSiEq : soleckiStage B b = B := PolishSubgroup.eq_of_subgroup_eq _ _
      (le_antisymm (soleckiStage_le_of_isPi B b B.subgroup le_rfl
        (hPi.mono hbPos hBB))
        (soleckiStage_contains B b))
    exact (not_le_of_gt hb) (hRank ▸ soleckiRank_le_of_stage_eq B b hSiEq)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
