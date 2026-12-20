module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorLimitRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology BorelHierarchy Order
open scoped Ordinal

variable {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
  [Nontrivial G] (s : CofinalSystem) {α μ : CountableOrdinal}

/-- The strict-before subgroup at a positive limit has the exact ambient
multiplicative complexity there, even inside a tree of greater height. -/
theorem exactPi_ambient_exactBefore_of_interior_limit (hLim : IsSuccLimit μ.val)
    (hμα : μ.val ≤ α.val) :
    IsPi (s.Ambient α G) μ.val (s.beforeCarrier μ.val) ∧
      ¬ IsSigma (s.Ambient α G) μ.val (s.beforeCarrier μ.val) := by
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := μ)
  let _ : PseudoMetricSpace (s.Ambient α G) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have hRank := s.soleckiRank_exactBefore_of_interior_limit (G := G) hLim hμα
  have hα : α.val ≠ 0 := ne_of_gt ((bot_lt_iff_ne_bot.mpr hLim.ne_bot).trans_le hμα)
  have hOne : (1 : Ordinal.{0}) + μ.val = μ.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hStage : soleckiStage B μ = B :=
    (s.soleckiStage_eq_before_of_interior_sandwich hα B
      (s.summableRoot_subgroup_le_before_of_le hα hμα) le_rfl hμα μ hOne.le).trans
      (congrArg (fun c : CountableOrdinal ↦
        s.exactBeforePolishSubgroup (G := G) (α := α) (γ := c)) (Subtype.ext hOne))
  have hCarrier : (B.subgroup : Set (s.Ambient α G)) = s.beforeCarrier μ.val := by
    ext x
    exact s.mem_beforeSubgroup x μ.val
  rw [← hCarrier]
  refine ⟨?_, ?_⟩
  · have hPi := soleckiStage_limit_isPi_of_earlier B μ hLim (fun b _ ↦
      (soleckiStage_isLeast_cumulative_and_pi B b).2.1.2)
    rwa [hOne, hStage] at hPi
  · intro hSi
    obtain ⟨b, hb, hPi⟩ := limit_complexity B μ hLim hSi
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
