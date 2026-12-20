module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorLimitAmbient
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceTerminalAmbientTransfer

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy SequenceGroups SequenceGroups.CofinalSystem
open scoped Ordinal

private def finiteTail (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

/-- All ambient pointclasses and ranks of the three actual terminal
constructions, including the strict-before group at an interior limit. -/
-- @node: thm:theorem-complexityp
theorem theorem_complexity_P
    {G : Type*} [NormedCommGroup G] [CompleteSpace G] [SecondCountableTopology G]
    (hND : ¬ DiscreteTopology G) (s : CofinalSystem)
    (α limitBase : CountableOrdinal) (n : ℕ)
    (hLimBase : limitBase.val = 0 ∨ IsSuccLimit limitBase.val)
    (hIndex : α.val = 1 + limitBase.val + n) :
    let hα : α.val ≠ 0 := ne_of_gt (by
      rw [hIndex]
      exact (zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + limitBase.val)).trans_le le_self_add)
    let A := s.Ambient α G
    let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := limitBase)
    let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)
    let S := s.summableRootPolishSubgroup (G := G) hα
    let D := s.variationRootPolishSubgroup (G := G) hα
    (IsSuccLimit limitBase.val → soleckiRank B = limitBase.val ∧
      IsPi A limitBase.val (B.subgroup : Set A) ∧ ¬ IsSigma A limitBase.val (B.subgroup : Set A)) ∧
    (soleckiRank S = limitBase.val + n + 1 ∧ soleckiRank D = limitBase.val + n + 1 ∧
      soleckiRank P = limitBase.val + n + 1) ∧
    (IsPi A (1 + limitBase.val + n + 2) (P.subgroup : Set A) ∧
      ¬ IsSigma A (1 + limitBase.val + n + 2) (P.subgroup : Set A)) ∧
    (IsDifferencePi A (1 + limitBase.val + n + 1) (D.subgroup : Set A) ∧
      ¬ IsDifferencePi A (1 + limitBase.val + n + 1) (D.subgroup : Set A)ᶜ) ∧
    (n = 0 → IsSigma A (1 + limitBase.val + 1) (S.subgroup : Set A) ∧
      ¬ IsPi A (1 + limitBase.val + 1) (S.subgroup : Set A)) ∧
    (n ≠ 0 → IsDifferencePi A (1 + limitBase.val + n + 1) (S.subgroup : Set A) ∧
      ¬ IsDifferencePi A (1 + limitBase.val + n + 1) (S.subgroup : Set A)ᶜ) := by
  dsimp only
  obtain ⟨g, hg, _⟩ := exists_nonidentity_sequence_tendsto_one_of_nondiscrete hND
  let _ : Nontrivial G := ⟨⟨g 0, 1, hg 0⟩⟩
  have hα : α.val ≠ 0 := ne_of_gt (by
    rw [hIndex]
    exact (zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + limitBase.val)).trans_le le_self_add)
  let ρ := limitBase.add (finiteTail n)
  have hρVal : ρ.val = limitBase.val + n := rfl
  have hρIndex : α.val = 1 + ρ.val := by simpa only [hρVal, add_assoc] using hIndex
  let B := s.exactBeforePolishSubgroup (G := G) (α := α) (γ := limitBase)
  let P := s.exactStagePolishSubgroup (G := G) (α := α) (γ := α.val)
  have hB : (B.subgroup : Set (s.Ambient α G)) = s.beforeCarrier limitBase.val :=
    Set.ext fun x ↦ s.mem_beforeSubgroup x limitBase.val
  have hP : (P.subgroup : Set (s.Ambient α G)) = s.stageCarrier α.val :=
    Set.ext fun x ↦ s.mem_stageSubgroup x α.val
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hLim
    have hLe : limitBase.val ≤ α.val := by
      rw [hIndex]
      exact le_add_self.trans le_self_add
    rw [hB]
    exact ⟨s.soleckiRank_exactBefore_of_interior_limit (G := G) hLim hLe,
      s.exactPi_ambient_exactBefore_of_interior_limit (G := G) hLim hLe⟩
  · exact ⟨s.soleckiRank_summableRoot hα ρ hρIndex hND,
      s.soleckiRank_variationRoot hα ρ hρIndex hND, s.soleckiRank_terminalStage hα ρ hρIndex hND⟩
  · rw [hP]
    simpa only [hρVal, add_assoc] using s.exactPi_ambient_terminalStage hα ρ hρIndex hND
  · simpa only [hρVal, add_assoc] using s.exactDifference_ambient_variationRoot hα ρ hρIndex hND
  · intro hn
    have hZeroIndex : α.val = 1 + limitBase.val := by
      simpa only [hn, Nat.cast_zero, add_zero] using hIndex
    exact s.exactSigma_ambient_summableRoot hα limitBase hZeroIndex hND hLimBase
  · intro hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      let d := limitBase.add (finiteTail k)
      let γ := CountableOrdinal.one.add d
      have hTop : α = γ.succ := Subtype.ext (by
        change α.val = (1 + (limitBase.val + k)) + 1
        simpa only [Nat.cast_succ, add_assoc] using hIndex)
      subst α
      have h := s.exactDifference_ambient_summableRoot_of_succ hND d (γ := γ) rfl hα
      simpa only [show d.succ.val = limitBase.val + (k.succ : ℕ) by
        change (limitBase.val + k) + 1 = limitBase.val + ((k + 1 : ℕ) : Ordinal.{0})
        simp only [Nat.cast_add, Nat.cast_one, add_assoc], add_assoc] using h

end Papers.ComplexityPolishSubgroups20261115
