module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLimitAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFirstColumnDifferencePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceNonarchIntrinsic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy SequenceGroups SequenceGroups.CofinalSystem
open scoped Ordinal

/-- A finite tail as an actual countable ordinal. -/
private def finiteTail (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one⟩

/-- The three exact ambient complexity and rank assertions for the
non-Archimedean sequence construction. The base presentation is connected
to the product by its continuous coordinate equivalence. -/
-- @node: thm:theorem-complexitynap
theorem theorem_complexity_nAP
    {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G] [Nontrivial G]
    {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
    (eH : H ≃* (PNat → G)) (he : Continuous eH) (heInv : Continuous eH.symm)
    (s : CofinalSystem) (α limitBase : CountableOrdinal) (n : ℕ)
    (hlimitBase : limitBase.val = 0 ∨ IsSuccLimit limitBase.val) (hIndex : α.val = 1 + limitBase.val + n) :
    let hα : α.val ≠ 0 := ne_of_gt (by
      rw [hIndex]
      exact (zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + limitBase.val)).trans_le le_self_add)
    let A := s.Ambient α H
    let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
    let F := s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)
    let Z := s.nonarchStage hα eH heInv
    (n = 0 → IsSuccLimit limitBase.val → soleckiRank B = limitBase.val ∧
      IsPi A limitBase.val (B.subgroup : Set A) ∧ ¬ IsSigma A limitBase.val (B.subgroup : Set A)) ∧
    (soleckiRank Z = limitBase.val + n + 1 ∧ soleckiRank F = limitBase.val + n + 1 ∧
      IsPi A (1 + limitBase.val + n + 2) (F.subgroup : Set A) ∧
      ¬ IsSigma A (1 + limitBase.val + n + 2) (F.subgroup : Set A)) ∧
    (n = 0 → IsSigma A (1 + limitBase.val + 1) (Z.subgroup : Set A) ∧
      ¬ IsPi A (1 + limitBase.val + 1) (Z.subgroup : Set A)) ∧
    (n ≠ 0 → IsDifferencePi A (1 + limitBase.val + n + 1) (Z.subgroup : Set A) ∧
      ¬ IsDifferencePi A (1 + limitBase.val + n + 1) (Z.subgroup : Set A)ᶜ) := by
  dsimp only
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  let _ : Nontrivial H := ⟨⟨eH.symm (fun _ ↦ x), eH.symm (fun _ ↦ y), fun h ↦
    hxy (congrFun (eH.symm.injective h) 1)⟩⟩
  have hα : α.val ≠ 0 := ne_of_gt (by
    rw [hIndex]
    exact (zero_lt_one.trans_le (le_self_add : (1 : Ordinal.{0}) ≤ 1 + limitBase.val)).trans_le le_self_add)
  let ρ := limitBase.add (finiteTail n)
  have hρIndex : α.val = 1 + ρ.val := by
    change α.val = 1 + (limitBase.val + n)
    simpa only [add_assoc] using hIndex
  let F := s.exactStagePolishSubgroup (G := H) (α := α) (γ := α.val)
  let B := s.exactBeforePolishSubgroup (G := H) (α := α) (γ := α)
  let Z := s.nonarchStage hα eH heInv
  have hF : (F.subgroup : Set (s.Ambient α H)) = s.stageCarrier α.val :=
    Set.ext fun x ↦ s.mem_stageSubgroup x α.val
  have hB : (B.subgroup : Set (s.Ambient α H)) = s.beforeCarrier α.val :=
    Set.ext fun x ↦ s.mem_beforeSubgroup x α.val
  have hFClass := s.exactPi_ambient_exactStage_on_nonarch_product hα ρ hρIndex eH he heInv
  have hZRank := s.soleckiRank_nonarchStage hα ρ hρIndex eH he heInv
  have hFRank := s.soleckiRank_exactStage_on_nonarch_product hα ρ hρIndex eH he heInv
  refine ⟨?_, ⟨hZRank, hFRank, ?_⟩, ?_, ?_⟩
  · intro hn hLim
    have hEq : α.val = limitBase.val := by
      simpa only [hn, Nat.cast_zero, add_zero,
        Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)] using hIndex
    have hαLim : IsSuccLimit α.val := hEq.symm ▸ hLim
    rw [hB, ← hEq]
    exact ⟨s.soleckiRank_exactBefore_of_isSuccLimit (G := H) hαLim,
      s.exactPi_ambient_exactBefore_of_isSuccLimit (G := H) hαLim⟩
  · rw [hF]
    simpa only [show ρ.val = limitBase.val + n from rfl, add_assoc] using hFClass
  · intro hn
    have hEq : ρ = limitBase := Subtype.ext (by
      change limitBase.val + (n : Ordinal.{0}) = limitBase.val
      simp only [hn, Nat.cast_zero, add_zero])
    have hαIndex : α.val = 1 + limitBase.val := by rwa [hEq] at hρIndex
    exact s.exactSigma_ambient_nonarchStage hα limitBase hαIndex hlimitBase eH he heInv
  · intro hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      let d := limitBase.add (finiteTail k)
      have hd : ρ = d.succ := Subtype.ext (by
        change limitBase.val + ((k + 1 : ℕ) : Ordinal.{0}) = (limitBase.val + k) + 1
        simp only [Nat.cast_add, Nat.cast_one, add_assoc])
      have hIndexD : α.val = 1 + d.succ.val := by rwa [hd] at hρIndex
      have hClass := CosetComplexity.countableStructuresClassifiability_of_nonarchimedean_subgroup Z
        (s.nonarchStage_nonarchimedean_of_product hα eH he heInv)
      have hD := exactDifference_ambient_of_relative_sigmaTwo_succ Z d hClass
        (s.isSigma_two_nonarchStage_in_soleckiStage hα d.succ hIndexD eH he heInv)
        (s.soleckiStage_ne_nonarchStage hα d.succ hIndexD eH he heInv)
      simpa only [← hd, show ρ.val = limitBase.val + (k.succ : ℕ) from rfl, add_assoc] using hD

end Papers.ComplexityPolishSubgroups20261115
