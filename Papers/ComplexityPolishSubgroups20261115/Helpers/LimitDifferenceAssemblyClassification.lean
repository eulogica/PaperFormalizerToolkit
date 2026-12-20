module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceTerminalProposition
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorExactClassification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity Order
open scoped ENNReal Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance assemblyClassificationTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance assemblyClassificationAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- The chosen coordinate functionals and their norm-one series on the
original ℓ₁ domain. Their closed kernel is the domain of the restriction. -/
structure NormingHyperplane (u : ∀ n, A.sourceBlock n) where
  coordinate : ∀ n, StrongDual ℝ (A.sourceBlock n)
  coordinateBound : ∀ n, ‖coordinate n‖ ≤ 1
  coordinateNorm : ∀ n, ‖coordinate n‖ = 1
  coordinateEval : ∀ n, coordinate n (u n) = 1
  seriesNorm : ‖limitHyperplaneSeriesFunctional coordinate coordinateBound‖ = 1

/-- Choose the norming family and hence the literal kernel and restricted
operator in the cofinal construction. -/
-- @node: def:assembly-hyperplane
noncomputable def assemblyHyperplane (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1) :
    NormingHyperplane A u := by
  apply Classical.choice
  obtain ⟨f, hf, hEval, hNorm, _⟩ := exists_limitHyperplaneSeriesFunctional u hu
  exact ⟨⟨f, hf, fun n ↦ (hEval n).1, fun n ↦ (hEval n).2, hNorm⟩⟩

/-- The compact hyperplane construction has the exact ambient class and rank
in the original assembled Hilbert space. -/
theorem exists_exact_hyperplane_classification (hLim : IsSuccLimit limit.val) :
    ∃ (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1),
      let N := A.hyperplanePolishRange f hf
      soleckiRank N = limit.val + 1 ∧
        sourceInStageDifferencePi N limit 2 ∧ ¬ sourceInStageSigma N limit 2 ∧
        cosetBorelIndex N = upper limit ∧
        IsDifferencePi (Multiplicative A.Ambient) (limit.val + 1) (N.subgroup : Set _) ∧
        ¬ IsDifferencePi (Multiplicative A.Ambient) (limit.val + 1) (N.subgroup : Set _)ᶜ := by
  obtain ⟨u, hu, _, _, hEarly, hLimit⟩ := A.lim_lem_small hLim
  let H := A.assemblyHyperplane u hu
  let f := H.coordinate
  let hf := H.coordinateBound
  have hEval (n : ℕ) : f n (u n) = 1 := H.coordinateEval n
  let N := A.hyperplanePolishRange f hf
  have hStage : soleckiStage N limit = A.stage limit :=
    A.lim_lem_towers hLim u hu hEarly f hf hEval limit le_rfl
  have hTrace : {y : (A.stage limit).subgroup | y.val ∈ N.subgroup} =
      A.terminalHyperplane f hf :=
    Set.ext fun y ↦ (A.mem_terminalHyperplane_iff_mem_hyperplanePolishRange f hf y).symm
  obtain ⟨hDiff, hNonSigma⟩ := A.lim_prop_terminal u hu hLimit f hf hEval
  have hD : sourceInStageDifferencePi N limit 2 := by
    change @IsDifferencePi (soleckiStage N limit).subgroup (soleckiStage N limit).topology 2
      {y | y.val ∈ N.subgroup}
    rw [hStage, hTrace]
    exact hDiff
  have hNS : ¬ sourceInStageSigma N limit 2 := by
    change ¬ @IsSigma (soleckiStage N limit).subgroup (soleckiStage N limit).topology 2
      {y | y.val ∈ N.subgroup}
    rw [hStage, hTrace]
    exact hNonSigma
  have hNe : soleckiStage N limit ≠ N := by
    intro hEq
    apply hNS
    change @IsSigma (soleckiStage N limit).subgroup (soleckiStage N limit).topology 2
      {y | y.val ∈ N.subgroup}
    rw [hEq]
    let : TopologicalSpace N.subgroup := N.topology
    apply isSigma_two_iff_exists_closed.mpr
    refine ⟨fun _ ↦ univ, fun _ ↦ isClosed_univ, ?_⟩
    ext y
    simp only [mem_iUnion, mem_univ, mem_ofPred_eq, exists_const, iff_true]
    exact y.property
  have hPi : let B := soleckiStage N limit
      @IsPi B.subgroup B.topology 3 {y : B.subgroup | y.val ∈ N.subgroup} := by
    let B := soleckiStage N limit
    let : TopologicalSpace B.subgroup := B.topology
    let : PolishSpace B.subgroup := B.polish
    let : PseudoMetricSpace B.subgroup := pseudoMetrizableSpacePseudoMetric _
    exact hD.to_pi_succ (by norm_num)
  have hEq := soleckiStage_succ_eq_of_relative_isPi_three N limit hPi
  have hRank := soleckiRank_eq_succ_of_stage_eq_of_stage_ne N limit hEq hNe
  have hNoSucc : ¬ ∃ b : Ordinal.{0}, limit.val = b + 1 := by
    rintro ⟨b, hb⟩
    have h := hLim.succ_lt (hb ▸ lt_add_one b)
    exact (lt_irrefl limit.val) (by simpa only [succ_eq_add_one, ← hb] using h)
  have hIndex := (soleckiSuccessor_index_of_relative_difference N limit hRank hD hNS).2 hNoSucc
  have hAmbient := soleckiSuccessor_difference_of_relative_difference N limit hRank hD hNS
  have hAdd : (1 : Ordinal.{0}) + limit.val = limit.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hRankIndex : successorRank limit.val = limit.val + 1 := by
    simp only [successorRank, hAdd]
  rw [hRankIndex] at hAmbient
  exact ⟨f, hf, hRank, hD, hNS, hIndex, hAmbient⟩

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
