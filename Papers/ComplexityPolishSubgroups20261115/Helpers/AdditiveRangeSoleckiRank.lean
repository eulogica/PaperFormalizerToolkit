module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorExactClassification
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- An exact ambient additive class gives the successor Solecki rank and the
relative second additive class on the actual preceding stage. -/
theorem soleckiRank_and_relative_sigmaTwo_of_exact_additive (H : PolishSubgroup G)
    (η : CountableOrdinal)
    (hSigma : IsSigma G (1 + η.val + 1) (H.subgroup : Set G))
    (hNotPi : ¬ IsPi G (1 + η.val + 1) (H.subgroup : Set G)) :
    soleckiRank H = η.val + 1 ∧
      let S := soleckiStage H η
      @IsSigma S.subgroup S.topology 2 {x : S.subgroup | (x : G) ∈ H.subgroup} := by
  have hRel : let S := soleckiStage H η
      @IsSigma S.subgroup S.topology 2 {x : S.subgroup | (x : G) ∈ H.subgroup} :=
    sourceInStageSigma_two_of_ambient H η hSigma
  have hPiThree : let S := soleckiStage H η
      @IsPi S.subgroup S.topology 3 {x : S.subgroup | (x : G) ∈ H.subgroup} := by
    let S := soleckiStage H η
    let : TopologicalSpace S.subgroup := S.topology
    change IsPi S.subgroup 3 {x : S.subgroup | (x : G) ∈ H.subgroup}
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
      IsSigma.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num) hRel
  have hPrev : soleckiStage H η ≠ H := by
    intro hEq
    have hPi := (theorem_characterize_solecki H η).2.1.2
    rw [hEq] at hPi
    exact hNotPi hPi
  exact ⟨soleckiRank_eq_succ_of_stage_eq_of_stage_ne H η
    (soleckiStage_succ_eq_of_relative_isPi_three H η hPiThree) hPrev, hRel⟩

end Papers.ComplexityPolishSubgroups20261115
