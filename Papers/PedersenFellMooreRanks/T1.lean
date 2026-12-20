module
public import Papers.PedersenFellMooreRanks.Basic
public import Papers.PedersenFellMooreRanks.Helpers.ReadingProofs
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryGammaRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralDimensions
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralModels
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryGammaDimensions
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralCharacters
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralEquivalence
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralEndpoints
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralClassification
public import Papers.PedersenFellMooreRanks.Helpers.PreliminarySeparation
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralRanks
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralTopology
public import Papers.PedersenFellMooreRanks.T3
public import Papers.PedersenFellMooreRanks.T10
public import Papers.PedersenFellMooreRanks.T11
public import Papers.PedersenFellMooreRanks.T12
public import Papers.PedersenFellMooreRanks.T13
public import Papers.PedersenFellMooreRanks.Helpers.ProductFellRank
public import Papers.PedersenFellMooreRanks.Helpers.ProductPedersenLength
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationNecessary
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationSufficiency
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRankTable

/-!
# Classification and finite-product realization of rank pairs
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


-- @env: S3
-- @node: thm:classification
/-- Given [ordinals α and β belonging to the ordinal domain](hyp:hord),
[the pair is realizable as the Fell and Pedersen ranks of a second countable Moore group
exactly when, for some nonnegative integer m, α = ω · m + 1 and
ω · m + (m + 1) ≤ β < ω²; every such pair can also be realized by a finite product of
the specified realization factors](goal). -/
theorem classification (α β : Ordinal.{1}) (hord : Assumptions.classification_ordinals α β) :
    (RankPairRealizable α β ↔ AdmissibleRankPair α β) ∧
      (AdmissibleRankPair α β → RankPairRealizableByProducts α β) := by
  have hpin15 := @pin_15_holds.{0}
  have hpin18 := @pin_18_holds.{0}
  have hpin19 := @pin_19_holds.{0}
  have hpin20 := pin_20_holds
  have hpin21 := pin_21_holds
  have hpin22 : Assumptions.pin_22 := pin_22_holds
  have hpin26 (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] (hCount : SecondCountableTopology G)
      (hMoore : IsMooreGroup G) : Assumptions.pin_26 (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G hCount, mooreGroup_typeI G hMoore⟩
  have _hOrdinalReadings := hord
  refine ⟨⟨rankPairRealizable_admissible α β, ?_⟩,
    admissibleRankPair_realizableByProducts α β⟩
  intro h
  exact rankPairRealizableByProducts_forget (admissibleRankPair_realizableByProducts α β h)


end Papers.PedersenFellMooreRanks


