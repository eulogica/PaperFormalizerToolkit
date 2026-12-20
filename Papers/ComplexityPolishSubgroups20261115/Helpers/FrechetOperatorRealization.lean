module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexityFrechetable
public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.DeltaRealizationPartition

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels SequenceGroups
  FractionalOrdinal BidualImages
open scoped Ordinal

/-- The least Borel index of the proper range of a continuous linear operator
between separable real Fréchet spaces. The realization also gives injectivity. -/
def FrechetOperatorIndexRealization (ξ : FractionalOrdinal) : Prop :=
  ∃ F : SeparableFrechetSpace.{0},
    @FrechetIndexRealization F.Carrier F.instAddCommGroup F.instModule F.instTopologicalSpace ξ

private def bundleFrechet (F : Type) [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] [SeparableSpace F] : SeparableFrechetSpace.{0} where
  Carrier := F
  topology_eq_uniform := rfl

private theorem frechetOperatorIndexRealization_of_sequence (ξ : FractionalOrdinal)
    (hξ : ξ ∈ realizationIndexZ) : FrechetOperatorIndexRealization ξ := by
  let : BanachTree.FrechetSpace ℝ := realBanachFrechet ℝ
  let : BanachTree.FrechetSpace (PNat → ℝ) :=
    { toIsUniformAddGroup := inferInstance
      toContinuousSMul := inferInstance
      toCompleteSpace := inferInstance
      toMetrizableSpace := inferInstance
      toLocallyConvexSpace := inferInstance }
  let : MeasurableSpace (PNat → ℝ) := borel (PNat → ℝ)
  let : BorelSpace (PNat → ℝ) := ⟨rfl⟩
  obtain ⟨Y, hY, hModel, hBorel, hIndex⟩ := theorem_complexity_frechetable ℝ ξ hξ
  obtain ⟨E, f, hInj, hRange, _⟩ := hModel
  refine ⟨bundleFrechet (PNat → ℝ), ?_⟩
  change FrechetIndexRealization (PNat → ℝ) ξ
  refine ⟨E, f, hInj, ?_, ?_⟩
  · rw [hRange]
    intro h
    exact hY (SetLike.coe_injective (h.trans Submodule.top_coe.symm))
  · rw [hRange]
    exact ⟨hBorel, hIndex⟩

private theorem frechetOperatorIndexRealization_nextLower (a : CountableOrdinal) :
    FrechetOperatorIndexRealization (nextLower a) := by
  obtain ⟨b, m, hb, ha⟩ := a.exists_limitBase_add_nat
  have hEq : additiveRangePredecessor b m = a := Subtype.ext ha.symm
  let : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  let : BanachTree.FrechetSpace RealSequenceHilbert := realBanachFrechet RealSequenceHilbert
  let : MeasurableSpace RealSequenceHilbert := borel RealSequenceHilbert
  let : BorelSpace RealSequenceHilbert := ⟨rfl⟩
  obtain ⟨W, hBorel, hIndex, _, _⟩ := thm_additive_ranges b hb (m + 1)
  let : NormedAddCommGroup W.Domain := W.instNormedAddCommGroup
  let : NormedSpace ℝ W.Domain := W.instNormedSpace
  let : CompleteSpace W.Domain := W.instCompleteSpace
  let : SeparableSpace (StrongBidual W.Domain) := W.separable_bidual
  let : SeparableSpace W.Domain := separableSpace_of_separable_bidual W.Domain
  let : BanachTree.FrechetSpace W.Domain := realBanachFrechet W.Domain
  have hProper : range W.operator ≠ univ := by
    intro h
    apply W.range_not_pi
    rw [h]
    simpa only [IsPi, compl_univ, successorRank] using
      (IsSigma.empty_of_pos (X := RealSequenceHilbert)
        (successorRank_pos (additiveRangePredecessor b (m + 1)).val))
  refine ⟨bundleFrechet RealSequenceHilbert, ?_⟩
  change FrechetIndexRealization RealSequenceHilbert (nextLower a)
  refine ⟨bundleFrechet W.Domain, W.operator, W.injective, hProper, ⟨hBorel, ?_⟩⟩
  exact hIndex.trans (congrArg nextLower hEq)

/-- The sequence models and the additive Hilbert ranges together realize the
entire effective fractional index set by nonsurjective injections. -/
theorem frechetOperatorIndexRealization_of_isDeltaIndex (ξ : FractionalOrdinal)
    (hξ : IsDeltaIndex ξ) : FrechetOperatorIndexRealization ξ := by
  rcases (isDeltaIndex_iff_realizationIndexZ_or_nextLower ξ).mp hξ with h | ⟨a, rfl⟩
  · exact frechetOperatorIndexRealization_of_sequence ξ h
  · exact frechetOperatorIndexRealization_nextLower a

end Papers.ComplexityPolishSubgroups20261115
