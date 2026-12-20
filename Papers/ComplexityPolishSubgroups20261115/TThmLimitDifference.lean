module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceAssemblyClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceHilbertTarget

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity Order
open BidualImages LimitDifference
open scoped ENNReal Ordinal

noncomputable section

local instance limitDifferenceTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance limitDifferenceHilbertSep : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance limitDifferenceHilbertPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance limitDifferenceHilbertMeasurable : MeasurableSpace RealSequenceHilbert :=
  borel RealSequenceHilbert
local instance limitDifferenceHilbertBorel : BorelSpace RealSequenceHilbert := ⟨rfl⟩

/-- The actual separable real Banach domain and compact injection into real ℓ₂. -/
structure LimitDifferenceHilbertRangeWitness where
  Domain : Type
  [normedAddCommGroup : NormedAddCommGroup Domain]
  [normedSpace : NormedSpace ℝ Domain]
  [completeSpace : CompleteSpace Domain]
  [separableSpace : SeparableSpace Domain]
  operator : Domain →L[ℝ] RealSequenceHilbert
  injective : Function.Injective operator
  compact : IsCompactOperator operator

attribute [local instance] LimitDifferenceHilbertRangeWitness.normedAddCommGroup
  LimitDifferenceHilbertRangeWitness.normedSpace LimitDifferenceHilbertRangeWitness.completeSpace
  LimitDifferenceHilbertRangeWitness.separableSpace
  AdditiveHilbertRangeWitness.instNormedAddCommGroup AdditiveHilbertRangeWitness.instNormedSpace
  AdditiveHilbertRangeWitness.instCompleteSpace

/-- The transported Banach range with its intrinsic Polish topology. -/
def LimitDifferenceHilbertRangeWitness.polishRange (W : LimitDifferenceHilbertRangeWitness) :
    PolishSubgroup (Multiplicative RealSequenceHilbert) :=
  operatorPolishRange W.operator W.injective

/-- Theorem 13.1 for the literal real sequence Hilbert space. -/
-- @node: thm:thm-limit-difference
theorem thm_limit_difference (limit : CountableOrdinal) (hLim : IsSuccLimit limit.val) :
    ∃ W : LimitDifferenceHilbertRangeWitness,
      ∃ hBorel : MeasurableSet (range W.operator),
        soleckiRank W.polishRange = limit.val + 1 ∧
        sourceInStageDifferencePi W.polishRange limit 2 ∧
        ¬ sourceInStageSigma W.polishRange limit 2 ∧
        borelIndex RealSequenceHilbert (range W.operator) hBorel = upper limit ∧
        IsDifferencePi RealSequenceHilbert (limit.val + 1) (range W.operator) ∧
        ¬ IsDifferencePi RealSequenceHilbert (limit.val + 1) (range W.operator)ᶜ := by
  let A := cofinalAssembly limit hLim
  let : PolishSpace (Multiplicative A.Ambient) := inferInstanceAs (PolishSpace A.Ambient)
  obtain ⟨f, hf, hRank, hDiff, hNonSigma, _, _, _⟩ := A.exists_exact_hyperplane_classification hLim
  let T := A.hyperplaneOperator f hf
  let : CompleteSpace (limitHyperplaneSeriesFunctional f hf).ker :=
    (limitHyperplaneSeriesFunctional f hf).isClosed_ker.completeSpace_coe
  have hT := A.hyperplaneOperator_injective f hf
  let e := A.hilbertTargetLinearIsometryEquiv
  let U := isometricTargetOperator e T
  have hU := injective_isometricTargetOperator e T hT
  let W : LimitDifferenceHilbertRangeWitness :=
    ⟨_, U, hU, isCompactOperator_isometricTargetOperator e T (A.hyperplaneOperator_compact f hf)⟩
  obtain ⟨hRankEq, hDiffIff, hSigmaIff⟩ :=
    operatorPolishRange_isometricTarget_rank_classes e T hT limit 2
  have hRank' : soleckiRank W.polishRange = limit.val + 1 := hRankEq.trans hRank
  have hDiff' : sourceInStageDifferencePi W.polishRange limit 2 := hDiffIff.mpr hDiff
  have hNonSigma' : ¬ sourceInStageSigma W.polishRange limit 2 := fun h ↦ hNonSigma (hSigmaIff.mp h)
  have hNoSucc : ¬ ∃ b : Ordinal.{0}, limit.val = b + 1 := by
    rintro ⟨b, hb⟩
    have h := hLim.succ_lt (hb ▸ lt_add_one b)
    exact (lt_irrefl limit.val) (by simpa only [succ_eq_add_one, ← hb] using h)
  have hIndex := (soleckiSuccessor_index_of_relative_difference W.polishRange limit
    hRank' hDiff' hNonSigma').2 hNoSucc
  have hAmbient :=
    soleckiSuccessor_difference_of_relative_difference W.polishRange limit hRank' hDiff' hNonSigma'
  have hAdd : (1 : Ordinal.{0}) + limit.val = limit.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
  have hRankIndex : successorRank limit.val = limit.val + 1 := by
    simp only [successorRank, hAdd]
  rw [hRankIndex] at hAmbient
  exact ⟨W, W.polishRange.borel_carrier, hRank', hDiff', hNonSigma', hIndex, hAmbient⟩

end

end Papers.ComplexityPolishSubgroups20261115
