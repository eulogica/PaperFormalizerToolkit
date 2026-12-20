module

public import Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicStageValuation
public import Papers.DixmierSpectra260926319v2.Helpers.DependencyPrunedRecursion
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepLocality

/-!
# Rank-recursion comparison on hereditary function names

The same atomic operation works with any represented rank relation containing the actual child
dependencies. Its graph and read values agree with the selected hereditary-stage valuation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicRankRecursion

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicStageValuation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepLocality
open Papers.DixmierSpectra260926319v2.Helpers.DependencyPrunedRecursion
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)
variable {domain : M.1.Carrier} (stage : HereditaryAtomicStage M A fallback domain)

local notation "Args" => ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
local notation "Op" => atomicBooleanStepOperationFormula A.orderFormula

/-- A semantic child of a pair from a closed hereditary domain is again in its pair domain. -/
theorem hereditaryAtomicStage_child_mem (child parent : M.1.Carrier)
    (hParent : M.1.mem parent stage.pairs)
    (hChild : IsAtomicChildDependency M.1 child parent) : M.1.mem child stage.pairs := by
  have subname_mem (name subname coefficient : M.1.Carrier) (hName : M.1.mem name domain)
      (hEntry : IsNameEntry M.1 name subname coefficient) : M.1.mem subname domain := by
    obtain ⟨entry, he, hp⟩ := hEntry
    obtain ⟨actual, _, hActualPair, hActual, _⟩ := stage.hereditary.1 name hName entry he
    exact (NameRankFormula.zfcModel_kuratowskiPair_injective M hActualPair hp).1 ▸ hActual
  obtain ⟨sigma, tau, name, coefficient, hParentPair, hBranches⟩ := hChild
  obtain ⟨s, t, hs, ht, hp⟩ := (stage.pairDomain parent).mp hParent
  have hCoordinates := NameRankFormula.zfcModel_kuratowskiPair_injective M hp hParentPair
  have hSigma : M.1.mem sigma domain := hCoordinates.1 ▸ hs
  have hTau : M.1.mem tau domain := hCoordinates.2 ▸ ht
  rcases hBranches with hLeft | hOther
  · exact (stage.pairDomain child).mpr
      ⟨name, tau, subname_mem sigma name coefficient hSigma hLeft.1, hTau, hLeft.2⟩
  · rcases hOther with hRight | hMembership
    · exact (stage.pairDomain child).mpr
        ⟨name, sigma, subname_mem tau name coefficient hTau hRight.1, hSigma, hRight.2⟩
    · exact (stage.pairDomain child).mpr
        ⟨sigma, name, hSigma, subname_mem tau name coefficient hTau hMembership.1, hMembership.2⟩

/-- The actual atomic operation is unchanged by explicitly pruning a rank-predecessor graph. -/
theorem atomicRankPruned_iff_standard (ranks graph : M.1.Carrier) :
    IsDependencyPrunedRecursionSolution M stage.pairs stage.relation ranks graph Args Op ↔
      IsModelRelativeRecursionSolution M stage.pairs ranks graph Args Op := by
  constructor
  · rintro ⟨hFunction, hEquations⟩
    refine ⟨hFunction, ?_⟩
    intro node hn
    obtain ⟨rankPreds, rankPrevious, predecessors, previous, value, entry,
      hRankPreds, hRankPrevious, hPreds, hPrevious, he, hp, hOp⟩ := hEquations node hn
    have hKept (child : M.1.Carrier) (hc : IsAtomicChildDependency M.1 child node) :
        M.1.mem child predecessors := by
      have hChild := hereditaryAtomicStage_child_mem M A fallback stage child node hn hc
      exact (hPreds child).mpr ⟨hChild, (stage.childRelation child node hChild hn).mpr hc⟩
    exact ⟨rankPreds, rankPrevious, value, entry, hRankPreds, hRankPrevious, he, hp,
      (atomicStepOperation_restrict_to_dependencies M A fallback node rankPrevious
        predecessors previous value hPrevious hKept).mpr hOp⟩
  · rintro ⟨hFunction, hEquations⟩
    refine ⟨hFunction, ?_⟩
    intro node hn
    obtain ⟨rankPreds, rankPrevious, value, entry, hRankPreds, hRankPrevious, he, hp, hOp⟩ :=
      hEquations node hn
    obtain ⟨predecessors, hPreds⟩ := zfcModel_predecessorSet M stage.pairs stage.relation node
    obtain ⟨previous, hPrevious⟩ := zfcModel_restrictGraph M rankPrevious predecessors
    have hKept (child : M.1.Carrier) (hc : IsAtomicChildDependency M.1 child node) :
        M.1.mem child predecessors := by
      have hChild := hereditaryAtomicStage_child_mem M A fallback stage child node hn hc
      exact (hPreds child).mpr ⟨hChild, (stage.childRelation child node hChild hn).mpr hc⟩
    exact ⟨rankPreds, rankPrevious, predecessors, previous, value, entry,
      hRankPreds, hRankPrevious, hPreds, hPrevious, he, hp,
      (atomicStepOperation_restrict_to_dependencies M A fallback node rankPrevious
        predecessors previous value hPrevious hKept).mp hOp⟩

/-- Any rank relation extending the dependencies gives exactly the original atomic equation. -/
theorem atomicRankRecursion_iff_dependency (ranks graph : M.1.Carrier)
    (hSubrelation : ∀ x y, M.1.mem x stage.pairs → M.1.mem y stage.pairs →
      InternalRelation M.1 stage.relation x y → InternalRelation M.1 ranks x y) :
    IsModelRelativeRecursionSolution M stage.pairs ranks graph Args Op ↔
      IsModelRelativeRecursionSolution M stage.pairs stage.relation graph Args Op :=
  (atomicRankPruned_iff_standard M A fallback stage ranks graph).symm.trans
    (dependencyPrunedRecursion_iff_exact M stage.pairs stage.relation ranks graph Args Op
      hSubrelation)

/-- A broad internally well-founded rank-pair relation is available on every hereditary stage. -/
theorem hereditaryAtomicStage_hasBroadRankRecursion :
    ∃ ranks, IsNamePairRankRelationCode M.1 stage.rankGraph stage.pairs ranks ∧
      IsRelationCodeOn M.1 stage.pairs ranks ∧
      IsInternallyWellFounded M.1 stage.pairs ranks ∧
      (∀ x y, M.1.mem x stage.pairs → M.1.mem y stage.pairs →
        InternalRelation M.1 stage.relation x y → InternalRelation M.1 ranks x y) ∧
      IsModelRelativeRecursionSolution M stage.pairs ranks stage.graph Args Op := by
  obtain ⟨rankPairs, rankRelation, hRankPairs, _, hRankRelation, hRankWF⟩ :=
    zfcModel_rankPairDomain_internallyWellFounded M domain stage.rankGraph domain stage.rankGraph
      stage.ranks stage.ranks
  obtain ⟨ranks, hRanks, hOn⟩ :=
    zfcModel_namePairRankRelationCode_with_relationOn M stage.rankGraph stage.pairs
  have hWF := zfcModel_namePairRankRelation_internallyWellFounded M domain stage.rankGraph
    stage.pairs ranks rankPairs rankRelation stage.ranks stage.pairDomain hRanks
      hRankPairs hRankRelation hRankWF
  have hSubrelation (x y : M.1.Carrier) (hx : M.1.mem x stage.pairs)
      (hy : M.1.mem y stage.pairs) (hxy : InternalRelation M.1 stage.relation x y) :
      InternalRelation M.1 ranks x y :=
    zfcModel_atomicChildDependency_subrelation_namePairRank M jech_ch6_lemma6_3_definable_rank
      A.booleanNamePreorder domain stage.rankGraph stage.pairs ranks x y stage.hereditary.1
      stage.ranks stage.rankProvenance stage.pairDomain hRanks hy
      ((stage.childRelation x y hx hy).mp hxy)
  exact ⟨ranks, hRanks, hOn, hWF, hSubrelation,
    (atomicRankRecursion_iff_dependency M A fallback stage ranks stage.graph hSubrelation).mpr
      stage.solution⟩

/-- Every rank-recursion graph agrees with the selected exact hereditary-stage graph. -/
theorem atomicRankRecursion_graph_eq_stage (ranks graph : M.1.Carrier)
    (hSubrelation : ∀ x y, M.1.mem x stage.pairs → M.1.mem y stage.pairs →
      InternalRelation M.1 stage.relation x y → InternalRelation M.1 ranks x y)
    (hSolution : IsModelRelativeRecursionSolution M stage.pairs ranks graph Args Op) :
    graph = stage.graph := by
  have hExact :=
    (atomicRankRecursion_iff_dependency M A fallback stage ranks graph hSubrelation).mp hSolution
  obtain ⟨canonical, _, hUnique⟩ := jech_ch6_theorem6_11_model_relative M stage.pairs
    stage.relation Args Op stage.relationOn stage.wellFounded
      (atomicBooleanStepOperationFormula_totalFunctional_for_A M A fallback)
  exact (hUnique graph hExact).trans (hUnique stage.graph stage.solution).symm

/-- Reads from any such rank-recursion graph encode the certificate's selected Boolean pair. -/
theorem atomicRankRecursion_read_recognizes_selected (ranks graph : M.1.Carrier)
    (hSubrelation : ∀ x y, M.1.mem x stage.pairs → M.1.mem y stage.pairs →
      InternalRelation M.1 stage.relation x y → InternalRelation M.1 ranks x y)
    (hSolution : IsModelRelativeRecursionSolution M stage.pairs ranks graph Args Op)
    (sigma tau : HereditaryBooleanName M A) (output node entry : M.1.Carrier)
    (hSigma : M.1.mem sigma.1 domain) (hTau : M.1.mem tau.1 domain)
    (hPair : IsKuratowskiPair M.1 sigma.1 tau.1 node) (hNode : M.1.mem node stage.pairs)
    (hEntry : M.1.mem entry graph) (hOutput : IsKuratowskiPair M.1 node output entry) :
    IsKuratowskiPair M.1
      (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).1)
      (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).2) output := by
  have hGraphEq := atomicRankRecursion_graph_eq_stage M A fallback stage ranks graph
    hSubrelation hSolution
  apply hereditaryAtomicStage_read_recognizes_selected M A fallback stage
    sigma tau output hSigma hTau
  exact ⟨node, entry, hPair, hNode, hGraphEq ▸ hEntry, hOutput⟩

end Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicRankRecursion

end
