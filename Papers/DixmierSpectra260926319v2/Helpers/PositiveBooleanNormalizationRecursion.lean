module

public import Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationStep

/-!
# Internal normalization to positive Boolean names

Recursion along the exact subname relation iterates normalization with zero entries omitted.
The represented output range is closed under subnames and all its coefficients are positive.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationRecursion

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationStep
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

theorem zfcModel_positiveNormalization_recursion (domain : M.1.Carrier)
    (hClosure : IsForcingNameClosure A.booleanNamePreorder domain) :
    ∃ relation, IsSubnameRelationCode M domain relation ∧ IsRelationCodeOn M.1 domain relation ∧
      IsInternallyWellFounded M.1 domain relation ∧
      ∃! graph, IsModelRelativeRecursionSolution M domain relation graph
        ![A.carrierCode, A.encode ⊥]
        (positiveNormalizationStepOperation A.orderFormula) := by
  let J := jech_ch6_lemma6_3_definable_rank
  obtain ⟨ranks, hRanks, hJech⟩ := NameRankFormula.zfcModel_definableRankGraphOn M J domain
  obtain ⟨relation, hRelation, hOn⟩ := zfcModel_subnameRelationCode M domain
  have hWF := subnameRelation_internallyWellFounded M A J domain ranks relation
    hClosure hRanks hJech hRelation
  exact ⟨relation, hRelation, hOn, hWF,
    jech_ch6_theorem6_11_model_relative M domain relation ![A.carrierCode, A.encode ⊥]
      (positiveNormalizationStepOperation A.orderFormula) hOn hWF
        (positiveNormalizationStepOperation_totalFunctional M A)⟩

theorem positiveNormalizationGraph_value_step
    (domain relation graph node output entry : M.1.Carrier)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph
      ![A.carrierCode, A.encode ⊥] (positiveNormalizationStepOperation A.orderFormula))
    (hNode : M.1.mem node domain) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 node output entry) :
    ∃ preds restricted, (∀ y, M.1.mem y preds ↔
      M.1.mem y domain ∧ InternalRelation M.1 relation y node) ∧
      IsGraphRestriction M.1 graph preds restricted ∧
        IsPositiveNormalizationStep M A restricted node output := by
  obtain ⟨preds, restricted, value, stepEntry, hPreds, hRestriction, hStepEntry, hStepPair, hOp⟩ :=
    hSolution.2 node hNode
  have hValue := hSolution.1.2.2 node value output stepEntry entry hStepEntry hEntry hStepPair hPair
  subst value
  exact ⟨preds, restricted, hPreds, hRestriction,
    (positiveNormalizationStepOperation_realizes M A restricted node output).mp hOp⟩

/-- The normalization graph's range is closed under subnames with positive coefficients. -/
theorem positiveNormalizationGraphRange_closed (domain relation graph range : M.1.Carrier)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph
      ![A.carrierCode, A.encode ⊥] (positiveNormalizationStepOperation A.orderFormula))
    (hRange : ∀ y, M.1.mem y range ↔ ∃ x, M.1.mem x domain ∧ HasInternalNameRank M.1 graph x y) :
    IsForcingNameClosure A.forcingPreorder range ∧
      ∀ output, M.1.mem output range →
        MCompleteBooleanAlgebra.IsBooleanNameFunctionCode A output := by
  have hStepFor (output : M.1.Carrier) (hOutput : M.1.mem output range) :
      ∃ node preds restricted, M.1.mem node domain ∧
        (∀ y, M.1.mem y preds ↔ M.1.mem y domain ∧ InternalRelation M.1 relation y node) ∧
        IsGraphRestriction M.1 graph preds restricted ∧
        IsPositiveNormalizationStep M A restricted node output := by
    obtain ⟨node, hNode, entry, hEntry, hPair⟩ := (hRange output).mp hOutput
    obtain ⟨preds, restricted, hPreds, hRestriction, hStep⟩ :=
      positiveNormalizationGraph_value_step M A domain relation graph node output entry
        hSolution hNode hEntry hPair
    exact ⟨node, preds, restricted, hNode, hPreds, hRestriction, hStep⟩
  constructor
  · intro output hOutput entry hEntry
    obtain ⟨node, preds, restricted, _, hPreds, hRestriction, hStep⟩ := hStepFor output hOutput
    obtain ⟨child, ⟨b, old, oldEntry, lookup, _, _, hLookup, hLookupPair⟩, hNonzero, hPair⟩ :=
      (hStep entry).mp hEntry
    obtain ⟨hLookupGraph, old', child', hLookupPair', hOldPred⟩ := (hRestriction lookup).mp hLookup
    obtain ⟨rfl, rfl⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hLookupPair hLookupPair'
    refine ⟨child, A.encode (normalizedCoefficient M A restricted node child), hPair, ?_, ?_⟩
    · exact (hRange child).mpr ⟨old, ((hPreds old).mp hOldPred).1,
        lookup, hLookupGraph, hLookupPair⟩
    · exact (A.positiveCarrierCode_mem_iff _).mpr ⟨_, rfl, hNonzero⟩
  · intro output hOutput
    obtain ⟨_, _, _, _, _, _, hStep⟩ := hStepFor output hOutput
    exact positiveNormalizationStep_isFunction M A hStep

theorem positiveNormalizationGraphRange_isHereditary (domain relation graph range : M.1.Carrier)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph
      ![A.carrierCode, A.encode ⊥] (positiveNormalizationStepOperation A.orderFormula))
    (hRange : ∀ y, M.1.mem y range ↔ ∃ x, M.1.mem x domain ∧ HasInternalNameRank M.1 graph x y) :
    IsHereditaryNameDomain M A range := by
  obtain ⟨hClosure, hFunction⟩ := positiveNormalizationGraphRange_closed M A
    domain relation graph range hSolution hRange
  refine ⟨?_, hFunction⟩
  intro name hName entry hEntry
  obtain ⟨child, c, hPair, hChild, hc⟩ := hClosure name hName entry hEntry
  exact ⟨child, c, hPair, hChild, positiveConditions_subset_full M A c hc⟩

/-- Every full Boolean name has a represented recursive output in the positive-name carrier. -/
theorem zfcModel_internalName_positiveNormalizationGraph
    (name : InternalName A.booleanNamePreorder) :
    ∃ domain relation graph output entry, M.1.mem name.1 domain ∧
      IsForcingNameClosure A.booleanNamePreorder domain ∧ IsSubnameRelationCode M domain relation ∧
      IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode, A.encode ⊥]
        (positiveNormalizationStepOperation A.orderFormula) ∧
      M.1.mem entry graph ∧ IsKuratowskiPair M.1 name.1 output entry ∧
        IsInternalName A.forcingPreorder output := by
  obtain ⟨domain, hName, hClosure⟩ := name.2
  obtain ⟨relation, hRelation, _, _, graph, hSolution, _⟩ :=
    zfcModel_positiveNormalization_recursion M A domain hClosure
  obtain ⟨range, hRange⟩ := zfcModel_functionGraphRange M domain graph hSolution.1
  obtain ⟨output, entry, hEntry, hPair⟩ := hSolution.1.2.1 name.1 hName
  exact ⟨domain, relation, graph, output, entry, hName, hClosure, hRelation, hSolution,
    hEntry, hPair, range, (hRange output).mpr ⟨name.1, hName, entry, hEntry, hPair⟩,
      (positiveNormalizationGraphRange_closed M A domain relation graph range hSolution hRange).1⟩

end Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationRecursion

end
