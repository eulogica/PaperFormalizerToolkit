module

public import Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameHierarchy
public import Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanValuation

/-!
# Atomic valuation graphs on hereditary function-name domains

The atomic recursion can be computed on a represented domain consisting entirely of hereditary
function names. Its encoded values agree with the selected valuation used by the certificate,
independently of the chosen hereditary domain and represented stage graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicStageValuation

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

/-- A represented, internally ranked atomic recursion whose entire name domain is hereditary. -/
structure HereditaryAtomicStage (domain : M.1.Carrier) where
  hereditary : IsHereditaryNameDomain M A domain
  rankGraph : M.1.Carrier
  ranks : IsInternalNameRankGraph M.1 domain rankGraph
  rankProvenance : IsJechDefinableRankGraphOn M jech_ch6_lemma6_3_definable_rank domain rankGraph
  pairs : M.1.Carrier
  relation : M.1.Carrier
  graph : M.1.Carrier
  pairDomain : ∀ pair, M.1.mem pair pairs ↔
    ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
      IsKuratowskiPair M.1 left right pair
  childRelation : IsAtomicChildDependencyRelationCode M.1 pairs relation
  relationOn : IsRelationCodeOn M.1 pairs relation
  wellFounded : IsInternallyWellFounded M.1 pairs relation
  solution : IsModelRelativeRecursionSolution M pairs relation graph
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback]
    (atomicBooleanStepOperationFormula A.orderFormula)

/-- Reading the output code at a pair-node in a hereditary stage graph. -/
def HereditaryAtomicStage.Reads {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain) (sigma tau output : M.1.Carrier) : Prop :=
  ∃ node entry, IsKuratowskiPair M.1 sigma tau node ∧ M.1.mem node stage.pairs ∧
    M.1.mem entry stage.graph ∧ IsKuratowskiPair M.1 node output entry

/-- Jech's named set-stage recursion applies within any supplied hereditary domain containing
the two input names. The rank and recursion premises remain separately named. -/
theorem zfcModel_hereditaryAtomicStage (domain sigma tau : M.1.Carrier)
    (hDomain : IsHereditaryNameDomain M A domain)
    (hSigma : M.1.mem sigma domain) (hTau : M.1.mem tau domain) :
    Nonempty (HereditaryAtomicStage M A fallback domain) := by
  obtain ⟨ranks, pairs, relation, _, hRanks, hRankProvenance, hPairs, hRelation, hOn, hWF,
    _, _, graph, hSolution, _⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_on_closure M A fallback
      A.booleanNamePreorder domain sigma tau hDomain.1 hSigma hTau
  exact ⟨⟨hDomain, ranks, hRanks, hRankProvenance, pairs, relation, graph,
    hPairs, hRelation, hOn, hWF, hSolution⟩⟩

/-- A stage graph has an output at every pair of names in its represented domain. -/
theorem hereditaryAtomicStage_read_total {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain) (sigma tau : M.1.Carrier)
    (hSigma : M.1.mem sigma domain) (hTau : M.1.mem tau domain) :
    ∃ output, stage.Reads M A fallback sigma tau output := by
  obtain ⟨node, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M sigma tau
  have hNode := (stage.pairDomain node).mpr ⟨sigma, tau, hSigma, hTau, hPair⟩
  obtain ⟨output, entry, he, hp⟩ := stage.solution.1.2.1 node hNode
  exact ⟨output, node, entry, hPair, hNode, he, hp⟩

/-- A read on a hereditary stage is also a read in the existing exact set-stage interface. -/
theorem hereditaryAtomicStage_read_isStageValue {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain) (sigma tau output : M.1.Carrier)
    (hSigma : M.1.mem sigma domain) (hTau : M.1.mem tau domain)
    (hRead : stage.Reads M A fallback sigma tau output) :
    IsAtomicBooleanStageValueCode M A fallback A.booleanNamePreorder sigma tau output := by
  obtain ⟨node, entry, hp, hn, he, hv⟩ := hRead
  exact ⟨domain, stage.pairs, stage.relation, stage.graph, node, entry,
    stage.hereditary.1, hSigma, hTau, stage.pairDomain, stage.childRelation,
    stage.relationOn, stage.wellFounded, stage.solution, hp, hn, he, hv⟩

/-- Any hereditary stage reads exactly the encoded Boolean coordinates of the selected value. -/
theorem hereditaryAtomicStage_read_recognizes_selected {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain)
    (sigma tau : HereditaryBooleanName M A) (output : M.1.Carrier)
    (hSigma : M.1.mem sigma.1 domain) (hTau : M.1.mem tau.1 domain)
    (hRead : stage.Reads M A fallback sigma.1 tau.1 output) :
    IsKuratowskiPair M.1
      (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).1)
      (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
        (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).2) output := by
  have hValue := hereditaryAtomicStage_read_isStageValue M A fallback stage sigma.1 tau.1 output
    hSigma hTau hRead
  have hSelected := atomicBooleanStageValueCodeOfNames_spec M A fallback A.booleanNamePreorder
    (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)
  have hCodeEq := atomicBooleanStageValueCode_unique M A fallback A.booleanNamePreorder
    sigma.1 tau.1 output _ hValue hSelected
  exact hCodeEq.symm ▸ atomicBooleanValuationOfNames_spec M A fallback A.booleanNamePreorder
    (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)

/-- Different hereditary stages give the same output code on a common pair of names. -/
theorem hereditaryAtomicStage_reads_agree {leftDomain rightDomain : M.1.Carrier}
    (left : HereditaryAtomicStage M A fallback leftDomain)
    (right : HereditaryAtomicStage M A fallback rightDomain)
    (sigma tau leftOutput rightOutput : M.1.Carrier)
    (hSigmaLeft : M.1.mem sigma leftDomain) (hTauLeft : M.1.mem tau leftDomain)
    (hSigmaRight : M.1.mem sigma rightDomain) (hTauRight : M.1.mem tau rightDomain)
    (hLeft : left.Reads M A fallback sigma tau leftOutput)
    (hRight : right.Reads M A fallback sigma tau rightOutput) : leftOutput = rightOutput :=
  atomicBooleanStageValueCode_unique M A fallback A.booleanNamePreorder sigma tau
    leftOutput rightOutput
    (hereditaryAtomicStage_read_isStageValue M A fallback left sigma tau leftOutput
      hSigmaLeft hTauLeft hLeft)
    (hereditaryAtomicStage_read_isStageValue M A fallback right sigma tau rightOutput
      hSigmaRight hTauRight hRight)

/-- Every hereditary pair has a represented hereditary domain and its atomic recursion graph. -/
theorem hereditaryPair_hasAtomicStage (sigma tau : HereditaryBooleanName M A) :
    ∃ domain, ∃ _stage : HereditaryAtomicStage M A fallback domain,
      M.1.mem sigma.1 domain ∧ M.1.mem tau.1 domain := by
  obtain ⟨domain, hSigma, hTau, hDomain⟩ := zfcModel_commonHereditaryNameDomain M A sigma tau
  obtain ⟨stage⟩ := zfcModel_hereditaryAtomicStage M A fallback domain sigma.1 tau.1
    hDomain hSigma hTau
  exact ⟨domain, stage, hSigma, hTau⟩

/-- Every name admitted by a hereditary stage lies in the conventionally indexed source class. -/
theorem hereditaryAtomicStage_member_isConventional {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain) (name : M.1.Carrier)
    (hName : M.1.mem name domain) :
    ConventionalBooleanNameCarrier.IsConventionalHierarchyNameCode M A name :=
  (ConventionalBooleanNameCarrier.conventionalName_iff_hereditaryName M A name).mpr
    (hereditaryNameDomain_member M A stage.hereditary hName)

/-- Encoded coordinates read from any hereditary stage decode to the selected Boolean pair. -/
theorem hereditaryAtomicStage_read_decodes_selected {domain : M.1.Carrier}
    (stage : HereditaryAtomicStage M A fallback domain)
    (sigma tau : HereditaryBooleanName M A) (output : M.1.Carrier) (values : B × B)
    (hSigma : M.1.mem sigma.1 domain) (hTau : M.1.mem tau.1 domain)
    (hRead : stage.Reads M A fallback sigma.1 tau.1 output)
    (hEncoded : IsKuratowskiPair M.1 (A.encode values.1) (A.encode values.2) output) :
    values = atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
      (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau) := by
  have hSelected := hereditaryAtomicStage_read_recognizes_selected M A fallback stage
    sigma tau output hSigma hTau hRead
  have hCoordinates := NameRankFormula.zfcModel_kuratowskiPair_injective M hEncoded hSelected
  exact Prod.ext (A.encode_injective hCoordinates.1) (A.encode_injective hCoordinates.2)

/-- Every hereditary input pair has a represented stage read with the selected coordinates. -/
theorem hereditaryPair_hasSelectedAtomicRead (sigma tau : HereditaryBooleanName M A) :
    ∃ domain, ∃ stage : HereditaryAtomicStage M A fallback domain, ∃ output,
      stage.Reads M A fallback sigma.1 tau.1 output ∧
      IsKuratowskiPair M.1
        (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
          (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).1)
        (A.encode (atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder
          (hereditaryToInternalName M A sigma) (hereditaryToInternalName M A tau)).2) output := by
  obtain ⟨domain, stage, hSigma, hTau⟩ := hereditaryPair_hasAtomicStage M A fallback sigma tau
  obtain ⟨output, hRead⟩ :=
    hereditaryAtomicStage_read_total M A fallback stage sigma.1 tau.1 hSigma hTau
  exact ⟨domain, stage, output, hRead,
    hereditaryAtomicStage_read_recognizes_selected M A fallback stage
      sigma tau output hSigma hTau hRead⟩

end Papers.DixmierSpectra260926319v2.Helpers.HereditaryAtomicStageValuation

end
