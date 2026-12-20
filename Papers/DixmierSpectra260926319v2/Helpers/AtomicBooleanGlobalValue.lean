module

public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation

/-!
# External stage values for atomic Boolean recursion

The checked set-stage recursions give a unique encoded value for each pair of internal names.
Decoding yields an external valuation in `B × B`, with least and greatest bounds for the terms
in the atomic membership and equality clauses.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStepFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanDependencyRelation
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula

universe v

/-- An encoded atomic value pair is obtained from a model-relative recursion graph on some
set-sized closed name domain. This is an external stage-value predicate: it does not assert that
there is one model-coded graph for the proper class of all name pairs. -/
def IsAtomicBooleanStageValueCode (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau valueCode : M.1.Carrier) : Prop :=
  ∃ domain namePairs childRelation graph node entry,
    IsForcingNameClosure P domain ∧
    M.1.mem sigma domain ∧
    M.1.mem tau domain ∧
    (∀ pair, M.1.mem pair namePairs ↔
      ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
        IsKuratowskiPair M.1 left right pair) ∧
    IsAtomicChildDependencyRelationCode M.1 namePairs childRelation ∧
    IsRelationCodeOn M.1 namePairs childRelation ∧
    IsInternallyWellFounded M.1 namePairs childRelation ∧
    IsModelRelativeRecursionSolution M namePairs childRelation graph
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula) ∧
    IsKuratowskiPair M.1 sigma tau node ∧
    M.1.mem node namePairs ∧
    M.1.mem entry graph ∧
    IsKuratowskiPair M.1 node valueCode entry

/-- Two carrier codes for the Cartesian square of the same name domain are equal by ZFC
extensionality. This removes dependence on which Separation witness produced the pair domain. -/
theorem atomicDependency_pairDomains_unique
    (M : ZFCModel) (domain pairs₁ pairs₂ : M.1.Carrier)
    (hPairs₁ : ∀ pair, M.1.mem pair pairs₁ ↔
      ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
        IsKuratowskiPair M.1 left right pair)
    (hPairs₂ : ∀ pair, M.1.mem pair pairs₂ ↔
      ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
        IsKuratowskiPair M.1 left right pair) :
    pairs₁ = pairs₂ := by
  apply M.2.extensionality pairs₁ pairs₂
  intro pair
  rw [hPairs₁ pair, hPairs₂ pair]

/-- Separation codes of the exact child dependency on the same pair domain are equal. Relation
codes are compared as sets of Kuratowski pairs, not merely as equivalent edge predicates. -/
theorem atomicDependency_relationCodes_unique
    (M : ZFCModel) (pairDomain relation₁ relation₂ : M.1.Carrier)
    (hCode₁ : IsAtomicChildDependencyRelationCode M.1 pairDomain relation₁)
    (hOn₁ : IsRelationCodeOn M.1 pairDomain relation₁)
    (hCode₂ : IsAtomicChildDependencyRelationCode M.1 pairDomain relation₂)
    (hOn₂ : IsRelationCodeOn M.1 pairDomain relation₂) :
    relation₁ = relation₂ := by
  apply M.2.extensionality relation₁ relation₂
  intro entry
  constructor
  · intro hEntry
    obtain ⟨source, target, hSource, hTarget, hPair⟩ := hOn₁ entry hEntry
    have hDependency := (hCode₁ source target hSource hTarget).mp
      ⟨entry, hEntry, hPair⟩
    obtain ⟨otherEntry, hOtherEntry, hOtherPair⟩ :=
      (hCode₂ source target hSource hTarget).mpr hDependency
    have hEntryEq :=
      NameRankFormula.zfcModel_kuratowskiPair_unique M hOtherPair hPair
    subst otherEntry
    exact hOtherEntry
  · intro hEntry
    obtain ⟨source, target, hSource, hTarget, hPair⟩ := hOn₂ entry hEntry
    have hDependency := (hCode₂ source target hSource hTarget).mp
      ⟨entry, hEntry, hPair⟩
    obtain ⟨otherEntry, hOtherEntry, hOtherPair⟩ :=
      (hCode₁ source target hSource hTarget).mpr hDependency
    have hEntryEq :=
      NameRankFormula.zfcModel_kuratowskiPair_unique M hOtherPair hPair
    subst otherEntry
    exact hOtherEntry

/-- Every pair of internally named objects has a set-stage recursion value code. The two named
Jech results are used only through the checked stage theorem; no global class graph is assumed. -/
theorem atomicBooleanStageValueCode_exists
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau : M.1.Carrier)
    (hSigma : IsInternalName P sigma) (hTau : IsInternalName P tau) :
    ∃ valueCode, IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode := by
  obtain ⟨domain, rankGraph, namePairs, childRelation, node,
      hSigmaMember, hTauMember, hClosure, _hRankGraph, _hRankProvenance, hNamePairs,
      hChildRelation, hChildRelationOn, hChildWellFounded, hNodePair, hNodeMember,
      hRecursion⟩ :=
    zfcModel_atomicBooleanStep_exactSetStage_recursion_for_pair
      M A defaultOutputPair P sigma tau hSigma hTau
  obtain ⟨graph, hSolution, _hUnique⟩ := hRecursion
  obtain ⟨valueCode, entry, hEntry, hValuePair⟩ :=
    hSolution.1.2.1 node hNodeMember
  refine ⟨valueCode, domain, namePairs, childRelation, graph, node, entry, ?_⟩
  exact ⟨hClosure, hSigmaMember, hTauMember, hNamePairs, hChildRelation,
    hChildRelationOn, hChildWellFounded, hSolution, hNodePair, hNodeMember,
    hEntry, hValuePair⟩

/-- The encoded value at a fixed pair of internally named objects is independent of the chosen
closed stage and of the set codes used for its pair domain and exact dependency relation. -/
theorem atomicBooleanStageValueCode_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau valueCode₁ valueCode₂ : M.1.Carrier)
    (h₁ : IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode₁)
    (h₂ : IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode₂) :
    valueCode₁ = valueCode₂ := by
  rcases h₁ with ⟨smallDomain, smallPairs, smallRelation, smallGraph, smallNode, smallEntry,
    hSmallClosure, hSigmaSmall, hTauSmall, hSmallPairs, hSmallCode, hSmallRelationOn,
    hSmallWellFounded, hSmallSolution, hSmallNodePair, hSmallNodeMember, hSmallEntry,
    hSmallValuePair⟩
  rcases h₂ with ⟨bigDomain, bigPairs, bigRelation, bigGraph, bigNode, bigEntry,
    hBigClosure, hSigmaBig, hTauBig, hBigPairs, hBigCode, hBigRelationOn,
    hBigWellFounded, hBigSolution, hBigNodePair, hBigNodeMember, hBigEntry,
    hBigValuePair⟩
  obtain ⟨unionDomain, unionPairs, unionRelation, unionGraph,
      commonSmallPairs, commonSmallRelation, commonSmallGraph,
      commonBigPairs, commonBigRelation, commonBigGraph,
      hUnionDomain, hUnionClosure, hUnionPairs, hUnionCode, hUnionRelationOn,
      hUnionWellFounded, hCommonSmallPairs, hCommonSmallCode, hCommonSmallRelationOn,
      hCommonSmallWellFounded, hCommonBigPairs, hCommonBigCode,
      hCommonBigRelationOn, hCommonBigWellFounded, hUnionSolution,
      hCommonSmallSolution, hCommonBigSolution, hCommonSmallRestriction,
      hCommonBigRestriction, hCommonSmallUnique, hCommonBigUnique⟩ :=
    zfcModel_atomicBooleanStep_twoClosedStages_coherent M A defaultOutputPair P
      smallDomain bigDomain sigma tau hSmallClosure hBigClosure
      hSigmaSmall hTauSmall hSigmaBig hTauBig
  have hSmallPairsEq : smallPairs = commonSmallPairs :=
    atomicDependency_pairDomains_unique M smallDomain smallPairs commonSmallPairs
      hSmallPairs hCommonSmallPairs
  subst commonSmallPairs
  have hSmallRelationEq : smallRelation = commonSmallRelation :=
    atomicDependency_relationCodes_unique M smallPairs smallRelation commonSmallRelation
      hSmallCode hSmallRelationOn hCommonSmallCode hCommonSmallRelationOn
  subst commonSmallRelation
  have hBigPairsEq : bigPairs = commonBigPairs :=
    atomicDependency_pairDomains_unique M bigDomain bigPairs commonBigPairs
      hBigPairs hCommonBigPairs
  subst commonBigPairs
  have hBigRelationEq : bigRelation = commonBigRelation :=
    atomicDependency_relationCodes_unique M bigPairs bigRelation commonBigRelation
      hBigCode hBigRelationOn hCommonBigCode hCommonBigRelationOn
  subst commonBigRelation
  have hSmallGraphEq : commonSmallGraph = smallGraph :=
    hCommonSmallUnique smallGraph hSmallSolution
  have hBigGraphEq : commonBigGraph = bigGraph :=
    hCommonBigUnique bigGraph hBigSolution
  have hSmallEntry' : M.1.mem smallEntry commonSmallGraph := by
    simpa [hSmallGraphEq] using hSmallEntry
  have hBigEntry' : M.1.mem bigEntry commonBigGraph := by
    simpa [hBigGraphEq] using hBigEntry
  have hNodeEq : smallNode = bigNode :=
    NameRankFormula.zfcModel_kuratowskiPair_unique M hSmallNodePair hBigNodePair
  subst bigNode
  exact atomicBooleanStep_graphRestrictions_value_agree M unionPairs unionRelation unionGraph
    smallPairs commonSmallGraph bigPairs commonBigGraph
    ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
    (atomicBooleanStepOperationFormula A.orderFormula)
    hUnionSolution hCommonSmallRestriction hCommonBigRestriction smallNode
    valueCode₁ valueCode₂ smallEntry bigEntry hSmallEntry' hBigEntry'
    hSmallValuePair hBigValuePair

/-- Choose the unique external stage-value code for each pair of internal names. The domain is
the subtype of internal names, so this is one external function on all name pairs, not a model-
coded graph on the proper class of pairs. -/
noncomputable def atomicBooleanStageValueCodeOfNames
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) : M.1.Carrier :=
  Classical.choose (atomicBooleanStageValueCode_exists M A defaultOutputPair P
    sigma.1 tau.1 sigma.2 tau.2)

theorem atomicBooleanStageValueCodeOfNames_spec
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) :
    IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma.1 tau.1
      (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P sigma tau) :=
  Classical.choose_spec (atomicBooleanStageValueCode_exists M A defaultOutputPair P
    sigma.1 tau.1 sigma.2 tau.2)

/-- A stage-value code is the Kuratowski pair of codes for its equality and membership
coordinates. The pair-node recursion equation rules out the explicit malformed-node default; the
model-coded meet graph and supremum witness then provide the two encoded Boolean coordinates. -/
theorem atomicBooleanStageValueCode_has_encoded_coordinates
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau valueCode : M.1.Carrier)
    (hValue : IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode) :
    ∃ equalityValue membershipValue : B,
      IsKuratowskiPair M.1 (A.encode equalityValue) (A.encode membershipValue) valueCode := by
  rcases hValue with ⟨domain, namePairs, childRelation, graph, node, entry,
    hClosure, hSigma, hTau, hNamePairs, hChildRelation, hRelationOn,
    hWellFounded, hSolution, hNodePair, hNodeMember, hEntry, hValuePair⟩
  obtain ⟨predecessors, restricted, stepOutput, stepEntry, hPredecessors,
    hRestriction, hStepEntry, hStepPair, hOperation⟩ := hSolution.2 node hNodeMember
  have hOutputEq : stepOutput = valueCode :=
    hSolution.1.2.2 node stepOutput valueCode stepEntry entry
      hStepEntry hEntry hStepPair hValuePair
  have hFormulaOutput :=
    (atomicBooleanStepOperationFormula_realizes_iff M A defaultOutputPair node restricted
      stepOutput).mp hOperation
  have hFormula : (atomicBooleanStepFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, restricted, valueCode] := by
    rw [hOutputEq] at hFormulaOutput
    exact hFormulaOutput
  have hValid : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, restricted, valueCode] := by
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, restricted, valueCode] hFormula with hValid | hDefault
    · exact hValid
    · have hNotPair :=
        (atomicStepDefaultFormula_realizes M.1
          ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
            node, restricted, valueCode]).mp hDefault
      exact False.elim (hNotPair.1 ⟨sigma, tau, hNodePair⟩)
  obtain ⟨_, _, _, membershipCode, _, _, _, _, _, hData⟩ :=
    atomicStepValidPairFormula_witness_data M A defaultOutputPair node restricted valueCode hValid
  rcases hData with ⟨_, ⟨_, ⟨_, membershipValue, hMembershipCode, _⟩⟩,
    ⟨_, _⟩, ⟨_, _⟩, ⟨hInfGraphEntry, hOutputPair⟩⟩
  obtain ⟨_, graphEntry, hGraphMember, _, hGraphOutputPair⟩ := hInfGraphEntry
  obtain ⟨leftValue, rightValue, _, hEncodedInputs, hEncodedMeet⟩ :=
    (A.infGraph_correct graphEntry).mp hGraphMember
  have hOutputCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hGraphOutputPair hEncodedMeet
  have hMembershipCode : membershipCode = A.encode membershipValue := hMembershipCode.symm
  rw [hOutputCoordinates.2, hMembershipCode] at hOutputPair
  exact ⟨leftValue ⊓ rightValue, membershipValue, hOutputPair⟩

/-- The encoded coordinates determine a unique external Boolean pair, since `A.encode` is
injective and Kuratowski-pair codes have unique coordinates. -/
theorem atomicBooleanStageValueCode_decodes_unique
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau valueCode : M.1.Carrier)
    (hValue : IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode) :
    ∃! values : B × B,
      IsKuratowskiPair M.1 (A.encode values.1) (A.encode values.2) valueCode := by
  obtain ⟨equalityValue, membershipValue, hPair⟩ :=
    atomicBooleanStageValueCode_has_encoded_coordinates M A defaultOutputPair P
      sigma tau valueCode hValue
  refine ⟨(equalityValue, membershipValue), hPair, ?_⟩
  intro values hValues
  have hCoordinates := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hValues
  have hEqualityValue : equalityValue = values.1 := A.encode_injective hCoordinates.1
  have hMembershipValue : membershipValue = values.2 := A.encode_injective hCoordinates.2
  simp [hEqualityValue, hMembershipValue]

/-- The external all-pairs atomic Boolean valuation, defined on pairs of internal names. Its
coordinates are selected from the unique stage output codes; this does not claim an M-coded class
graph. -/
noncomputable def atomicBooleanValuationOfNames
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) : B × B :=
  Classical.choose (atomicBooleanStageValueCode_decodes_unique M A defaultOutputPair P
    sigma.1 tau.1
    (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P sigma tau)
    (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P sigma tau))

theorem atomicBooleanValuationOfNames_spec
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) :
    IsKuratowskiPair M.1
      (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).1)
      (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).2)
      (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P sigma tau) :=
  (Classical.choose_spec (atomicBooleanStageValueCode_decodes_unique M A defaultOutputPair P
    sigma.1 tau.1
    (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P sigma tau)
    (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P sigma tau))).1

/-- The local graph-entry argument, with the parent stage and predecessor restriction fixed. -/
private theorem atomicBooleanStageGraph_childRestriction_entry
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau domain namePairs childRelation graph node
      predecessors restricted childNode : M.1.Carrier)
    (hClosure : IsForcingNameClosure P domain)
    (hSigmaDomain : M.1.mem sigma domain) (hTauDomain : M.1.mem tau domain)
    (hNamePairs : ∀ pair, M.1.mem pair namePairs ↔
      ∃ left right, M.1.mem left domain ∧ M.1.mem right domain ∧
        IsKuratowskiPair M.1 left right pair)
    (hChildRelation : IsAtomicChildDependencyRelationCode M.1 namePairs childRelation)
    (hRelationOn : IsRelationCodeOn M.1 namePairs childRelation)
    (hWellFounded : IsInternallyWellFounded M.1 namePairs childRelation)
    (hSolution : IsModelRelativeRecursionSolution M namePairs childRelation graph
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair]
      (atomicBooleanStepOperationFormula A.orderFormula))
    (hNodePair : IsKuratowskiPair M.1 sigma tau node)
    (hNodeMember : M.1.mem node namePairs)
    (hPredecessors : ∀ y, M.1.mem y predecessors ↔
      M.1.mem y namePairs ∧ InternalRelation M.1 childRelation y node)
    (hRestriction : IsGraphRestriction M.1 graph predecessors restricted)
    (hChild : IsAtomicChildDependency M.1 childNode node) :
    ∃ childSigma : {name : M.1.Carrier // IsInternalName P name},
      ∃ childTau : {name : M.1.Carrier // IsInternalName P name},
        IsKuratowskiPair M.1 childSigma.1 childTau.1 childNode ∧
        IsAtomicValueGraphEntry M.1 A.carrierCode restricted childNode
          (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
            childSigma childTau).1)
          (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
            childSigma childTau).2) := by
  have name_mem_domain_of_entry : ∀ owner name coefficient,
      M.1.mem owner domain →
      Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry
        M.1 owner name coefficient → M.1.mem name domain := by
    intro owner name coefficient hOwner hNameEntry
    obtain ⟨entry, hEntry, hEntryPair⟩ := hNameEntry
    obtain ⟨subname, condition, hSubnamePair, hSubnameDomain, _hCondition⟩ :=
      hClosure owner hOwner entry hEntry
    have hCoordinates :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hSubnamePair hEntryPair
    simpa [hCoordinates.1] using hSubnameDomain
  rcases hChild with ⟨targetSigma, targetTau, name, coefficient,
    hTargetPair, hBranches⟩
  obtain ⟨hTargetSigma, hTargetTau⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hTargetPair hNodePair
  subst targetSigma
  subst targetTau
  have hChildShape : ∃ childSigma childTau,
      M.1.mem childSigma domain ∧ M.1.mem childTau domain ∧
        IsKuratowskiPair M.1 childSigma childTau childNode := by
    rcases hBranches with hLeft | hRight | hMembership
    · obtain ⟨hEntry, hPair⟩ := hLeft
      have hNameDomain := name_mem_domain_of_entry sigma name coefficient
        hSigmaDomain hEntry
      exact ⟨name, tau, hNameDomain, hTauDomain, hPair⟩
    · obtain ⟨hEntry, hPair⟩ := hRight
      have hNameDomain := name_mem_domain_of_entry tau name coefficient
        hTauDomain hEntry
      exact ⟨name, sigma, hNameDomain, hSigmaDomain, hPair⟩
    · obtain ⟨hEntry, hPair⟩ := hMembership
      have hNameDomain := name_mem_domain_of_entry tau name coefficient
        hTauDomain hEntry
      exact ⟨sigma, name, hSigmaDomain, hNameDomain, hPair⟩
  obtain ⟨childSigma, childTau, hChildSigmaDomain, hChildTauDomain,
    hChildNodePair⟩ := hChildShape
  have hChildNodeMember : M.1.mem childNode namePairs :=
    (hNamePairs childNode).2
      ⟨childSigma, childTau, hChildSigmaDomain, hChildTauDomain, hChildNodePair⟩
  have hChildSigmaName : IsInternalName P childSigma :=
    ⟨domain, hChildSigmaDomain, hClosure⟩
  have hChildTauName : IsInternalName P childTau :=
    ⟨domain, hChildTauDomain, hClosure⟩
  have hChildRelation' : IsAtomicChildDependency M.1 childNode node :=
    ⟨sigma, tau, name, coefficient, hNodePair, hBranches⟩
  have hChildRelationEdge :=
    (hChildRelation childNode node hChildNodeMember hNodeMember).2 hChildRelation'
  have hChildPredecessor : M.1.mem childNode predecessors :=
    (hPredecessors childNode).2 ⟨hChildNodeMember, hChildRelationEdge⟩
  obtain ⟨stageChildCode, childEntry, hChildEntryGraph, hChildEntryPair⟩ :=
    hSolution.1.2.1 childNode hChildNodeMember
  have hChildEntryRestricted : M.1.mem childEntry restricted :=
    (hRestriction childEntry).2
      ⟨hChildEntryGraph, childNode, stageChildCode, hChildEntryPair,
        hChildPredecessor⟩
  have hChildStageValue :
      IsAtomicBooleanStageValueCode M A defaultOutputPair P childSigma childTau
        stageChildCode := by
    exact ⟨domain, namePairs, childRelation, graph, childNode, childEntry,
      hClosure, hChildSigmaDomain, hChildTauDomain, hNamePairs, hChildRelation,
      hRelationOn, hWellFounded, hSolution, hChildNodePair, hChildNodeMember,
      hChildEntryGraph, hChildEntryPair⟩
  let childSigmaName : {name : M.1.Carrier // IsInternalName P name} :=
    ⟨childSigma, hChildSigmaName⟩
  let childTauName : {name : M.1.Carrier // IsInternalName P name} :=
    ⟨childTau, hChildTauName⟩
  have hChildCodeEq : stageChildCode =
      atomicBooleanStageValueCodeOfNames M A defaultOutputPair P
        childSigmaName childTauName :=
    atomicBooleanStageValueCode_unique M A defaultOutputPair P childSigma childTau
      stageChildCode
      (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P
        childSigmaName childTauName)
      hChildStageValue
      (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P
        childSigmaName childTauName)
  have hChildValuePair :
      IsKuratowskiPair M.1
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigmaName childTauName).1)
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigmaName childTauName).2)
        stageChildCode := by
    rw [hChildCodeEq]
    exact atomicBooleanValuationOfNames_spec M A defaultOutputPair P
      childSigmaName childTauName
  refine ⟨childSigmaName, childTauName, hChildNodePair, ?_⟩
  refine ⟨?_, ?_, stageChildCode, hChildValuePair, ?_⟩
  · exact (A.encode_mem_iff (A.encode
      (atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).1)).2
      ⟨(atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).1, rfl⟩
  · exact (A.encode_mem_iff (A.encode
      (atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).2)).2
      ⟨(atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).2, rfl⟩
  · exact ⟨childEntry, hChildEntryRestricted, hChildEntryPair⟩

/-- Every exact child of a stage node has its selected global value entry in that node's
predecessor restriction. Closure puts child names in the same stage, and stage-value uniqueness
identifies the local recursion output with the external choice. -/
theorem atomicBooleanStageValueCode_childRestriction_entry
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1) (sigma tau valueCode parentNode childNode : M.1.Carrier)
    (hValue : IsAtomicBooleanStageValueCode M A defaultOutputPair P sigma tau valueCode)
    (hParentNode : IsKuratowskiPair M.1 sigma tau parentNode)
    (hChild : IsAtomicChildDependency M.1 childNode parentNode) :
    ∃ restricted,
      ∃ childSigma : {name : M.1.Carrier // IsInternalName P name},
        ∃ childTau : {name : M.1.Carrier // IsInternalName P name},
          IsKuratowskiPair M.1 childSigma.1 childTau.1 childNode ∧
      IsAtomicValueGraphEntry M.1 A.carrierCode restricted childNode
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigma childTau).1)
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigma childTau).2) := by
  rcases hValue with ⟨domain, namePairs, childRelation, graph, node, parentEntry,
    hClosure, hSigmaDomain, hTauDomain, hNamePairs, hChildRelation, hRelationOn,
    hWellFounded, hSolution, hStageNodePair, hStageNodeMember,
    hParentEntry, hParentValuePair⟩
  have hParentNodeEq : node = parentNode :=
    NameRankFormula.zfcModel_kuratowskiPair_unique M hStageNodePair hParentNode
  subst parentNode
  have name_mem_domain_of_entry : ∀ owner name coefficient,
      M.1.mem owner domain →
      Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula.IsNameEntry
        M.1 owner name coefficient → M.1.mem name domain := by
    intro owner name coefficient hOwner hNameEntry
    obtain ⟨entry, hEntry, hEntryPair⟩ := hNameEntry
    obtain ⟨subname, condition, hSubnamePair, hSubnameDomain, _hCondition⟩ :=
      hClosure owner hOwner entry hEntry
    have hCoordinates :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hSubnamePair hEntryPair
    simpa [hCoordinates.1] using hSubnameDomain
  rcases hChild with ⟨targetSigma, targetTau, name, coefficient,
    hTargetPair, hBranches⟩
  obtain ⟨hTargetSigma, hTargetTau⟩ :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hTargetPair hStageNodePair
  subst targetSigma
  subst targetTau
  have hChildShape : ∃ childSigma childTau,
      M.1.mem childSigma domain ∧ M.1.mem childTau domain ∧
        IsKuratowskiPair M.1 childSigma childTau childNode := by
    rcases hBranches with hLeft | hRight | hMembership
    · obtain ⟨hEntry, hPair⟩ := hLeft
      have hNameDomain := name_mem_domain_of_entry sigma name coefficient
        hSigmaDomain hEntry
      exact ⟨name, tau, hNameDomain, hTauDomain, hPair⟩
    · obtain ⟨hEntry, hPair⟩ := hRight
      have hNameDomain := name_mem_domain_of_entry tau name coefficient
        hTauDomain hEntry
      exact ⟨name, sigma, hNameDomain, hSigmaDomain, hPair⟩
    · obtain ⟨hEntry, hPair⟩ := hMembership
      have hNameDomain := name_mem_domain_of_entry tau name coefficient
        hTauDomain hEntry
      exact ⟨sigma, name, hSigmaDomain, hNameDomain, hPair⟩
  have hChild' : IsAtomicChildDependency M.1 childNode node :=
    ⟨sigma, tau, name, coefficient, hStageNodePair, hBranches⟩
  obtain ⟨childSigma, childTau, hChildSigmaDomain, hChildTauDomain,
    hChildNodePair⟩ := hChildShape
  have hChildNodeMember : M.1.mem childNode namePairs :=
    (hNamePairs childNode).2
      ⟨childSigma, childTau, hChildSigmaDomain, hChildTauDomain, hChildNodePair⟩
  have hChildSigmaName : IsInternalName P childSigma :=
    ⟨domain, hChildSigmaDomain, hClosure⟩
  have hChildTauName : IsInternalName P childTau :=
    ⟨domain, hChildTauDomain, hClosure⟩
  obtain ⟨predecessors, restricted, _stepOutput, _stepEntry, hPredecessors,
    hRestriction, _hStepEntry, _hStepPair, _hOperation⟩ :=
    hSolution.2 node hStageNodeMember
  have hChildRelationEdge :=
    (hChildRelation childNode node hChildNodeMember hStageNodeMember).2 hChild'
  have hChildPredecessor : M.1.mem childNode predecessors :=
    (hPredecessors childNode).2 ⟨hChildNodeMember, hChildRelationEdge⟩
  obtain ⟨stageChildCode, childEntry, hChildEntryGraph, hChildEntryPair⟩ :=
    hSolution.1.2.1 childNode hChildNodeMember
  have hChildEntryRestricted : M.1.mem childEntry restricted :=
    (hRestriction childEntry).2
      ⟨hChildEntryGraph, childNode, stageChildCode, hChildEntryPair,
        hChildPredecessor⟩
  have hChildStageValue :
      IsAtomicBooleanStageValueCode M A defaultOutputPair P childSigma childTau
        stageChildCode := by
    exact ⟨domain, namePairs, childRelation, graph, childNode, childEntry,
      hClosure, hChildSigmaDomain, hChildTauDomain, hNamePairs, hChildRelation,
      hRelationOn, hWellFounded, hSolution, hChildNodePair, hChildNodeMember,
      hChildEntryGraph, hChildEntryPair⟩
  let childSigmaName : {name : M.1.Carrier // IsInternalName P name} :=
    ⟨childSigma, hChildSigmaName⟩
  let childTauName : {name : M.1.Carrier // IsInternalName P name} :=
    ⟨childTau, hChildTauName⟩
  have hChildCodeEq : stageChildCode =
      atomicBooleanStageValueCodeOfNames M A defaultOutputPair P
        childSigmaName childTauName :=
    atomicBooleanStageValueCode_unique M A defaultOutputPair P childSigma childTau
      stageChildCode
      (atomicBooleanStageValueCodeOfNames M A defaultOutputPair P
        childSigmaName childTauName)
      hChildStageValue
      (atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P
        childSigmaName childTauName)
  have hChildValuePair :
      IsKuratowskiPair M.1
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigmaName childTauName).1)
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
          childSigmaName childTauName).2)
        stageChildCode := by
    rw [hChildCodeEq]
    exact atomicBooleanValuationOfNames_spec M A defaultOutputPair P
      childSigmaName childTauName
  refine ⟨restricted, childSigmaName, childTauName, hChildNodePair, ?_⟩
  refine ⟨?_, ?_, stageChildCode, hChildValuePair, ?_⟩
  · exact (A.encode_mem_iff (A.encode
      (atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).1)).2
      ⟨(atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).1, rfl⟩
  · exact (A.encode_mem_iff (A.encode
      (atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).2)).2
      ⟨(atomicBooleanValuationOfNames M A defaultOutputPair P
        childSigmaName childTauName).2, rfl⟩
  · exact ⟨childEntry, hChildEntryRestricted, hChildEntryPair⟩

/-- The one-step output also supplies a single-valued predecessor graph. -/
theorem atomicBooleanValuationOfNames_oneStepFunctional
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) :
    ∃ restricted node membershipTerms membershipValue leftTerms leftInf rightTerms rightInf,
      IsKuratowskiPair M.1 sigma.1 tau.1 node ∧
      A.IsSubsetCode membershipTerms ∧
      A.IsSupremumCode membershipTerms membershipValue ∧
      A.IsSubsetCode leftTerms ∧ A.IsInfimumCode leftTerms leftInf ∧
      A.IsSubsetCode rightTerms ∧ A.IsInfimumCode rightTerms rightInf ∧
      (∀ b, M.1.mem (A.encode b) membershipTerms ↔
        IsMembershipTerm M.1 tau.1 sigma.1 A.carrierCode restricted A.infGraph
          (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) leftTerms ↔
        IsEqualityImplicationTerm M.1 sigma.1 tau.1 A.carrierCode restricted
          A.complGraph A.supGraph (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) rightTerms ↔
        IsEqualityImplicationTerm M.1 tau.1 sigma.1 A.carrierCode restricted
          A.complGraph A.supGraph (A.encode b)) ∧
      (∀ childNode, IsAtomicChildDependency M.1 childNode node →
        ∃ childSigma : {name : M.1.Carrier // IsInternalName P name},
          ∃ childTau : {name : M.1.Carrier // IsInternalName P name},
            IsKuratowskiPair M.1 childSigma.1 childTau.1 childNode ∧
            IsAtomicValueGraphEntry M.1 A.carrierCode restricted childNode
              (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
                childSigma childTau).1)
              (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
                childSigma childTau).2)) ∧
      atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau =
        (leftInf ⊓ rightInf, membershipValue) ∧
      (∀ x e m e' m',
        IsAtomicValueGraphEntry M.1 A.carrierCode restricted x e m →
        IsAtomicValueGraphEntry M.1 A.carrierCode restricted x e' m' →
        e = e' ∧ m = m') := by
  let selectedCode := atomicBooleanStageValueCodeOfNames M A defaultOutputPair P sigma tau
  have hStageValue :=
    atomicBooleanStageValueCodeOfNames_spec M A defaultOutputPair P sigma tau
  rcases hStageValue with ⟨domain, namePairs, childRelation, graph, node, parentEntry,
    hClosure, hSigmaDomain, hTauDomain, hNamePairs, hChildRelation, hRelationOn,
    hWellFounded, hSolution, hNodePair, hNodeMember, hParentEntry, hParentValuePair⟩
  obtain ⟨predecessors, restricted, stepOutput, stepEntry, hPredecessors,
    hRestriction, hStepEntry, hStepPair, hOperation⟩ := hSolution.2 node hNodeMember
  have hStepOutputEq : stepOutput = selectedCode :=
    hSolution.1.2.2 node stepOutput selectedCode stepEntry parentEntry
      hStepEntry hParentEntry hStepPair hParentValuePair
  have hFormulaOutput :=
    (atomicBooleanStepOperationFormula_realizes_iff M A defaultOutputPair node restricted
      stepOutput).mp hOperation
  have hFormula : (atomicBooleanStepFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, restricted, selectedCode] := by
    rw [hStepOutputEq] at hFormulaOutput
    exact hFormulaOutput
  have hValid : (atomicStepValidPairFormula A.orderFormula).Realize
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
        node, restricted, selectedCode] := by
    rcases atomicBooleanStepFormula_realizes_branches M.1 A.orderFormula
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
          node, restricted, selectedCode] hFormula with hValid | hDefault
    · exact hValid
    · have hNotPair :=
        (atomicStepDefaultFormula_realizes M.1
          ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, defaultOutputPair,
            node, restricted, selectedCode]).mp hDefault
      exact False.elim (hNotPair.1 ⟨sigma.1, tau.1, hNodePair⟩)
  obtain ⟨stageSigma, stageTau, stageMembershipTerms, stageMembershipCode,
    stageLeftTerms, stageLeftInfCode, stageRightTerms, stageRightInfCode,
    stageMeetCode, hStageData⟩ :=
    atomicStepValidPairFormula_witness_data M A defaultOutputPair node restricted
      selectedCode hValid
  have hStageDataAtStep :
      AtomicStepWitnessData M A node restricted stepOutput stageSigma stageTau
        stageMembershipTerms stageMembershipCode stageLeftTerms stageLeftInfCode
        stageRightTerms stageRightInfCode stageMeetCode := by
    simpa [hStepOutputEq] using hStageData
  obtain ⟨toolOutput, toolMembershipTerms, toolMembershipCode, toolLeftTerms,
    toolLeftInfCode, toolRightTerms, toolRightInfCode, toolMeetCode, hToolData⟩ :=
    atomicStepWitnessData_of_atomicBooleanStepOutputCode M A node restricted sigma.1 tau.1
      hNodePair
  have hStepOutputToolEq :=
    atomicStepWitnessData_output_unique M A node restricted stepOutput toolOutput
      stageSigma stageTau stageMembershipTerms stageMembershipCode stageLeftTerms stageLeftInfCode
      stageRightTerms stageRightInfCode stageMeetCode
      sigma.1 tau.1 toolMembershipTerms toolMembershipCode toolLeftTerms toolLeftInfCode
      toolRightTerms toolRightInfCode toolMeetCode hStageDataAtStep hToolData
  have hSelectedCodeToolEq : selectedCode = toolOutput :=
    hStepOutputEq.symm.trans hStepOutputToolEq
  rcases hToolData with ⟨hToolNodePair,
    ⟨hMembershipTerms, ⟨_hMembershipSubset, toolMembershipValue,
      hMembershipCode, hMembershipSupremum⟩⟩,
    ⟨hLeftTerms, ⟨_hLeftSubset, toolLeftValue, hLeftInfCode, hLeftInfimum⟩⟩,
    ⟨hRightTerms, ⟨_hRightSubset, toolRightValue, hRightInfCode, hRightInfimum⟩⟩,
    ⟨hMeetGraphEntry, hToolOutputPair⟩⟩
  obtain ⟨inputPair, graphEntry, hGraphMember, hInputPair, hGraphOutputPair⟩ :=
    hMeetGraphEntry
  obtain ⟨codedLeft, codedRight, encodedInputPair, hEncodedInputPair,
    hEncodedMeetPair⟩ := (A.infGraph_correct graphEntry).mp hGraphMember
  have hOutputCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hGraphOutputPair hEncodedMeetPair
  have hInputPair' : IsKuratowskiPair M.1 toolLeftInfCode toolRightInfCode encodedInputPair := by
    rw [← hOutputCoordinates.1]
    exact hInputPair
  have hInputCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hInputPair' hEncodedInputPair
  have hLeftValue : toolLeftValue = codedLeft :=
    A.encode_injective (hLeftInfCode.trans hInputCoordinates.1)
  have hRightValue : toolRightValue = codedRight :=
    A.encode_injective (hRightInfCode.trans hInputCoordinates.2)
  have hMeetCode : toolMeetCode = A.encode (toolLeftValue ⊓ toolRightValue) := by
    calc
      toolMeetCode = A.encode (codedLeft ⊓ codedRight) := hOutputCoordinates.2
      _ = A.encode (toolLeftValue ⊓ toolRightValue) := by
        rw [hLeftValue, hRightValue]
  have hToolOutputPair' :
      IsKuratowskiPair M.1 (A.encode (toolLeftValue ⊓ toolRightValue))
        (A.encode toolMembershipValue) toolOutput := by
    rw [hMeetCode, hMembershipCode.symm] at hToolOutputPair
    exact hToolOutputPair
  have hSelectedPair :
      IsKuratowskiPair M.1
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).1)
        (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).2)
        toolOutput := by
    rw [← hSelectedCodeToolEq]
    exact atomicBooleanValuationOfNames_spec M A defaultOutputPair P sigma tau
  have hSelectedCoordinates :=
    NameRankFormula.zfcModel_kuratowskiPair_injective M hSelectedPair hToolOutputPair'
  have hValuationLeft :
      (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).1 =
        toolLeftValue ⊓ toolRightValue := A.encode_injective hSelectedCoordinates.1
  have hValuationRight :
      (atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau).2 =
        toolMembershipValue := A.encode_injective hSelectedCoordinates.2
  have hMembershipTermsEncoded : ∀ b, M.1.mem (A.encode b) toolMembershipTerms ↔
      IsMembershipTerm M.1 tau.1 sigma.1 A.carrierCode restricted A.infGraph
        (A.encode b) := by
    intro b
    rw [hMembershipTerms (A.encode b)]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(A.encode_mem_iff (A.encode b)).2 ⟨b, rfl⟩, h⟩
  have hLeftTermsEncoded : ∀ b, M.1.mem (A.encode b) toolLeftTerms ↔
      IsEqualityImplicationTerm M.1 sigma.1 tau.1 A.carrierCode restricted
        A.complGraph A.supGraph (A.encode b) := by
    intro b
    rw [hLeftTerms (A.encode b)]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(A.encode_mem_iff (A.encode b)).2 ⟨b, rfl⟩, h⟩
  have hRightTermsEncoded : ∀ b, M.1.mem (A.encode b) toolRightTerms ↔
      IsEqualityImplicationTerm M.1 tau.1 sigma.1 A.carrierCode restricted
        A.complGraph A.supGraph (A.encode b) := by
    intro b
    rw [hRightTerms (A.encode b)]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(A.encode_mem_iff (A.encode b)).2 ⟨b, rfl⟩, h⟩
  have hChildEntries : ∀ childNode, IsAtomicChildDependency M.1 childNode node →
      ∃ childSigma : {name : M.1.Carrier // IsInternalName P name},
        ∃ childTau : {name : M.1.Carrier // IsInternalName P name},
          IsKuratowskiPair M.1 childSigma.1 childTau.1 childNode ∧
          IsAtomicValueGraphEntry M.1 A.carrierCode restricted childNode
            (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
              childSigma childTau).1)
            (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
              childSigma childTau).2) := by
    intro childNode hChild
    exact atomicBooleanStageGraph_childRestriction_entry M A defaultOutputPair P
      sigma.1 tau.1 domain namePairs childRelation graph node predecessors restricted
      childNode hClosure hSigmaDomain hTauDomain hNamePairs hChildRelation hRelationOn
      hWellFounded hSolution hNodePair hNodeMember hPredecessors hRestriction hChild
  refine ⟨restricted, node, toolMembershipTerms, toolMembershipValue, toolLeftTerms,
    toolLeftValue, toolRightTerms, toolRightValue, ?_⟩
  refine ⟨hNodePair, ?_, hMembershipSupremum, ?_, hLeftInfimum, ?_, hRightInfimum,
    hMembershipTermsEncoded, hLeftTermsEncoded, hRightTermsEncoded, hChildEntries, ?_, ?_⟩
  · exact _hMembershipSubset
  · exact _hLeftSubset
  · exact _hRightSubset
  · apply Prod.ext
    · exact hValuationLeft
    · exact hValuationRight
  · rintro x e m e' m' ⟨_, _, pair, hPair, entry, hEntry, hGraphPair⟩
      ⟨_, _, pair', hPair', entry', hEntry', hGraphPair'⟩
    have hPairEq := hSolution.1.2.2 x pair pair' entry entry'
      ((hRestriction entry).mp hEntry).1 ((hRestriction entry').mp hEntry').1
      hGraphPair hGraphPair'
    subst pair'
    exact NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hPair'

/-- At each pair of internal names, the selected external value is computed by the existing
Toolkit atomic-step construction from the stage's exact predecessor restriction. The returned
supremum and infima are the clauses supplied by the Toolkit membership/equality helpers. -/
theorem atomicBooleanValuationOfNames_oneStep
    (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
    (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
    (P : InternalPreorder M.1)
    (sigma tau : {name : M.1.Carrier // IsInternalName P name}) :
    ∃ restricted node membershipTerms membershipValue leftTerms leftInf rightTerms rightInf,
      IsKuratowskiPair M.1 sigma.1 tau.1 node ∧
      A.IsSubsetCode membershipTerms ∧
      A.IsSupremumCode membershipTerms membershipValue ∧
      A.IsSubsetCode leftTerms ∧ A.IsInfimumCode leftTerms leftInf ∧
      A.IsSubsetCode rightTerms ∧ A.IsInfimumCode rightTerms rightInf ∧
      (∀ b, M.1.mem (A.encode b) membershipTerms ↔
        IsMembershipTerm M.1 tau.1 sigma.1 A.carrierCode restricted A.infGraph
          (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) leftTerms ↔
        IsEqualityImplicationTerm M.1 sigma.1 tau.1 A.carrierCode restricted
          A.complGraph A.supGraph (A.encode b)) ∧
      (∀ b, M.1.mem (A.encode b) rightTerms ↔
        IsEqualityImplicationTerm M.1 tau.1 sigma.1 A.carrierCode restricted
          A.complGraph A.supGraph (A.encode b)) ∧
      (∀ childNode, IsAtomicChildDependency M.1 childNode node →
        ∃ childSigma : {name : M.1.Carrier // IsInternalName P name},
          ∃ childTau : {name : M.1.Carrier // IsInternalName P name},
            IsKuratowskiPair M.1 childSigma.1 childTau.1 childNode ∧
            IsAtomicValueGraphEntry M.1 A.carrierCode restricted childNode
              (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
                childSigma childTau).1)
              (A.encode (atomicBooleanValuationOfNames M A defaultOutputPair P
                childSigma childTau).2)) ∧
      atomicBooleanValuationOfNames M A defaultOutputPair P sigma tau =
        (leftInf ⊓ rightInf, membershipValue) := by
  obtain ⟨restricted, node, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms,
    rightInf, hNode, hMemSub, hMemSup, hLeftSub, hLeftInf, hRightSub, hRightInf, hMemTerms,
    hLeftTerms, hRightTerms, hChild, hValue, _⟩ :=
    atomicBooleanValuationOfNames_oneStepFunctional M A defaultOutputPair P sigma tau
  exact ⟨restricted, node, membershipTerms, membershipValue, leftTerms, leftInf, rightTerms,
    rightInf, hNode, hMemSub, hMemSup, hLeftSub, hLeftInf, hRightSub, hRightInf, hMemTerms,
    hLeftTerms, hRightTerms, hChild, hValue⟩


/-- Read a coded unary graph in terms of the original function. -/
private theorem codedUnaryEntry_iff (M : ZFCModel) {α : Type v}
    (encode : α → M.1.Carrier) (f : α → α) (graph input output : M.1.Carrier)
    (hGraph : IsCodedUnaryGraph M.1 graph encode f) :
    IsUnaryGraphEntry M.1 graph input output ↔
      ∃ x, encode x = input ∧ encode (f x) = output := by
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    obtain ⟨x, hEncoded⟩ := (hGraph entry).mp hEntry
    exact ⟨x, NameRankFormula.zfcModel_kuratowskiPair_injective M hEncoded hPair⟩
  · rintro ⟨x, rfl, rfl⟩
    obtain ⟨entry, hPair⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists M (encode x) (encode (f x))
    exact ⟨entry, (hGraph entry).mpr ⟨x, hPair⟩, hPair⟩

/-- Read a coded binary graph in terms of the original operation. -/
private theorem codedBinaryEntry_iff (M : ZFCModel) {α : Type v}
    (encode : α → M.1.Carrier) (f : α → α → α)
    (graph left right output : M.1.Carrier)
    (hGraph : IsCodedBinaryGraph M.1 graph encode f) :
    IsBinaryGraphEntry M.1 graph left right output ↔
      ∃ x y, encode x = left ∧ encode y = right ∧ encode (f x y) = output := by
  constructor
  · rintro ⟨pair, entry, hEntry, hInput, hOutput⟩
    obtain ⟨x, y, pair', hInput', hOutput'⟩ := (hGraph entry).mp hEntry
    have hOut := NameRankFormula.zfcModel_kuratowskiPair_injective M hOutput' hOutput
    have hIn := NameRankFormula.zfcModel_kuratowskiPair_injective M
      (hOut.1 ▸ hInput') hInput
    exact ⟨x, y, hIn.1, hIn.2, hOut.2⟩
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    obtain ⟨pair, hInput⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists M (encode x) (encode y)
    obtain ⟨entry, hOutput⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_exists M pair (encode (f x y))
    exact ⟨pair, entry, (hGraph entry).mpr ⟨x, y, pair, hInput, hOutput⟩, hInput, hOutput⟩

section DecodedClauses

variable (M : ZFCModel) {B : Type v} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (defaultOutputPair : M.1.Carrier)
variable (P : InternalPreorder M.1)

local notation "Names" => Subtype (IsInternalName P)
local notation "value" => atomicBooleanValuationOfNames M A defaultOutputPair P

/-- The Boolean terms for the membership value of `sigma ∈ tau`. -/
noncomputable def atomicMembershipTerms (sigma tau : Names) : Set B :=
  {b | ∃ (name : Names) (c : B),
    IsNameEntry M.1 tau.1 name.1 (A.encode c) ∧ c ⊓ (value sigma name).1 = b}

/-- The Boolean terms in the inclusion of `sigma` in `tau` used by the equality clause. -/
noncomputable def atomicInclusionTerms (sigma tau : Names) : Set B :=
  {b | ∃ (name : Names) (c : B),
    IsNameEntry M.1 sigma.1 name.1 (A.encode c) ∧ cᶜ ⊔ (value name tau).2 = b}

private def ChildEntriesOn (restricted parent : M.1.Carrier) : Prop :=
  ∀ child, IsAtomicChildDependency M.1 child parent →
    ∃ s t : Names, IsKuratowskiPair M.1 s.1 t.1 child ∧
      IsAtomicValueGraphEntry M.1 A.carrierCode restricted child
        (A.encode (value s t).1) (A.encode (value s t).2)

private def AtomicEntriesFunctional (restricted : M.1.Carrier) : Prop :=
  ∀ x e m e' m',
    IsAtomicValueGraphEntry M.1 A.carrierCode restricted x e m →
    IsAtomicValueGraphEntry M.1 A.carrierCode restricted x e' m' →
    e = e' ∧ m = m'

private theorem childEntryOn_pair (restricted parent child : M.1.Carrier)
    (hEntries : ChildEntriesOn M A defaultOutputPair P restricted parent) (s t : Names)
    (hPair : IsKuratowskiPair M.1 s.1 t.1 child)
    (hDep : IsAtomicChildDependency M.1 child parent) :
    IsAtomicValueGraphEntry M.1 A.carrierCode restricted child
      (A.encode (value s t).1) (A.encode (value s t).2) := by
  obtain ⟨s', t', hPair', hEntry⟩ := hEntries child hDep
  have h := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair' hPair
  have hS : s' = s := Subtype.ext h.1
  have hT : t' = t := Subtype.ext h.2
  subst s' t'
  exact hEntry

private theorem membershipTerm_iff_decoded (restricted parent : M.1.Carrier) (sigma tau : Names)
    (hParent : IsKuratowskiPair M.1 sigma.1 tau.1 parent)
    (hEntries : ChildEntriesOn M A defaultOutputPair P restricted parent)
    (hFunctional : AtomicEntriesFunctional M A restricted) (b : B) :
    IsMembershipTerm M.1 tau.1 sigma.1 A.carrierCode restricted A.infGraph (A.encode b) ↔
      b ∈ atomicMembershipTerms M A defaultOutputPair P sigma tau := by
  constructor
  · rintro ⟨name, coefficient, child, eqCode, memCode, hName, hPair, hEntry, hInf⟩
    have hDep : IsAtomicChildDependency M.1 child parent :=
      ⟨sigma.1, tau.1, name, coefficient, hParent, Or.inr (Or.inr ⟨hName, hPair⟩)⟩
    obtain ⟨s, t, hChildPair, hChildEntry⟩ := hEntries child hDep
    have h := NameRankFormula.zfcModel_kuratowskiPair_injective M hChildPair hPair
    have hS : s = sigma := Subtype.ext h.1
    have hNameEq := h.2
    subst s
    subst name
    have hEq := (hFunctional child _ _ _ _ hEntry hChildEntry).1
    obtain ⟨c, e, hC, hE, hB⟩ :=
      (codedBinaryEntry_iff M A.encode (· ⊓ ·) A.infGraph coefficient eqCode
        (A.encode b) A.infGraph_correct).mp hInf
    have hE' := A.encode_injective (hE.trans hEq)
    refine ⟨t, c, ?_, ?_⟩
    · simpa only [hC] using hName
    · simpa only [hE'] using A.encode_injective hB
  · rintro ⟨name, c, hName, rfl⟩
    obtain ⟨child, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M sigma.1 name.1
    have hDep : IsAtomicChildDependency M.1 child parent :=
      ⟨sigma.1, tau.1, name.1, A.encode c, hParent, Or.inr (Or.inr ⟨hName, hPair⟩)⟩
    have hEntry := childEntryOn_pair M A defaultOutputPair P restricted parent child
      hEntries sigma name hPair hDep
    refine ⟨name.1, A.encode c, child, _, _, hName, hPair, hEntry, ?_⟩
    exact (codedBinaryEntry_iff M A.encode (· ⊓ ·) A.infGraph _ _ _
      A.infGraph_correct).mpr ⟨c, (value sigma name).1, rfl, rfl, rfl⟩

private theorem inclusionTerm_iff_decoded (restricted parent : M.1.Carrier) (sigma tau : Names)
    (hDependency : ∀ name coefficient child,
      IsNameEntry M.1 sigma.1 name coefficient → IsKuratowskiPair M.1 name tau.1 child →
      IsAtomicChildDependency M.1 child parent)
    (hEntries : ChildEntriesOn M A defaultOutputPair P restricted parent)
    (hFunctional : AtomicEntriesFunctional M A restricted) (b : B) :
    IsEqualityImplicationTerm M.1 sigma.1 tau.1 A.carrierCode restricted
        A.complGraph A.supGraph (A.encode b) ↔
      b ∈ atomicInclusionTerms M A defaultOutputPair P sigma tau := by
  constructor
  · rintro ⟨name, coefficient, eqCode, memCode, child, complement, hName, hPair,
      hEntry, hCompl, hSup⟩
    obtain ⟨s, t, hChildPair, hChildEntry⟩ := hEntries child (hDependency _ _ _ hName hPair)
    have h := NameRankFormula.zfcModel_kuratowskiPair_injective M hChildPair hPair
    have hT : t = tau := Subtype.ext h.2
    have hNameEq := h.1
    subst t
    subst name
    have hMem := (hFunctional child _ _ _ _ hEntry hChildEntry).2
    obtain ⟨c, hC, hComplCode⟩ :=
      (codedUnaryEntry_iff M A.encode (·ᶜ) A.complGraph coefficient complement
        A.complGraph_correct).mp hCompl
    obtain ⟨a, m, hA, hM, hB⟩ :=
      (codedBinaryEntry_iff M A.encode (· ⊔ ·) A.supGraph complement memCode
        (A.encode b) A.supGraph_correct).mp hSup
    have hA' := A.encode_injective (hA.trans hComplCode.symm)
    have hM' := A.encode_injective (hM.trans hMem)
    refine ⟨s, c, ?_, ?_⟩
    · simpa only [hC] using hName
    · simpa only [hA', hM'] using A.encode_injective hB
  · rintro ⟨name, c, hName, rfl⟩
    obtain ⟨child, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M name.1 tau.1
    have hEntry := childEntryOn_pair M A defaultOutputPair P restricted parent child
      hEntries name tau hPair (hDependency _ _ _ hName hPair)
    refine ⟨name.1, A.encode c, _, _, child, A.encode cᶜ, hName, hPair, hEntry, ?_, ?_⟩
    · exact (codedUnaryEntry_iff M A.encode (·ᶜ) A.complGraph _ _
        A.complGraph_correct).mpr ⟨c, rfl, rfl⟩
    · exact (codedBinaryEntry_iff M A.encode (· ⊔ ·) A.supGraph _ _ _
        A.supGraph_correct).mpr ⟨cᶜ, (value name tau).2, rfl, rfl, rfl⟩

/-- The decoded inclusion term set is represented by a subset code in the model. -/
theorem atomicInclusionTerms_hasSubsetCode (sigma tau : Names) :
    ∃ X, A.IsSubsetCode X ∧ ∀ b,
      M.1.mem (A.encode b) X ↔ b ∈ atomicInclusionTerms M A defaultOutputPair P sigma tau := by
  obtain ⟨restricted, parent, _, _, leftTerms, _, _, _, hParent, _, _, hLeftSub, _, _, _,
    _, hLeftTerms, _, hEntries, _, hFunctional⟩ :=
    atomicBooleanValuationOfNames_oneStepFunctional M A defaultOutputPair P sigma tau
  refine ⟨leftTerms, hLeftSub, fun b ↦ ?_⟩
  exact (hLeftTerms b).trans (inclusionTerm_iff_decoded M A defaultOutputPair P restricted parent
    sigma tau (fun n c child hn hp ↦
      ⟨sigma.1, tau.1, n, c, hParent, Or.inl ⟨hn, hp⟩⟩) hEntries hFunctional b)

/-- The decoded value satisfies the atomic membership and equality equations.
The least upper bound and greatest lower bounds exist for these term sets by internal
completeness. No external completeness of the Boolean algebra is required. -/
theorem atomicBooleanValuationOfNames_equations (sigma tau : Names) :
    IsLUB (atomicMembershipTerms M A defaultOutputPair P sigma tau) (value sigma tau).2 ∧
      ∃ left right,
        IsGLB (atomicInclusionTerms M A defaultOutputPair P sigma tau) left ∧
        IsGLB (atomicInclusionTerms M A defaultOutputPair P tau sigma) right ∧
        (value sigma tau).1 = left ⊓ right := by
  obtain ⟨restricted, parent, memTerms, memValue, leftTerms, leftInf, rightTerms, rightInf,
    hParent, _, hMemSup, _, hLeftInf, _, hRightInf, hMemTerms, hLeftTerms, hRightTerms,
    hEntries, hValue, hFunctional⟩ :=
    atomicBooleanValuationOfNames_oneStepFunctional M A defaultOutputPair P sigma tau
  have hMem (b : B) : M.1.mem (A.encode b) memTerms ↔
      b ∈ atomicMembershipTerms M A defaultOutputPair P sigma tau :=
    (hMemTerms b).trans (membershipTerm_iff_decoded M A defaultOutputPair P restricted parent
      sigma tau hParent hEntries hFunctional b)
  have hLeft (b : B) : M.1.mem (A.encode b) leftTerms ↔
      b ∈ atomicInclusionTerms M A defaultOutputPair P sigma tau :=
    (hLeftTerms b).trans (inclusionTerm_iff_decoded M A defaultOutputPair P restricted parent
      sigma tau (fun n c child hn hp =>
        ⟨sigma.1, tau.1, n, c, hParent, Or.inl ⟨hn, hp⟩⟩) hEntries hFunctional b)
  have hRight (b : B) : M.1.mem (A.encode b) rightTerms ↔
      b ∈ atomicInclusionTerms M A defaultOutputPair P tau sigma :=
    (hRightTerms b).trans (inclusionTerm_iff_decoded M A defaultOutputPair P restricted parent
      tau sigma (fun n c child hn hp =>
        ⟨sigma.1, tau.1, n, c, hParent, Or.inr (Or.inl ⟨hn, hp⟩)⟩) hEntries hFunctional b)
  rw [hValue]
  refine ⟨?_, leftInf, rightInf, ?_, ?_, rfl⟩
  · exact ⟨fun b hb => hMemSup.1 b ((hMem b).mpr hb),
      fun t ht => hMemSup.2 t (fun b hb => ht ((hMem b).mp hb))⟩
  · exact ⟨fun b hb => hLeftInf.1 b ((hLeft b).mpr hb),
      fun t ht => hLeftInf.2 t (fun b hb => ht ((hLeft b).mp hb))⟩
  · exact ⟨fun b hb => hRightInf.1 b ((hRight b).mpr hb),
      fun t ht => hRightInf.2 t (fun b hb => ht ((hRight b).mp hb))⟩

/-- Swapping the two names exchanges the inclusion bounds in the equality clause. -/
theorem atomicBooleanValuationOfNames_equality_symm (sigma tau : Names) :
    (value sigma tau).1 = (value tau sigma).1 := by
  obtain ⟨_, left, right, hLeft, hRight, hValue⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P sigma tau
  obtain ⟨_, left', right', hLeft', hRight', hValue'⟩ :=
    atomicBooleanValuationOfNames_equations M A defaultOutputPair P tau sigma
  rw [hValue, hValue', hLeft.unique hRight', hRight.unique hLeft', inf_comm]

end DecodedClauses

end Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue

end
