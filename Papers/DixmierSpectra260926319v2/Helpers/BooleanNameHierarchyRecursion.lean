module

public import Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
public import Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
import Mathlib.Tactic.FinCases

/-!
# Internal recursion for stages of Boolean function names

At a node, collect the names in all predecessor stages and form every function from a subset
of that collection into the Boolean algebra. Both operations have first-order graph formulas.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

/-- The union of all values read as stages in a graph of predecessor values. -/
@[expose] def IsPriorNameDomain (previous domain : M.1.Carrier) : Prop :=
  ∀ name, M.1.mem name domain ↔ ∃ entry index stage,
    M.1.mem entry previous ∧ IsKuratowskiPair M.1 index stage entry ∧ M.1.mem name stage

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private noncomputable def priorDomainElementFormula : MembershipLanguage.Formula (Fin 2) :=
  Formula.iExs (Fin 3)
    (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 1, Sum.inr 2, Sum.inr 0] ⊓
      membershipSymbol.formula₂ (Term.var (Sum.inl 1)) (Term.var (Sum.inr 2)))

private theorem priorDomainElementFormula_realizes (previous name : M.1.Carrier) :
    priorDomainElementFormula.Realize ![previous, name] ↔ ∃ entry index stage,
      M.1.mem entry previous ∧ IsKuratowskiPair M.1 index stage entry ∧ M.1.mem name stage := by
  simp only [priorDomainElementFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes, and_assoc]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, w 2, hw⟩,
    fun ⟨entry, index, stage, h⟩ ↦ ⟨![entry, index, stage], h⟩⟩

/-- The free variables are a graph of previous values and their union. -/
noncomputable def priorNameDomainFormula : MembershipLanguage.Formula (Fin 2) :=
  Formula.iAlls (Fin 1)
    ((membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))).iff
      (priorDomainElementFormula.relabel ![Sum.inl 0, Sum.inr 0]))

theorem priorNameDomainFormula_realizes (previous domain : M.1.Carrier) :
    priorNameDomainFormula.Realize ![previous, domain] ↔ IsPriorNameDomain M previous domain := by
  simp only [priorNameDomainFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    priorDomainElementFormula_realizes M]
  exact ⟨fun h name ↦ h ![name], fun h w ↦ h (w 0)⟩

/-- Three unions bound every member of every stage coded by an entry in `previous`. -/
theorem zfcModel_priorNameDomain (previous : M.1.Carrier) :
    ∃! domain, IsPriorNameDomain M previous domain := by
  obtain ⟨u, hu⟩ := M.2.union previous
  obtain ⟨uu, huu⟩ := M.2.union u
  obtain ⟨uuu, huuu⟩ := M.2.union uu
  obtain ⟨domain, hDomain⟩ := M.2.separation
    (φ := NameRankFormula.asBounded priorDomainElementFormula) (params := ![previous]) uuu
  have hFormula (name : M.1.Carrier) :
      M.1.realizesBounded (NameRankFormula.asBounded priorDomainElementFormula)
        (Fin.snoc ![previous] name) ↔ ∃ entry index stage,
          M.1.mem entry previous ∧ IsKuratowskiPair M.1 index stage entry ∧ M.1.mem name stage := by
    change (NameRankFormula.asBounded priorDomainElementFormula).Realize (fun e ↦ nomatch e)
      (Fin.snoc ![previous] name) ↔ _
    have hIndex : Fin.snoc ![previous] name = ![previous, name] := by
      funext i
      fin_cases i <;> rfl
    exact (NameRankFormula.realize_asBounded priorDomainElementFormula M.1 _).trans
      (by rw [hIndex]; exact priorDomainElementFormula_realizes M previous name)
  have hSpec : IsPriorNameDomain M previous domain := by
    intro name
    rw [hDomain name, hFormula name]
    refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
    obtain ⟨entry, index, stage, hEntry, hPair, hName⟩ := h
    obtain ⟨single, unordered, _, hUnordered, hMembers⟩ := hPair
    have hUnorderedInU : M.1.mem unordered u :=
      (hu unordered).mpr ⟨entry, hEntry, (hMembers unordered).mpr (Or.inr rfl)⟩
    have hStageInUU : M.1.mem stage uu :=
      (huu stage).mpr ⟨unordered, hUnorderedInU, (hUnordered stage).mpr (Or.inr rfl)⟩
    exact (huuu name).mpr ⟨stage, hStageInUU, hName⟩
  refine ⟨domain, hSpec, ?_⟩
  intro other hOther
  exact M.2.extensionality other domain (fun name ↦ (hOther name).trans (hSpec name).symm)

/-- The free variables are the Boolean carrier, node, predecessor graph and output stage. -/
noncomputable def hierarchyStepFormula : MembershipLanguage.Formula (Fin 4) :=
  Formula.iExs (Fin 1)
    (priorNameDomainFormula.relabel ![Sum.inl 2, Sum.inr 0] ⊓
      booleanFunctionStageFormula.relabel ![Sum.inr 0, Sum.inl 0, Sum.inl 3])

theorem hierarchyStepFormula_realizes (node previous output : M.1.Carrier) :
    hierarchyStepFormula.Realize ![A.carrierCode, node, previous, output] ↔
      ∃ domain, IsPriorNameDomain M previous domain ∧ IsBooleanFunctionStage M A domain output := by
  simp only [hierarchyStepFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    priorNameDomainFormula_realizes M]
  constructor
  · rintro ⟨w, hDomain, hStage⟩
    exact ⟨w 0, hDomain, (booleanFunctionStageFormula_realizes M A (w 0) output).mp hStage⟩
  · rintro ⟨domain, hDomain, hStage⟩
    exact ⟨![domain], hDomain,
      (booleanFunctionStageFormula_realizes M A domain output).mpr hStage⟩

/-- The operation formula accepted by the model-relative recursion source result. -/
noncomputable def hierarchyStepOperation : MembershipLanguage.BoundedFormula Empty 4 :=
  asOperationFormula hierarchyStepFormula

theorem hierarchyStepOperation_realizes (node previous output : M.1.Carrier) :
    OperationFormulaRealizes M.1 ![A.carrierCode] hierarchyStepOperation node previous output ↔
      ∃ domain, IsPriorNameDomain M previous domain ∧ IsBooleanFunctionStage M A domain output := by
  rw [hierarchyStepOperation, OperationFormulaRealizes_asOperationFormula]
  have hIndex : Fin.snoc (Fin.snoc (Fin.snoc ![A.carrierCode] node) previous) output =
      ![A.carrierCode, node, previous, output] := by
    funext i
    fin_cases i <;> rfl
  rw [hIndex]
  exact hierarchyStepFormula_realizes M A node previous output

/-- The hierarchy operation is total and functional on all inputs in the ground model. -/
theorem hierarchyStepOperation_totalFunctional :
    IsTotalFunctionalOperationFormula M.1 ![A.carrierCode] hierarchyStepOperation := by
  constructor
  · intro node previous
    obtain ⟨domain, hDomain, _⟩ := zfcModel_priorNameDomain M previous
    obtain ⟨output, hOutput, _⟩ := zfcModel_booleanFunctionStage M A domain
    exact ⟨output, (hierarchyStepOperation_realizes M A node previous output).mpr
      ⟨domain, hDomain, hOutput⟩⟩
  · intro node previous y z hy hz
    obtain ⟨dy, hdy, hY⟩ := (hierarchyStepOperation_realizes M A node previous y).mp hy
    obtain ⟨dz, hdz, hZ⟩ := (hierarchyStepOperation_realizes M A node previous z).mp hz
    have hDomains := M.2.extensionality dy dz (fun name ↦ (hdy name).trans (hdz name).symm)
    subst dz
    exact M.2.extensionality y z (fun name ↦ (hY name).trans (hZ name).symm)

/-- A code for internal membership whose entries all lie in the chosen set domain. -/
theorem zfcModel_membershipRelationCode_withRelationOn (domain : M.1.Carrier) :
    ∃ relation, IsMembershipRelationCode M.1 domain relation ∧
      IsRelationCodeOn M.1 domain relation := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct M domain
  obtain ⟨relation, hRelation⟩ := M.2.separation
    (φ := NameRankFormula.asBounded membershipEdgeFormula) (params := ![domain]) product
  have hEntry (entry : M.1.Carrier) : M.1.mem entry relation ↔
      ∃ x y, M.1.mem x domain ∧ M.1.mem y domain ∧ M.1.mem x y ∧
        IsKuratowskiPair M.1 x y entry := by
    constructor
    · intro he
      exact (membershipEdgeFormula_realizesBounded M domain entry).mp ((hRelation entry).mp he).2
    · rintro ⟨x, y, hx, hy, hxy, hPair⟩
      exact (hRelation entry).mpr ⟨(hProduct entry).mpr ⟨x, y, hx, hy, hPair⟩,
        (membershipEdgeFormula_realizesBounded M domain entry).mpr ⟨x, y, hx, hy, hxy, hPair⟩⟩
  refine ⟨relation, ?_, ?_⟩
  · intro x y hx hy
    constructor
    · rintro ⟨entry, he, hPair⟩
      obtain ⟨x', y', _, _, hxy, hPair'⟩ := (hEntry entry).mp he
      obtain ⟨rfl, rfl⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hPair'
      exact hxy
    · intro hxy
      obtain ⟨entry, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M x y
      exact ⟨entry, (hEntry entry).mpr ⟨x, y, hx, hy, hxy, hPair⟩, hPair⟩
  · intro entry he
    obtain ⟨x, y, hx, hy, _, hPair⟩ := (hEntry entry).mp he
    exact ⟨x, y, hx, hy, hPair⟩

/-- Jech's model-relative recursion gives a represented graph of stages on any set domain.
For ordinal domains the relation is the ground model's ordinal predecessor relation. -/
theorem zfcModel_booleanNameHierarchy_recursion (domain : M.1.Carrier) :
    ∃ relation, IsMembershipRelationCode M.1 domain relation ∧
      IsRelationCodeOn M.1 domain relation ∧ IsInternallyWellFounded M.1 domain relation ∧
      ∃! graph, IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
        hierarchyStepOperation := by
  obtain ⟨relation, hMembership, hOn⟩ := zfcModel_membershipRelationCode_withRelationOn M domain
  have hWF := zfcModel_membershipRelation_internallyWellFounded M domain relation hMembership
  exact ⟨relation, hMembership, hOn, hWF,
    jech_ch6_theorem6_11_model_relative M domain relation ![A.carrierCode] hierarchyStepOperation
      hOn hWF (hierarchyStepOperation_totalFunctional M A)⟩

/-- The union of the stages indexed strictly below `index` in a represented hierarchy graph. -/
@[expose] def IsHierarchyPredecessorDomain (domain graph index before : M.1.Carrier) : Prop :=
  ∀ name, M.1.mem name before ↔ ∃ prior stage entry,
    M.1.mem prior domain ∧ M.1.mem prior index ∧ M.1.mem entry graph ∧
      IsKuratowskiPair M.1 prior stage entry ∧ M.1.mem name stage

/-- Decode a stage recursion equation using the actual predecessor restriction of its graph. -/
theorem booleanNameHierarchy_value_equation (domain relation graph index stage entry : M.1.Carrier)
    (hMembership : IsMembershipRelationCode M.1 domain relation)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      hierarchyStepOperation) (hIndex : M.1.mem index domain) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 index stage entry) :
    ∃ before, IsHierarchyPredecessorDomain M domain graph index before ∧
      IsBooleanFunctionStage M A before stage := by
  obtain ⟨preds, restricted, output, stepEntry, hPreds, hRestricted, hStepEntry, hStepPair, hOp⟩ :=
    hSolution.2 index hIndex
  have hOutput : output = stage := hSolution.1.2.2 index output stage stepEntry entry
    hStepEntry hEntry hStepPair hPair
  rw [hOutput] at hOp
  obtain ⟨before, hBefore, hStage⟩ :=
    (hierarchyStepOperation_realizes M A index restricted stage).mp hOp
  refine ⟨before, fun name ↦ ?_, hStage⟩
  constructor
  · intro hName
    obtain ⟨e, prior, earlier, he, hp, hn⟩ := (hBefore name).mp hName
    obtain ⟨heGraph, prior', earlier', hp', hPriorPred⟩ := (hRestricted e).mp he
    obtain ⟨rfl, rfl⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hp hp'
    obtain ⟨hPriorDomain, hPriorRel⟩ := (hPreds prior).mp hPriorPred
    exact ⟨prior, earlier, e, hPriorDomain,
      (hMembership prior index hPriorDomain hIndex).mp hPriorRel, heGraph, hp, hn⟩
  · rintro ⟨prior, earlier, e, hPriorDomain, hPriorIndex, he, hp, hn⟩
    have hPriorPred : M.1.mem prior preds := (hPreds prior).mpr
      ⟨hPriorDomain, (hMembership prior index hPriorDomain hIndex).mpr hPriorIndex⟩
    exact (hBefore name).mpr ⟨e, prior, earlier,
      (hRestricted e).mpr ⟨he, prior, earlier, hp, hPriorPred⟩, hp, hn⟩

/-- On an ordinal domain, the predecessor union is closed under subnames and every member
is a function. Transitivity of the index keeps earlier subnames in that same union. -/
theorem booleanNameHierarchy_predecessorDomain_isHereditary
    (domain relation graph index before : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 domain)
    (hMembership : IsMembershipRelationCode M.1 domain relation)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      hierarchyStepOperation) (hIndex : M.1.mem index domain)
    (hBefore : IsHierarchyPredecessorDomain M domain graph index before) :
    IsHereditaryNameDomain M A before := by
  have hIndexTrans := hOrdinal.2.1 index hIndex
  constructor
  · intro name hName nameEntry hNameEntry
    obtain ⟨prior, stage, entry, hPrior, hPriorIndex, he, hp, hn⟩ := (hBefore name).mp hName
    obtain ⟨priorDomain, hPriorDomain, hStage⟩ :=
      booleanNameHierarchy_value_equation M A domain relation graph prior stage entry
        hMembership hSolution hPrior he hp
    obtain ⟨_, hEntries⟩ := (hStage name).mp hn
    obtain ⟨child, coefficient, hChildPair, hChildPrior, hCoefficient⟩ :=
      hEntries nameEntry hNameEntry
    obtain ⟨earlier, earlierStage, earlierEntry, hEarlier, hEarlierPrior, hEarlierEntry,
      hEarlierPair, hChild⟩ := (hPriorDomain child).mp hChildPrior
    exact ⟨child, coefficient, hChildPair,
      (hBefore child).mpr ⟨earlier, earlierStage, earlierEntry, hEarlier,
        hIndexTrans prior hPriorIndex earlier hEarlierPrior, hEarlierEntry, hEarlierPair, hChild⟩,
      hCoefficient⟩
  · intro name hName
    obtain ⟨prior, stage, entry, hPrior, _, he, hp, hn⟩ := (hBefore name).mp hName
    obtain ⟨_, _, hStage⟩ := booleanNameHierarchy_value_equation M A domain relation graph
      prior stage entry hMembership hSolution hPrior he hp
    exact ((hStage name).mp hn).1

/-- Every member of a stage in the internally constructed ordinal hierarchy is a hereditary
Boolean function name. -/
theorem booleanNameHierarchy_member_isHereditary
    (domain relation graph index stage entry name : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 domain)
    (hMembership : IsMembershipRelationCode M.1 domain relation)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      hierarchyStepOperation) (hIndex : M.1.mem index domain) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 index stage entry) (hName : M.1.mem name stage) :
    IsHereditaryBooleanNameCode M A name := by
  obtain ⟨before, hBefore, hStage⟩ := booleanNameHierarchy_value_equation M A domain relation graph
    index stage entry hMembership hSolution hIndex hEntry hPair
  exact booleanFunctionStage_member_isHereditary M A
    (booleanNameHierarchy_predecessorDomain_isHereditary M A domain relation graph index before
      hOrdinal hMembership hSolution hIndex hBefore) hStage hName

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion

end
