module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
import Mathlib.Tactic.FinCases

/-!
# Normalization along internal subnames

The exact subname relation is internally well-founded on a represented closed name domain.
Recursion of the operation that joins coefficients produces a graph whose range is a hereditary
domain of Boolean function names.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

/-- The represented relation has an edge from each direct subname to its parent. -/
@[expose] def IsSubnameRelationCode (domain relation : M.1.Carrier) : Prop :=
  ∀ child parent, M.1.mem child domain → M.1.mem parent domain →
    (InternalRelation M.1 relation child parent ↔ ∃ c, IsNameEntry M.1 parent child c)

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private noncomputable def subnameEdgeFormula : MembershipLanguage.Formula (Fin 2) :=
  Formula.iExs (Fin 3)
    (membershipSymbol.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)) ⊓
      membershipSymbol.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)) ⊓
      NameFormula.kuratowskiPair.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl 1] ⊓
      entryFormula.relabel ![Sum.inr 1, Sum.inr 0, Sum.inr 2])

private theorem subnameEdgeFormula_realizes (domain edge : M.1.Carrier) :
    subnameEdgeFormula.Realize ![domain, edge] ↔ ∃ child parent c,
      M.1.mem child domain ∧ M.1.mem parent domain ∧ IsKuratowskiPair M.1 child parent edge ∧
        IsNameEntry M.1 parent child c := by
  simp only [subnameEdgeFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameFormula.kuratowskiPair_realizes, entryFormula_realizes, and_assoc]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, w 2, hw⟩,
    fun ⟨child, parent, c, h⟩ ↦ ⟨![child, parent, c], h⟩⟩

theorem zfcModel_subnameRelationCode (domain : M.1.Carrier) :
    ∃ relation, IsSubnameRelationCode M domain relation ∧ IsRelationCodeOn M.1 domain relation := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct M domain
  obtain ⟨relation, hRelation⟩ := M.2.separation
    (φ := NameRankFormula.asBounded subnameEdgeFormula) (params := ![domain]) product
  have hFormula (edge : M.1.Carrier) :
      M.1.realizesBounded (NameRankFormula.asBounded subnameEdgeFormula) (Fin.snoc ![domain] edge) ↔
        subnameEdgeFormula.Realize ![domain, edge] := by
    change (NameRankFormula.asBounded subnameEdgeFormula).Realize (fun e ↦ nomatch e)
      (Fin.snoc ![domain] edge) ↔ _
    have hIndex : Fin.snoc ![domain] edge = ![domain, edge] := by
      funext i
      fin_cases i <;> rfl
    exact (NameRankFormula.realize_asBounded subnameEdgeFormula M.1 _).trans (by rw [hIndex])
  have hEdge (edge : M.1.Carrier) : M.1.mem edge relation ↔ ∃ child parent c,
      M.1.mem child domain ∧ M.1.mem parent domain ∧ IsKuratowskiPair M.1 child parent edge ∧
        IsNameEntry M.1 parent child c := by
    constructor
    · intro h
      exact (subnameEdgeFormula_realizes M domain edge).mp
        ((hFormula edge).mp ((hRelation edge).mp h).2)
    · rintro ⟨child, parent, c, hc, hp, hPair, hEntry⟩
      exact (hRelation edge).mpr ⟨(hProduct edge).mpr ⟨child, parent, hc, hp, hPair⟩,
        (hFormula edge).mpr ((subnameEdgeFormula_realizes M domain edge).mpr
          ⟨child, parent, c, hc, hp, hPair, hEntry⟩)⟩
  refine ⟨relation, ?_, ?_⟩
  · intro child parent hc hp
    constructor
    · rintro ⟨edge, he, hPair⟩
      obtain ⟨child', parent', c, _, _, hPair', hEntry⟩ := (hEdge edge).mp he
      obtain ⟨rfl, rfl⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hPair'
      exact ⟨c, hEntry⟩
    · rintro ⟨c, hEntry⟩
      obtain ⟨edge, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M child parent
      exact ⟨edge, (hEdge edge).mpr ⟨child, parent, c, hc, hp, hPair, hEntry⟩, hPair⟩
  · intro edge he
    obtain ⟨child, parent, _, hc, hp, hPair, _⟩ := (hEdge edge).mp he
    exact ⟨child, parent, hc, hp, hPair⟩

/-- A subname-minimal member of each represented subset witnesses internal well-foundedness. -/
theorem subnameRelation_internallyWellFounded (J : DefinableRank)
    (domain ranks relation : M.1.Carrier)
    (hClosure : IsForcingNameClosure A.booleanNamePreorder domain)
    (hRanks : IsInternalNameRankGraph M.1 domain ranks)
    (hJech : IsJechDefinableRankGraphOn M J domain ranks)
    (hRelation : IsSubnameRelationCode M domain relation) :
    IsInternallyWellFounded M.1 domain relation := by
  intro D hSubset hNonempty
  obtain ⟨x, hx, hMinimal⟩ := zfcModel_subnameMinimum M J A.booleanNamePreorder domain ranks D
    hClosure hRanks hJech hSubset hNonempty
  refine ⟨x, hx, fun y hy hEdge ↦ ?_⟩
  obtain ⟨c, hEntry⟩ := (hRelation y x (hSubset y hy) (hSubset x hx)).mp hEdge
  exact hMinimal y c hy hEntry

/-- Recursion of the normalization operation on a represented closed Boolean-name domain. -/
theorem zfcModel_normalization_recursion (domain : M.1.Carrier)
    (hClosure : IsForcingNameClosure A.booleanNamePreorder domain) :
    ∃ relation, IsSubnameRelationCode M domain relation ∧ IsRelationCodeOn M.1 domain relation ∧
      IsInternallyWellFounded M.1 domain relation ∧
      ∃! graph, IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
        (normalizationStepOperation A.orderFormula) := by
  let J := jech_ch6_lemma6_3_definable_rank
  obtain ⟨ranks, hRanks, hJech⟩ := NameRankFormula.zfcModel_definableRankGraphOn M J domain
  obtain ⟨relation, hRelation, hOn⟩ := zfcModel_subnameRelationCode M domain
  have hWF := subnameRelation_internallyWellFounded M A J domain ranks relation
    hClosure hRanks hJech hRelation
  exact ⟨relation, hRelation, hOn, hWF,
    jech_ch6_theorem6_11_model_relative M domain relation ![A.carrierCode]
      (normalizationStepOperation A.orderFormula) hOn hWF
        (normalizationStepOperation_totalFunctional M A)⟩

/-- Replacement codes the range of a represented total function graph. -/
theorem zfcModel_functionGraphRange (domain graph : M.1.Carrier)
    (hGraph : IsFunctionGraphOn M.1 domain graph) :
    ∃ range, ∀ y, M.1.mem y range ↔ ∃ x, M.1.mem x domain ∧ HasInternalNameRank M.1 graph x y := by
  have hUnique (x : M.1.Carrier) (hx : M.1.mem x domain) :
      ∃! y, NameRankFormula.hasRank.Realize ![graph, x, y] := by
    obtain ⟨y, entry, hEntry, hPair⟩ := hGraph.2.1 x hx
    refine ⟨y, (NameRankFormula.hasRank_realizes M.1 graph x y).mpr ⟨entry, hEntry, hPair⟩, ?_⟩
    intro z hz
    obtain ⟨otherEntry, hOtherEntry, hOtherPair⟩ :=
      (NameRankFormula.hasRank_realizes M.1 graph x z).mp hz
    exact hGraph.2.2 x z y otherEntry entry hOtherEntry hEntry hOtherPair hPair
  obtain ⟨range, hRange⟩ := zfcModel_replacementImageWithParameter M NameRankFormula.hasRank
    graph domain hUnique
  refine ⟨range, fun y ↦ (hRange y).trans ?_⟩
  exact exists_congr (fun x ↦ and_congr Iff.rfl (NameRankFormula.hasRank_realizes M.1 graph x y))

/-- Read a recursive normalization output using its exact predecessor restriction. -/
theorem normalizationGraph_value_step (domain relation graph node output entry : M.1.Carrier)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      (normalizationStepOperation A.orderFormula))
    (hNode : M.1.mem node domain) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 node output entry) :
    ∃ preds restricted, (∀ y, M.1.mem y preds ↔
      M.1.mem y domain ∧ InternalRelation M.1 relation y node) ∧
      IsGraphRestriction M.1 graph preds restricted ∧
        IsNormalizationStep M A restricted node output := by
  obtain ⟨preds, restricted, value, stepEntry, hPreds, hRestriction, hStepEntry, hStepPair, hOp⟩ :=
    hSolution.2 node hNode
  have hValue := hSolution.1.2.2 node value output stepEntry entry hStepEntry hEntry hStepPair hPair
  subst value
  exact ⟨preds, restricted, hPreds, hRestriction,
    (normalizationStepOperation_realizes M A restricted node output).mp hOp⟩

/-- The range of a recursive normalization graph is a hereditary domain of function names. -/
theorem normalizationGraphRange_isHereditary (domain relation graph range : M.1.Carrier)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      (normalizationStepOperation A.orderFormula))
    (hRange : ∀ y, M.1.mem y range ↔ ∃ x, M.1.mem x domain ∧ HasInternalNameRank M.1 graph x y) :
    IsHereditaryNameDomain M A range := by
  have hStepFor (output : M.1.Carrier) (hOutput : M.1.mem output range) :
      ∃ node preds restricted, M.1.mem node domain ∧
        (∀ y, M.1.mem y preds ↔ M.1.mem y domain ∧ InternalRelation M.1 relation y node) ∧
        IsGraphRestriction M.1 graph preds restricted ∧
        IsNormalizationStep M A restricted node output := by
    obtain ⟨node, hNode, entry, hEntry, hPair⟩ := (hRange output).mp hOutput
    obtain ⟨preds, restricted, hPreds, hRestriction, hStep⟩ :=
      normalizationGraph_value_step M A domain relation graph node output entry
        hSolution hNode hEntry hPair
    exact ⟨node, preds, restricted, hNode, hPreds, hRestriction, hStep⟩
  constructor
  · intro output hOutput entry hEntry
    obtain ⟨node, preds, restricted, _, hPreds, hRestriction, hStep⟩ := hStepFor output hOutput
    obtain ⟨child, ⟨b, old, oldEntry, lookup, _, _, hLookup, hLookupPair⟩, hPair⟩ :=
      (hStep entry).mp hEntry
    obtain ⟨hLookupGraph, old', child', hLookupPair', hOldPred⟩ := (hRestriction lookup).mp hLookup
    obtain ⟨rfl, rfl⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hLookupPair hLookupPair'
    refine ⟨child, A.encode (normalizedCoefficient M A restricted node child), hPair, ?_, ?_⟩
    · exact (hRange child).mpr ⟨old, ((hPreds old).mp hOldPred).1,
        lookup, hLookupGraph, hLookupPair⟩
    · exact (A.encode_mem_iff _).mpr ⟨_, rfl⟩
  · intro output hOutput
    obtain ⟨_, _, _, _, _, _, hStep⟩ := hStepFor output hOutput
    exact normalizationStep_isFunction M A hStep

/-- Every name has a represented normalization graph with an output in the hereditary carrier. -/
theorem zfcModel_internalName_normalizationGraph (name : InternalName A.booleanNamePreorder) :
    ∃ domain relation graph output entry, M.1.mem name.1 domain ∧
      IsForcingNameClosure A.booleanNamePreorder domain ∧ IsSubnameRelationCode M domain relation ∧
      IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
        (normalizationStepOperation A.orderFormula) ∧
      M.1.mem entry graph ∧ IsKuratowskiPair M.1 name.1 output entry ∧
        IsHereditaryBooleanNameCode M A output := by
  obtain ⟨domain, hName, hClosure⟩ := name.2
  obtain ⟨relation, hRelation, _, _, graph, hSolution, _⟩ :=
    zfcModel_normalization_recursion M A domain hClosure
  obtain ⟨range, hRange⟩ := zfcModel_functionGraphRange M domain graph hSolution.1
  obtain ⟨output, entry, hEntry, hPair⟩ := hSolution.1.2.1 name.1 hName
  exact ⟨domain, relation, graph, output, entry, hName, hClosure, hRelation, hSolution,
    hEntry, hPair,
    range, (hRange output).mpr ⟨name.1, hName, entry, hEntry, hPair⟩,
      normalizationGraphRange_isHereditary M A domain relation graph range hSolution hRange⟩

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion

end
