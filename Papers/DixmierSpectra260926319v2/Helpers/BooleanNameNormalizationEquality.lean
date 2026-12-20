module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEqualityStep
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula
import Mathlib.Tactic.FinCases

/-!
# Normalization preserves Boolean equality

The first-order graph of the atomic valuation detects failed normalization inside a represented
name domain. A subname-minimal failure contradicts the checked one-step equality theorem.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEqualityStep
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanStageFormula
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

local notation "Names" => InternalName A.booleanNamePreorder
local notation "value" => atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

/-- Free variables are the Boolean carrier, operation graphs, fallback code, normalization
graph, top code and original name. -/
noncomputable def normalizationGoodFormula (order : MembershipLanguage.BoundedFormula Empty 2) :
    MembershipLanguage.Formula (Fin 8) :=
  Formula.iExs (Fin 1)
    (NameRankFormula.hasRank.relabel ![Sum.inl 5, Sum.inl 7, Sum.inr 0] ⊓
      (atomicCoordinateFormula order false).relabel
        ![Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4,
          Sum.inl 7, Sum.inr 0, Sum.inl 6])

theorem normalizationGoodFormula_realizes (domain graph : M.1.Carrier)
    (hGraph : IsFunctionGraphOn M.1 domain graph) (node output : Names)
    (hLookup : HasInternalNameRank M.1 graph node.1 output.1) :
    (normalizationGoodFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
          fallback, graph, A.encode ⊤, node.1] ↔
      (value node output).1 = ⊤ := by
  simp only [normalizationGoodFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameRankFormula.hasRank_realizes]
  constructor
  · rintro ⟨w, hOther, hAtom⟩
    obtain ⟨entry, hEntry, hPair⟩ := hLookup
    obtain ⟨otherEntry, hOtherEntry, hOtherPair⟩ := hOther
    have hOutput : w 0 = output.1 := hGraph.2.2 node.1 (w 0) output.1 otherEntry entry
      hOtherEntry hEntry hOtherPair hPair
    have hCode : A.encode ⊤ = A.encode (value node output).1 :=
      (realize_atomicCoordinateFormula M A fallback A.booleanNamePreorder node output
        (A.encode ⊤) false).mp (hOutput ▸ hAtom)
    exact (A.encode_injective hCode).symm
  · intro h
    exact ⟨![output.1], hLookup,
      (realize_atomicCoordinateFormula M A fallback A.booleanNamePreorder node output
        (A.encode ⊤) false).mpr (congrArg A.encode h.symm)⟩

/-- Separation codes the failures of normalization in a represented name domain. -/
theorem zfcModel_badNormalizationSet (domain graph : M.1.Carrier) :
    ∃ bad, ∀ node, M.1.mem node bad ↔ M.1.mem node domain ∧
      ¬ (normalizationGoodFormula A.orderFormula).Realize
        ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
          fallback, graph, A.encode ⊤, node] := by
  obtain ⟨bad, hBad⟩ := M.2.separation
    (φ := NameRankFormula.asBounded (normalizationGoodFormula A.orderFormula).not)
      (params := ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
        fallback, graph, A.encode ⊤])
        domain
  refine ⟨bad, fun node ↦ ?_⟩
  have hIndex : Fin.snoc
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph, fallback, graph, A.encode ⊤] node =
      ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
        fallback, graph, A.encode ⊤, node] := by
    funext i
    fin_cases i <;> rfl
  have hReal := NameRankFormula.realize_asBounded (normalizationGoodFormula A.orderFormula).not M.1
    (Fin.snoc ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
      fallback, graph, A.encode ⊤] node)
  exact (hBad node).trans (and_congr Iff.rfl (hReal.trans (by
    rw [hIndex, Formula.realize_not])))

/-- Every value of the normalization graph has Boolean equality value one with its input. -/
theorem normalizationGraph_equality_top (domain relation graph : M.1.Carrier)
    (hClosure : IsForcingNameClosure A.booleanNamePreorder domain)
    (hRelation : IsSubnameRelationCode M domain relation)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph ![A.carrierCode]
      (normalizationStepOperation A.orderFormula))
    (node output : Names) (hNode : M.1.mem node.1 domain)
    (hLookup : HasInternalNameRank M.1 graph node.1 output.1) :
    (value node output).1 = ⊤ := by
  classical
  obtain ⟨bad, hBad⟩ := zfcModel_badNormalizationSet M A fallback domain graph
  by_contra hNot
  have hNonempty : ∃ x, M.1.mem x bad := ⟨node.1,
    (hBad node.1).mpr ⟨hNode, fun h ↦ hNot
      ((normalizationGoodFormula_realizes M A fallback domain graph hSolution.1
        node output hLookup).mp h)⟩⟩
  let J := jech_ch6_lemma6_3_definable_rank
  obtain ⟨ranks, hRanks, hJech⟩ := NameRankFormula.zfcModel_definableRankGraphOn M J domain
  obtain ⟨x, hxBad, hMinimal⟩ := zfcModel_subnameMinimum M J A.booleanNamePreorder domain ranks bad
    hClosure hRanks hJech (fun y hy ↦ ((hBad y).mp hy).1) hNonempty
  have hx := ((hBad x).mp hxBad).1
  obtain ⟨y, entry, hEntry, hPair⟩ := hSolution.1.2.1 x hx
  obtain ⟨range, hRange⟩ := zfcModel_functionGraphRange M domain graph hSolution.1
  have hHereditary := normalizationGraphRange_isHereditary M A domain relation graph range
    hSolution hRange
  let original (a : M.1.Carrier) (ha : M.1.mem a domain) : Names := ⟨a, domain, ha, hClosure⟩
  let normalized (a : M.1.Carrier) (ha : M.1.mem a range) : Names :=
    ⟨a, hereditaryName_isInternalName M A ⟨range, ha, hHereditary⟩⟩
  have hy : M.1.mem y range := (hRange y).mpr ⟨x, hx, entry, hEntry, hPair⟩
  obtain ⟨preds, restricted, hPreds, hRestriction, hStep⟩ :=
    normalizationGraph_value_step M A domain relation graph x y entry hSolution hx hEntry hPair
  have hChildDomain (old : M.1.Carrier) (b : B)
      (hOldEntry : IsNameEntry M.1 x old (A.encode b)) : M.1.mem old domain := by
    obtain ⟨e, he, hp⟩ := hOldEntry
    obtain ⟨old', c, hp', hOld, _⟩ := hClosure x hx e he
    have hSame := NameRankFormula.zfcModel_kuratowskiPair_injective M hp hp'
    rw [hSame.1]
    exact hOld
  have hEqual : (value (original x hx) (normalized y hy)).1 = ⊤ := by
    apply normalizationStep_equality_top M A fallback restricted
      (original x hx) (normalized y hy) hStep
    · intro old b hOldEntry
      have hOld := hChildDomain old b hOldEntry
      have hPred : M.1.mem old preds := (hPreds old).mpr
        ⟨hOld, (hRelation old x hOld hx).mpr ⟨A.encode b, hOldEntry⟩⟩
      obtain ⟨child, e, he, hp⟩ := hSolution.1.2.1 old hOld
      exact ⟨child, e, (hRestriction e).mpr ⟨he, old, child, hp, hPred⟩, hp⟩
    · intro old child b hOldEntry hChildLookup
      obtain ⟨e, he, hp⟩ := hChildLookup
      obtain ⟨heGraph, old', child', hp', hOldPred⟩ := (hRestriction e).mp he
      obtain ⟨rfl, rfl⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hp hp'
      have hOld := ((hPreds old).mp hOldPred).1
      have hChild : M.1.mem child range := (hRange child).mpr ⟨old, hOld, e, heGraph, hp⟩
      have hGood : (normalizationGoodFormula A.orderFormula).Realize
          ![A.carrierCode, A.infGraph, A.supGraph, A.complGraph,
            fallback, graph, A.encode ⊤, old] := by
        by_contra hFail
        exact hMinimal old (A.encode b) ((hBad old).mpr ⟨hOld, hFail⟩) hOldEntry
      exact ⟨original old hOld, normalized child hChild, rfl, rfl,
        (normalizationGoodFormula_realizes M A fallback domain graph hSolution.1
          (original old hOld) (normalized child hChild) ⟨e, heGraph, hp⟩).mp hGood⟩
  exact ((hBad x).mp hxBad).2
    ((normalizationGoodFormula_realizes M A fallback domain graph hSolution.1
      (original x hx) (normalized y hy) ⟨entry, hEntry, hPair⟩).mpr hEqual)

/-- Every closure-only Boolean name has a hereditary function-name representative with
Boolean equality value one. -/
theorem internalName_hasHereditaryEquivalent (name : Names) :
    ∃ normalized : HereditaryBooleanName M A,
      (value name ⟨normalized.1, hereditaryName_isInternalName M A normalized.2⟩).1 = ⊤ := by
  obtain ⟨domain, relation, graph, output, entry, hName, hClosure, hRelation, hSolution,
    hEntry, hPair, hHereditary⟩ := zfcModel_internalName_normalizationGraph M A name
  exact ⟨⟨output, hHereditary⟩,
    normalizationGraph_equality_top M A fallback domain relation graph hClosure hRelation hSolution
      name ⟨output, hereditaryName_isInternalName M A hHereditary⟩ hName ⟨entry, hEntry, hPair⟩⟩

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality

end
