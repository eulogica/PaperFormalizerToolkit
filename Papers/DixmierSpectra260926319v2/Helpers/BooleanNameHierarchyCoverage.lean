module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
public import Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
import Mathlib.Tactic.FinCases

/-!
# Hereditary names occur in internal hierarchy stages

A represented set of counterexamples has a subname-minimal member. Its children already occur
at their rank stages, so the full function-stage equation contains that member as well.
-/

public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoverage

open FirstOrder FirstOrder.Language
open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B] (A : MCompleteBooleanAlgebra M B)

private theorem comp_cons (f : α → β) (a : α) (as : Fin n → α) :
    f ∘ Matrix.vecCons a as = Matrix.vecCons (f a) (f ∘ as) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem comp_nil (f : α → β) : f ∘ (![] : Fin 0 → α) = ![] :=
  funext (fun i ↦ Fin.elim0 i)

private noncomputable def uncoveredNameFormula : MembershipLanguage.Formula (Fin 3) :=
  Formula.iExs (Fin 2)
    (NameRankFormula.hasRank.relabel ![Sum.inl 0, Sum.inl 2, Sum.inr 0] ⊓
      NameRankFormula.hasRank.relabel ![Sum.inl 1, Sum.inr 0, Sum.inr 1] ⊓
      (membershipSymbol.formula₂ (Term.var (Sum.inl 2)) (Term.var (Sum.inr 1))).not)

private theorem uncoveredNameFormula_realizes (ranks stages name : M.1.Carrier) :
    uncoveredNameFormula.Realize ![ranks, stages, name] ↔ ∃ rank stage,
      HasInternalNameRank M.1 ranks name rank ∧ HasInternalNameRank M.1 stages rank stage ∧
        ¬ M.1.mem name stage := by
  simp only [uncoveredNameFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel₂, Formula.realize_relabel, Term.realize_var,
    MembershipModel.relMap_membership, comp_cons, comp_nil, Sum.elim_inl, Sum.elim_inr,
    NameRankFormula.hasRank_realizes, and_assoc]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, w 1, hw⟩, fun ⟨r, s, h⟩ ↦ ⟨![r, s], h⟩⟩

/-- Separation forms the names whose rank-indexed stage omits them. -/
theorem zfcModel_uncoveredNameSet (names ranks stages : M.1.Carrier) :
    ∃ bad, ∀ name, M.1.mem name bad ↔ M.1.mem name names ∧ ∃ rank stage,
      HasInternalNameRank M.1 ranks name rank ∧ HasInternalNameRank M.1 stages rank stage ∧
        ¬ M.1.mem name stage := by
  obtain ⟨bad, hBad⟩ := M.2.separation
    (φ := NameRankFormula.asBounded uncoveredNameFormula) (params := ![ranks, stages]) names
  refine ⟨bad, fun name ↦ ?_⟩
  have hIndex : Fin.snoc ![ranks, stages] name = ![ranks, stages, name] := by
    funext i
    fin_cases i <;> rfl
  have hReal : M.1.realizesBounded (NameRankFormula.asBounded uncoveredNameFormula)
      (Fin.snoc ![ranks, stages] name) ↔ uncoveredNameFormula.Realize ![ranks, stages, name] := by
    change (NameRankFormula.asBounded uncoveredNameFormula).Realize (fun e ↦ nomatch e)
      (Fin.snoc ![ranks, stages] name) ↔ _
    exact (NameRankFormula.realize_asBounded uncoveredNameFormula M.1 _).trans (by rw [hIndex])
  exact (hBad name).trans (and_congr Iff.rfl
    (hReal.trans (uncoveredNameFormula_realizes M ranks stages name)))

/-- In a hierarchy containing every assigned rank, each member of a hereditary domain belongs
to the stage at its rank. -/
theorem hereditaryDomain_covered_by_stages (J : DefinableRank)
    (names ranks indices relation graph : M.1.Carrier)
    (hNames : IsHereditaryNameDomain M A names)
    (hRanks : IsInternalNameRankGraph M.1 names ranks)
    (hJech : IsJechDefinableRankGraphOn M J names ranks)
    (hBound : ∀ name rank, M.1.mem name names → HasInternalNameRank M.1 ranks name rank →
      M.1.mem rank indices)
    (hMembership : IsMembershipRelationCode M.1 indices relation)
    (hSolution : IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
      hierarchyStepOperation) :
    ∀ name rank stage entry, M.1.mem name names → HasInternalNameRank M.1 ranks name rank →
      M.1.mem entry graph → IsKuratowskiPair M.1 rank stage entry → M.1.mem name stage := by
  classical
  obtain ⟨bad, hBad⟩ := zfcModel_uncoveredNameSet M names ranks graph
  intro name rank stage entry hName hRank hEntry hPair
  by_contra hNot
  have hNonempty : ∃ x, M.1.mem x bad :=
    ⟨name, (hBad name).mpr ⟨hName, rank, stage, hRank, ⟨entry, hEntry, hPair⟩, hNot⟩⟩
  obtain ⟨x, hx, hMinimal⟩ := zfcModel_subnameMinimum M J A.booleanNamePreorder names ranks bad
    hNames.1 hRanks hJech (fun y hy ↦ ((hBad y).mp hy).1) hNonempty
  obtain ⟨hxNames, rx, sx, hRX, hStageLookup, hNotX⟩ := (hBad x).mp hx
  obtain ⟨stageEntry, hStageEntry, hStagePair⟩ := hStageLookup
  obtain ⟨before, hBefore, hStage⟩ := booleanNameHierarchy_value_equation M A
    indices relation graph rx sx stageEntry hMembership hSolution
      (hBound x rx hxNames hRX) hStageEntry hStagePair
  apply hNotX
  apply (hStage x).mpr
  refine ⟨hNames.2 x hxNames, ?_⟩
  intro nameEntry hNameEntry
  obtain ⟨child, coefficient, hChildPair, hChildNames, hCoefficient⟩ :=
    hNames.1 x hxNames nameEntry hNameEntry
  obtain ⟨rc, rx', hRC, hRX', hLower⟩ := zfcModel_internalNameEntry_rankStrictlyLowers M J
    A.booleanNamePreorder names ranks hNames.1 hRanks hJech
      x child coefficient nameEntry hxNames hNameEntry hChildPair
  have hRankEq : rx' = rx := ExistsUnique.unique (hRanks.2 x hxNames) hRX' hRX
  subst rx'
  have hChildIndex := hBound child rc hChildNames hRC
  obtain ⟨childStage, childEntry, hChildEntry, hChildStagePair⟩ := hSolution.1.2.1 rc hChildIndex
  have hChildInStage : M.1.mem child childStage := by
    by_contra hChildNot
    have hChildBad : M.1.mem child bad := (hBad child).mpr
      ⟨hChildNames, rc, childStage, hRC, ⟨childEntry, hChildEntry, hChildStagePair⟩, hChildNot⟩
    exact hMinimal child coefficient hChildBad ⟨nameEntry, hNameEntry, hChildPair⟩
  exact ⟨child, coefficient, hChildPair,
    (hBefore child).mpr ⟨rc, childStage, childEntry, hChildIndex, hLower,
      hChildEntry, hChildStagePair, hChildInStage⟩, hCoefficient⟩

private theorem rankLookup_realizes (J : DefinableRank) (names ranks name rank : M.1.Carrier)
    (hJech : IsJechDefinableRankGraphOn M J names ranks)
    (hRank : HasInternalNameRank M.1 ranks name rank) : J.formula.Realize ![name, rank] := by
  obtain ⟨entry, hEntry, hPair⟩ := hRank
  obtain ⟨name', rank', _, hValue, hPair'⟩ := (hJech entry).mp hEntry
  obtain ⟨rfl, rfl⟩ := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hPair'
  exact hValue

/-- Membership in a stage of the represented ordinal hierarchy. -/
@[expose] def IsHierarchyBooleanNameCode (name : M.1.Carrier) : Prop :=
  ∃ indices relation graph index stage entry,
    IsMembershipOrdinal M.1 indices ∧ IsMembershipRelationCode M.1 indices relation ∧
      IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
        hierarchyStepOperation ∧
      M.1.mem index indices ∧ M.1.mem entry graph ∧
        IsKuratowskiPair M.1 index stage entry ∧ M.1.mem name stage

/-- A hereditary name appears at its rank in a hierarchy on the rank of its closure domain. -/
theorem hereditaryName_isHierarchyName {name : M.1.Carrier}
    (hName : IsHereditaryBooleanNameCode M A name) : IsHierarchyBooleanNameCode M A name := by
  obtain ⟨names, hNameNames, hNames⟩ := hName
  let J := jech_ch6_lemma6_3_definable_rank
  obtain ⟨ranks, hRanks, hJech⟩ := NameRankFormula.zfcModel_definableRankGraphOn M J names
  obtain ⟨indices, hIndices, _⟩ := J.unique_value M names
  have hOrdinal := JechRankDefinable.ordinal_value_isMembershipOrdinal M J names indices hIndices
  have hBound (x r : M.1.Carrier) (hx : M.1.mem x names)
      (hr : HasInternalNameRank M.1 ranks x r) : M.1.mem r indices :=
    J.lowers_membership M names x indices r hx hIndices
      (rankLookup_realizes M J names ranks x r hJech hr)
  obtain ⟨relation, hMembership, _, _, graph, hSolution, _⟩ :=
    zfcModel_booleanNameHierarchy_recursion M A indices
  obtain ⟨rank, hRank, _⟩ := hRanks.2 name hNameNames
  have hIndex := hBound name rank hNameNames hRank
  obtain ⟨stage, entry, hEntry, hPair⟩ := hSolution.1.2.1 rank hIndex
  exact ⟨indices, relation, graph, rank, stage, entry, hOrdinal, hMembership, hSolution,
    hIndex, hEntry, hPair,
    hereditaryDomain_covered_by_stages M A J names ranks indices relation graph
      hNames hRanks hJech hBound hMembership hSolution name rank stage entry
        hNameNames hRank hEntry hPair⟩

/-- The ordinal hierarchy and hereditary-function presentation have exactly the same names. -/
theorem hierarchyName_iff_hereditaryName (name : M.1.Carrier) :
    IsHierarchyBooleanNameCode M A name ↔ IsHereditaryBooleanNameCode M A name := by
  constructor
  · rintro ⟨indices, relation, graph, index, stage, entry, hOrdinal, hMembership, hSolution,
      hIndex, hEntry, hPair, hName⟩
    exact booleanNameHierarchy_member_isHereditary M A indices relation graph index stage entry name
      hOrdinal hMembership hSolution hIndex hEntry hPair hName
  · exact hereditaryName_isHierarchyName M A

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoverage

end
