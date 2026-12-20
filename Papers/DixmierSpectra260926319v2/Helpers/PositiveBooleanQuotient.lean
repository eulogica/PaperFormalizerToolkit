module

public import Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationRecursion

/-!
# Positive and full Boolean-name quotients

The normalization that omits zero coefficients preserves Boolean equality. Every full name has
a positive representative, so the existing positive-condition quotient embedding is surjective.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanQuotient

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationStep
open Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanNormalizationRecursion
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationFibers
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationRecursion
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEqualityStep
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameNormalizationEquality
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanQuotient
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanTripleMinimum
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanGlobalValue
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanReflexivity
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotient
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.CorazzaForcing.BooleanNameFormula
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
open Toolkit.Foundations.SetTheory.JechRank

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B) (fallback : M.1.Carrier)

local notation "Names" => InternalName A.booleanNamePreorder
local notation "PositiveNames" => InternalName A.forcingPreorder
local notation "value" => atomicBooleanValuationOfNames M A fallback A.booleanNamePreorder

theorem positiveNormalizationStep_equality_top (previous : M.1.Carrier) (node output : Names)
    (hStep : IsPositiveNormalizationStep M A previous node.1 output.1)
    (hTotal : ∀ old (b : B), IsNameEntry M.1 node.1 old (A.encode b) →
      ∃ child, HasInternalNameRank M.1 previous old child)
    (hValues : ∀ old child (b : B), IsNameEntry M.1 node.1 old (A.encode b) →
      HasInternalNameRank M.1 previous old child →
      ∃ s t : Names, s.1 = old ∧ t.1 = child ∧ (value s t).1 = ⊤) :
    (value node output).1 = ⊤ := by
  apply atomicEquality_eq_top_of_entry_bounds M A fallback node output
  · intro old b hOldEntry
    by_cases hb : b = ⊥
    · rw [hb]
      exact bot_le
    obtain ⟨child, hLookup⟩ := hTotal old.1 b hOldEntry
    obtain ⟨s, t, hs, ht, hEqual⟩ := hValues old.1 child b hOldEntry hLookup
    have hsEq : s = old := Subtype.ext hs
    subst s
    have hFiber : IsNormalizationCoefficient M previous node.1 child (A.encode b) := by
      obtain ⟨entry, hEntry, hPair⟩ := hOldEntry
      obtain ⟨lookup, hLookupEntry, hLookupPair⟩ := hLookup
      exact ⟨old.1, entry, lookup, hEntry, hPair, hLookupEntry, hLookupPair⟩
    let c := normalizedCoefficient M A previous node.1 child
    have hBC : b ≤ c := normalizationCoefficient_le_join M A previous node.1 child b hFiber
    have hNonzero : c ≠ ⊥ := fun hc ↦ hb (le_bot_iff.mp (hc ▸ hBC))
    obtain ⟨entry, hPair⟩ := NameRankFormula.zfcModel_kuratowskiPair_exists M child (A.encode c)
    have hEntry : IsNameEntry M.1 output.1 t.1 (A.encode c) := by
      rw [ht]
      exact ⟨entry, (hStep entry).mpr ⟨child, ⟨b, hFiber⟩, hNonzero, hPair⟩, hPair⟩
    have hC := atomicMembership_coefficient_inf_le M A fallback A.booleanNamePreorder
      old output t c hEntry
    rw [hEqual, inf_top_eq] at hC
    exact hBC.trans hC
  · intro child c hOutputEntry
    obtain ⟨entry, hEntry, hPair⟩ := hOutputEntry
    obtain ⟨child', _, _, hNormalizedPair⟩ := (hStep entry).mp hEntry
    obtain ⟨hChild, hCoefficient⟩ :=
      NameRankFormula.zfcModel_kuratowskiPair_injective M hNormalizedPair hPair
    have hC : normalizedCoefficient M A previous node.1 child' = c :=
      A.encode_injective hCoefficient
    rw [← hC]
    apply (normalizedCoefficient_le_iff M A previous node.1 child' _).mpr
    intro b hFiber
    obtain ⟨old, oldEntry, lookup, hOldEntry, hOldPair, hLookupEntry, hLookupPair⟩ := hFiber
    have hOld : IsNameEntry M.1 node.1 old (A.encode b) := ⟨oldEntry, hOldEntry, hOldPair⟩
    obtain ⟨s, t, hs, ht, hEqual⟩ := hValues old child' b hOld ⟨lookup, hLookupEntry, hLookupPair⟩
    have htEq : t = child := Subtype.ext (ht.trans hChild)
    subst t
    have hOriginal : IsNameEntry M.1 node.1 s.1 (A.encode b) := by
      rw [hs]
      exact hOld
    have hC' := atomicMembership_coefficient_inf_le M A fallback A.booleanNamePreorder
      child node s b hOriginal
    have hSym : (value child s).1 = ⊤ :=
      (atomicBooleanValuationOfNames_equality_symm M A fallback A.booleanNamePreorder child s).trans
        hEqual
    rw [hSym, inf_top_eq] at hC'
    exact hC'

theorem positiveNormalizationGraph_equality_top (domain relation graph : M.1.Carrier)
    (hClosure : IsForcingNameClosure A.booleanNamePreorder domain)
    (hRelation : IsSubnameRelationCode M domain relation)
    (hSolution : IsModelRelativeRecursionSolution M domain relation graph
      ![A.carrierCode, A.encode ⊥] (positiveNormalizationStepOperation A.orderFormula))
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
  have hHereditary := positiveNormalizationGraphRange_isHereditary M A
    domain relation graph range hSolution hRange
  let original (a : M.1.Carrier) (ha : M.1.mem a domain) : Names := ⟨a, domain, ha, hClosure⟩
  let normalized (a : M.1.Carrier) (ha : M.1.mem a range) : Names :=
    ⟨a, hereditaryName_isInternalName M A ⟨range, ha, hHereditary⟩⟩
  have hy : M.1.mem y range := (hRange y).mpr ⟨x, hx, entry, hEntry, hPair⟩
  obtain ⟨preds, restricted, hPreds, hRestriction, hStep⟩ :=
    positiveNormalizationGraph_value_step M A domain relation graph x y entry
      hSolution hx hEntry hPair
  have hChildDomain (old : M.1.Carrier) (b : B)
      (hOldEntry : IsNameEntry M.1 x old (A.encode b)) : M.1.mem old domain := by
    obtain ⟨e, he, hp⟩ := hOldEntry
    obtain ⟨old', c, hp', hOld, _⟩ := hClosure x hx e he
    have hSame := NameRankFormula.zfcModel_kuratowskiPair_injective M hp hp'
    rw [hSame.1]
    exact hOld
  have hEqual : (value (original x hx) (normalized y hy)).1 = ⊤ := by
    apply positiveNormalizationStep_equality_top M A fallback restricted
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

/-- Every full Boolean name is equivalent to a name whose coefficients are all positive. -/
theorem internalName_hasPositiveEquivalent (name : Names) :
    ∃ positive : PositiveNames,
      (value name (nameOfConditionsSubset M A.forcingPreorder A.booleanNamePreorder
        (positiveConditions_subset_full M A) positive)).1 = ⊤ := by
  obtain ⟨domain, relation, graph, output, entry, hName, hClosure, hRelation, hSolution,
    hEntry, hPair, hPositive⟩ := zfcModel_internalName_positiveNormalizationGraph M A name
  let positive : PositiveNames := ⟨output, hPositive⟩
  let full := nameOfConditionsSubset M A.forcingPreorder A.booleanNamePreorder
    (positiveConditions_subset_full M A) positive
  exact ⟨positive, positiveNormalizationGraph_equality_top M A fallback domain relation graph
    hClosure hRelation hSolution name full hName ⟨entry, hEntry, hPair⟩⟩

variable (U : MBooleanUltrafilter M A)

/-- The previously constructed positive-condition quotient embedding is surjective. -/
theorem positiveQuotientEmbedding_surjective :
    Function.Surjective (positiveQuotientEmbedding M A fallback U) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro name
  obtain ⟨positive, hEqual⟩ := internalName_hasPositiveEquivalent M A fallback name
  refine ⟨nameClass M A fallback A.forcingPreorder U positive, ?_⟩
  have hClasses := (nameClass_eq_iff M A fallback A.booleanNamePreorder U name
    (nameOfConditionsSubset M A.forcingPreorder A.booleanNamePreorder
      (positiveConditions_subset_full M A) positive)).mpr (hEqual.symm ▸ U.top_mem)
  exact hClasses.symm

/-- Positive-condition and full Boolean-name quotients are isomorphic membership structures. -/
noncomputable def positiveFullQuotientStructureEquiv :
    MembershipLanguage.Equiv (quotientModel M A fallback A.forcingPreorder U).Carrier
      (quotientModel M A fallback A.booleanNamePreorder U).Carrier where
  toEquiv := Equiv.ofBijective (positiveQuotientEmbedding M A fallback U)
    ⟨(positiveQuotientEmbedding M A fallback U).injective,
      positiveQuotientEmbedding_surjective M A fallback U⟩
  map_fun' := by
    intro n f
    cases f
  map_rel' := by
    intro n r xs
    cases n with
    | zero => cases r
    | succ n =>
      cases n with
      | zero => cases r
      | succ n =>
        cases n with
        | zero =>
          cases r
          exact positiveQuotientEmbedding_mem_iff M A fallback U (xs 0) (xs 1)
        | succ n => cases r

/-- The positive-condition quotient is also isomorphic to the hereditary function-name quotient. -/
noncomputable def positiveHereditaryQuotientStructureEquiv :
    MembershipLanguage.Equiv (quotientModel M A fallback A.forcingPreorder U).Carrier
      (hereditaryQuotientModel M A fallback U).Carrier :=
  FirstOrder.Language.Equiv.comp (hereditaryQuotientStructureEquiv M A fallback U).symm
    (positiveFullQuotientStructureEquiv M A fallback U)

open Papers.DixmierSpectra260926319v2.IterationData.GenericQuotientInterface (membershipModel)
open Papers.DixmierSpectra260926319v2.Helpers.AtomicBooleanQuotientExtensionality
  (booleanGenericQuotient_mem_iff)

/-- The constructed forcing quotient has the membership structure of the direct positive
quotient. -/
noncomputable def forcingPositiveQuotientStructureEquiv (V : MGenericUltrafilter M A) :
    MembershipLanguage.Equiv (membershipModel (booleanGenericQuotient M A fallback V)).Carrier
      (quotientModel M A fallback A.forcingPreorder V.1).Carrier where
  toEquiv := Equiv.refl _
  map_fun' := by
    intro n f
    cases f
  map_rel' := by
    intro n r xs
    cases n with
    | zero => cases r
    | succ n =>
      cases n with
      | zero => cases r
      | succ n =>
        cases n with
        | zero =>
          cases r
          exact (booleanGenericQuotient_mem_iff M A V fallback (xs 0) (xs 1)).symm
        | succ n => cases r

/-- PaperFormalizer's constructed generic quotient is isomorphic to the function-name quotient. -/
noncomputable def forcingHereditaryQuotientStructureEquiv (V : MGenericUltrafilter M A) :
    MembershipLanguage.Equiv (membershipModel (booleanGenericQuotient M A fallback V)).Carrier
      (hereditaryQuotientModel M A fallback V.1).Carrier :=
  FirstOrder.Language.Equiv.comp (positiveHereditaryQuotientStructureEquiv M A fallback V.1)
    (forcingPositiveQuotientStructureEquiv M A fallback V)

end Papers.DixmierSpectra260926319v2.Helpers.PositiveBooleanQuotient

end
