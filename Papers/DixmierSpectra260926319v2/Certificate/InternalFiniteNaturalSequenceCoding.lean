module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteNaturalFoldDecoder
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalIndexFamilies
import Mathlib.Tactic.FinCases

/-!
# Coding represented finite sequences of model naturals

A finite sequence is coded by the triangular pair code of its length and
its last fold value. Exact domains determine the length. Pair injectivity
recovers the length and fold value, and the fold decoder recovers the source.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_unique
    zfcModel_kuratowskiPair_injective)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

/-- The code pairs the sequence length with its fold value at that length. -/
def IsInternalFiniteNaturalSequenceCode (M : MembershipModel)
    (omega zero source code : M.Carrier) : Prop :=
  ∃ n last pair : M.Carrier,
    M.mem n omega ∧ IsInternalSequenceIn M n omega source ∧
      IsInternalFiniteRecursionPrefixValue M internalFiniteNaturalFoldStepFormula
        ![omega, zero, source] omega zero zero n last ∧
      M.IsKuratowskiPair n last pair ∧ IsInternalNaturalPairCode M omega zero pair code

/-- The membership-language formula for the code of a represented finite sequence. -/
@[no_expose] noncomputable def internalFiniteNaturalSequenceCodeFormula {α : Type*}
    (omega zero source code : α) : MembershipLanguage.Formula α :=
  exOne fun liftLength n => exOne fun liftLast last => exOne fun liftPair pair =>
    let liftOld := liftPair ∘ liftLast ∘ liftLength
    let n' := liftPair (liftLast n)
    let last' := liftPair last
    let omega' := liftOld omega
    let zero' := liftOld zero
    let source' := liftOld source
    memAt n' omega' ⊓
      (internalFunctionGraphIntoFormula n' omega' source' ⊓
        (recursionPrefixValueAt internalFiniteNaturalFoldStepFormula ![omega', zero', source']
            omega' zero' zero' n' last' ⊓
          (pairAt n' last' pair ⊓ naturalPairCodeAt omega' zero' pair (liftOld code))))

private theorem finiteNaturalSequenceCode_comp_params {α β : Type*}
    (v : α → β) (a b c : α) :
    v ∘ (![a, b, c] : Fin 3 → α) = ![v a, v b, v c] := by
  funext i
  fin_cases i <;> rfl

theorem internalFiniteNaturalSequenceCodeFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (omega zero source code : α) :
    (internalFiniteNaturalSequenceCodeFormula omega zero source code).Realize v ↔
      IsInternalFiniteNaturalSequenceCode M (v omega) (v zero) (v source) (v code) := by
  simp only [internalFiniteNaturalSequenceCodeFormula, IsInternalFiniteNaturalSequenceCode,
    realize_exOne M, Formula.realize_inf, realize_memAt M, internalFunctionGraphIntoFormula_realizes M,
    recursionPrefixValueAt_realizes M, realize_pairAt M, naturalPairCodeAt_realizes M,
    finiteNaturalSequenceCode_comp_params, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    IsInternalFunctionGraphInto, IsInternalSequenceIn]

private theorem finiteNaturalSequence_domain_eq (Z : ZFCModel)
    {left right source : Z.1.Carrier} (hLeft : IsFunctionGraphOn Z.1 left source)
    (hRight : IsFunctionGraphOn Z.1 right source) : left = right := by
  have subset {d e : Z.1.Carrier} (hD : IsFunctionGraphOn Z.1 d source)
      (hE : IsFunctionGraphOn Z.1 e source) (i : Z.1.Carrier) (hi : Z.1.mem i d) :
      Z.1.mem i e := by
    obtain ⟨a, entry, hEntry, hPair⟩ := hD.2.1 i hi
    obtain ⟨j, b, hj, hPair'⟩ := hE.1 entry hEntry
    have hEq : j = i := (zfcModel_kuratowskiPair_injective Z hPair' hPair).1
    exact hEq ▸ hj
  exact Z.2.extensionality left right fun i => ⟨subset hLeft hRight i, subset hRight hLeft i⟩

/-- Replacement collects the exact codes into a represented injection of the finite sequences. -/
theorem zfcModel_internalFiniteNaturalSequenceInjection (Z : ZFCModel)
    {omega zero family : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hFamily : IsInternalFiniteNaturalSequenceFamily Z.1 omega family) :
    ∃ injection : Z.1.Carrier, IsInternalInjection Z.1 family omega injection ∧
      ∀ source code : Z.1.Carrier, InternalFunctionValue Z.1 injection source code ↔
        Z.1.mem source family ∧ IsInternalFiniteNaturalSequenceCode Z.1 omega zero source code := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct Z omega
  obtain ⟨pairGraph, hPairInjection, hPairValue⟩ :=
    zfcModel_internalNaturalPairInjection Z hOmega hZero hProduct
  let formula : MembershipLanguage.Formula (Fin 4) := internalFiniteNaturalSequenceCodeFormula 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![omega, zero]
  have hRealizes (source code : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params source) code) ↔
        IsInternalFiniteNaturalSequenceCode Z.1 omega zero source code :=
    internalFiniteNaturalSequenceCodeFormula_realizes Z.1 (Fin.snoc (Fin.snoc params source) code)
      0 1 2 3
  have hFunction (source : Z.1.Carrier) (hSource : Z.1.mem source family) :
      ∃! code, IsInternalFiniteNaturalSequenceCode Z.1 omega zero source code := by
    obtain ⟨n, hn, hSeq⟩ := (hFamily source).mp hSource
    obtain ⟨fold, hFold, hFoldValue⟩ :=
      zfcModel_internalFiniteNaturalFold_graphExists Z hOmega hZero hSeq
    obtain ⟨last, entry, hEntry, hEntryPair⟩ := hFold.1.1.2.1 n hn
    have hLast : InternalFunctionValue Z.1 fold n last := ⟨entry, hEntry, hEntryPair⟩
    have hLastPrefix := ((hFoldValue n last).mp hLast).2
    obtain ⟨pair, hPair⟩ := zfcModel_kuratowskiPair_exists Z n last
    have hPairMem : Z.1.mem pair product :=
      (hProduct pair).mpr ⟨n, last, hn, hFold.1.2 n last hLast, hPair⟩
    obtain ⟨code, item, hItem, hItemPair⟩ := hPairInjection.1.2.1 pair hPairMem
    have hLookup : InternalFunctionValue Z.1 pairGraph pair code := ⟨item, hItem, hItemPair⟩
    refine ⟨code, ⟨n, last, pair, hn, hSeq, hLastPrefix, hPair, ((hPairValue pair code).mp hLookup).2⟩,
      ?_⟩
    rintro code' ⟨n', last', pair', hn', hSeq', hLastPrefix', hPair', hCode'⟩
    have hnEq : n' = n := finiteNaturalSequence_domain_eq Z hSeq'.1 hSeq.1
    subst n'
    have hLast' : InternalFunctionValue Z.1 fold n last' :=
      (hFoldValue n last').mpr ⟨hn', hLastPrefix'⟩
    have hLastEq : last' = last := graphValue_unique Z.1 hFold.1.1 hLast' hLast
    subst last'
    have hPairEq : pair' = pair := zfcModel_kuratowskiPair_unique Z hPair' hPair
    subst pair'
    exact graphValue_unique Z.1 hPairInjection.1
      ((hPairValue pair code').mpr ⟨hPairMem, hCode'⟩) hLookup
  obtain ⟨graph, hGraph, hLookup⟩ := zfcModel_graphOfRealizedFunction Z family formula params
    (IsInternalFiniteNaturalSequenceCode Z.1 omega zero) hRealizes hFunction
  refine ⟨graph, ⟨hGraph, ?_, ?_⟩, hLookup⟩
  · intro source code hEntry
    obtain ⟨_, _, _, _, _, _, _, _, hCode⟩ := (hLookup source code).mp hEntry
    obtain ⟨_, _, _, _, _, _, _, hAdd⟩ := hCode
    exact hAdd.2.2.1
  · intro source other code hEntry hEntry'
    obtain ⟨_, n, last, pair, hn, hSeq, hLastPrefix, hPair, hCode⟩ :=
      (hLookup source code).mp hEntry
    obtain ⟨_, n', last', pair', hn', hSeq', hLastPrefix', hPair', hCode'⟩ :=
      (hLookup other code).mp hEntry'
    obtain ⟨left, hLeft, hLeftValue⟩ :=
      zfcModel_internalFiniteNaturalFold_graphExists Z hOmega hZero hSeq
    obtain ⟨right, hRight, hRightValue⟩ :=
      zfcModel_internalFiniteNaturalFold_graphExists Z hOmega hZero hSeq'
    have hLeftCode : InternalFunctionValue Z.1 left n last :=
      (hLeftValue n last).mpr ⟨hn, hLastPrefix⟩
    have hRightCode : InternalFunctionValue Z.1 right n' last' :=
      (hRightValue n' last').mpr ⟨hn', hLastPrefix'⟩
    have hPairMem : Z.1.mem pair product :=
      (hProduct pair).mpr ⟨n, last, hn, hLeft.1.2 n last hLeftCode, hPair⟩
    have hPairMem' : Z.1.mem pair' product :=
      (hProduct pair').mpr ⟨n', last', hn', hRight.1.2 n' last' hRightCode, hPair'⟩
    have hPairEq : pair' = pair := hPairInjection.2.2 pair' pair code
      ((hPairValue pair' code).mpr ⟨hPairMem', hCode'⟩)
      ((hPairValue pair code).mpr ⟨hPairMem, hCode⟩)
    subst pair'
    obtain ⟨hnEq, hLastEq⟩ := zfcModel_kuratowskiPair_injective Z hPair' hPair
    subst n'
    subst last'
    exact zfcModel_internalFiniteNaturalFold_decode Z hOmega hZero hn hSeq hSeq' hLeft hRight
      hLeftCode hRightCode

/-- The model's omega enumerates all represented finite sequences of model naturals. -/
theorem zfcModel_internalFiniteNaturalSequenceEnumeration (Z : ZFCModel)
    {omega : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega) :
    ∃ enumeration : Z.1.Carrier,
      IsInternalFiniteCylinderSequenceEnumeration Z.1 omega omega enumeration := by
  obtain ⟨zero, hZero, _⟩ := hOmega.1.1
  obtain ⟨family, hFamily⟩ := zfcModel_internalFiniteNaturalSequenceFamily Z hOmega
  obtain ⟨injection, hInjection, _⟩ :=
    zfcModel_internalFiniteNaturalSequenceInjection Z hOmega hZero hFamily
  exact zfcModel_internalFiniteNaturalSequenceEnumeration_of_injection Z hOmega hFamily hInjection

end Papers.DixmierSpectra260926319v2.Certificate
