module

public import Papers.DixmierSpectra260926319v2.Certificate.JechOrdinalSequenceRecursion
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFCountableSubsets
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOrdinalImageCountable
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceRangeCode

/-!
# Noninjection of the family of countable subsets in ZF

Every sequence of length below omega-one has an internally countable range.
A proposed injection of those ranges into the real codes therefore gives a
total formula-defined operation on shorter sequences. Ordinal sequence
recursion and the prefix-range injectivity proof contradict Specker's theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

private theorem prefixIndexOrdinal (M : MembershipModel) {index ordinal : M.Carrier}
    (hOrdinal : IsMembershipOrdinal M ordinal) (hIndex : M.mem index ordinal) :
    IsMembershipOrdinal M index := by
  have hBelow (j : M.Carrier) (hj : M.mem j index) : M.mem j ordinal :=
    hOrdinal.1 index hIndex j hj
  exact ⟨hOrdinal.2.1 index hIndex, fun j hj ↦ hOrdinal.2.1 j (hBelow j hj),
    fun j hj k hk ↦ hOrdinal.2.2 j (hBelow j hj) k (hBelow k hk)⟩

/-- A countable cover of the real codes excludes an injection from their
represented family of at-most-countable subsets into the real codes. -/
theorem zfModel_countableSubsets_noInjection_of_countableCover (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence family : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence)
    (hFamily : IsInternalCountableSubsetFamily M omega reals family) :
    ¬ ∃ code, IsInternalInjection M family reals code := by
  rintro ⟨code, hCode⟩
  let formula : MembershipLanguage.Formula (Fin 5) := internalSequenceRangeCodeFormula 0 1 2 3 4
  let params : Fin 3 → M.Carrier := ![reals, family, code]
  have hAt (initialSequence output : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params initialSequence) output) ↔
        IsInternalSequenceRangeCode M reals family code initialSequence output :=
    internalSequenceRangeCodeFormula_realizes M (Fin.snoc (Fin.snoc params initialSequence) output) 0 1 2 3 4
  have hTotal (index initialSequence : M.Carrier) (hIndex : M.mem index omegaOne)
      (hPrefix : IsInternalSequenceIn M index reals initialSequence) :
      ∃! output, M.mem output reals ∧ formula.Realize (Fin.snoc (Fin.snoc params initialSequence) output) := by
    obtain ⟨count, hCount⟩ := hOmegaOne.2.2 index hIndex
    obtain ⟨range, hRange, countRange, hCountRange⟩ :=
      zfModel_internalCountableImage_of_ordinal M hZF
        (prefixIndexOrdinal M hOmegaOne.1 hIndex) hPrefix hCount
    have hMember : M.mem range family :=
      (hFamily range).mpr ⟨fun x hx ↦ ((hRange x).mp hx).1, countRange, hCountRange⟩
    have hUnrestricted : IsInternalUnrestrictedRange M reals initialSequence range := by
      intro x
      refine (hRange x).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        obtain ⟨entry, hEntry, hPair⟩ := hi
        obtain ⟨j, _, hj, hPair'⟩ := hPrefix.1.1 entry hEntry
        have hij : i = j := (kuratowskiPair_injective M hZF hPair hPair').1
        exact ⟨i, hij.symm ▸ hj, entry, hEntry, hPair⟩
    obtain ⟨output, hOutput, hUnique⟩ :=
      internalSequenceRangeCode_existsUnique M hZF hCode hUnrestricted hMember
    exact ⟨output, ⟨hOutput.1, (hAt initialSequence output).mpr hOutput.2⟩,
      fun other hOther ↦ hUnique other ⟨hOther.1, (hAt initialSequence other).mp hOther.2⟩⟩
  obtain ⟨graph, hGraph, hEquation⟩ := jech2003_corollary_2_16_ordinal_sequence_recursion
    M hZF omegaOne reals hOmegaOne.1 formula params hTotal
  apply internalCountableCover_excludesPrefixRangeRecursion M hZF hOmega hOmegaOne hReals hCover hCode
  refine ⟨graph, hGraph, ?_⟩
  intro index output hIndex hValue
  obtain ⟨initialSequence, hRestriction, hFormula⟩ := hEquation index output hIndex hValue
  obtain ⟨range, _, hRange, hRangeCode⟩ := (hAt initialSequence output).mp hFormula
  refine ⟨range, ?_, hRangeCode⟩
  intro x
  refine (hRange x).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨earlier, hEarlier⟩
    obtain ⟨hEarlierIndex, hEarlierValue⟩ := (hRestriction.2 earlier x).mp hEarlier
    exact ⟨earlier, hEarlierIndex, hEarlierValue⟩
  · rintro ⟨earlier, hEarlierIndex, hEarlierValue⟩
    exact ⟨earlier, (hRestriction.2 earlier x).mpr ⟨hEarlierIndex, hEarlierValue⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
