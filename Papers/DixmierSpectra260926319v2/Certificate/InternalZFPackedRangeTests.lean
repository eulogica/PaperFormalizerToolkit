module

public import Papers.DixmierSpectra260926319v2.Certificate.ZFPackedRangeQuotient

/-!
# Bit tests for the packed equal-range relation

On the represented real-code carrier, each atomic test reads a single
coordinate of a real code. The equal-range test uses two copies of the
same fixed universal, existential, universal quantifier pattern.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF kuratowskiPair_exists kuratowskiPair_injective)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

def InternalPackedRead (M : MembershipModel) (pairing code i bit : M.Carrier) : Prop :=
  ∃ entry index, M.IsKuratowskiPair i bit entry ∧
    InternalFunctionValue M pairing entry index ∧ M.mem index code

def InternalPackedRangeInclusion (M : MembershipModel)
    (omega pairing first second : M.Carrier) : Prop :=
  ∀ i, M.mem i omega → ∃ j, M.mem j omega ∧
    ∀ bit, M.mem bit omega →
      (InternalPackedRead M pairing first i bit ↔ InternalPackedRead M pairing second j bit)

private theorem packedRange_value_mem_domain (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain graph index value : M.Carrier} (hGraph : IsFunctionGraphOn M domain graph)
    (hValue : InternalFunctionValue M graph index value) : M.mem index domain := by
  obtain ⟨entry, hEntry, hPair⟩ := hValue
  obtain ⟨i, _, hi, hOther⟩ := hGraph.1 entry hEntry
  exact (kuratowskiPair_injective M hZF hPair hOther).1.symm ▸ hi

/-- Reading a packed bit agrees with membership in the corresponding decoded real. -/
theorem zfModel_packedRead_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing code sequence i bit value : M.Carrier}
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hSequence : IsInternalSequenceIn M omega reals sequence)
    (hPacked : IsInternalPackedSequence M square pairing code sequence)
    (hi : M.mem i omega) (hBit : M.mem bit omega)
    (hValue : InternalFunctionValue M sequence i value) :
    InternalPackedRead M pairing code i bit ↔ M.mem bit value := by
  obtain ⟨table, hDecode, hTable⟩ := hPacked
  constructor
  · rintro ⟨entry, index, hPair, hIndex, hCode⟩
    have hEntry : M.mem entry table :=
      (hDecode entry).mpr ⟨(hSquare entry).mpr ⟨i, bit, hi, hBit, hPair⟩, index, hIndex, hCode⟩
    obtain ⟨i', bit', value', hPair', hValue', hMem⟩ := (hTable entry).mp hEntry
    obtain ⟨rfl, rfl⟩ := kuratowskiPair_injective M hZF hPair' hPair
    exact (graphValue_unique M hSequence.1 hValue' hValue) ▸ hMem
  · intro hMem
    obtain ⟨entry, hPair⟩ := kuratowskiPair_exists M hZF i bit
    have hEntry : M.mem entry table := (hTable entry).mpr ⟨i, bit, value, hPair, hValue, hMem⟩
    obtain ⟨_, index, hIndex, hCode⟩ := (hDecode entry).mp hEntry
    exact ⟨entry, index, hPair, hIndex, hCode⟩

/-- The bounded bit tests express one inclusion of the represented ranges. -/
theorem zfModel_packedRangeInclusion_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing first second f g : M.Carrier}
    (hReals : M.IsPowerSet omega reals)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hf : IsInternalSequenceIn M omega reals f) (hg : IsInternalSequenceIn M omega reals g)
    (hFirst : IsInternalPackedSequence M square pairing first f)
    (hSecond : IsInternalPackedSequence M square pairing second g) :
    InternalPackedRangeInclusion M omega pairing first second ↔
      ∀ value, (∃ i, InternalFunctionValue M f i value) →
        ∃ j, InternalFunctionValue M g j value := by
  constructor
  · intro hTest value hExists
    obtain ⟨i, hValue⟩ := hExists
    have hi := packedRange_value_mem_domain M hZF hf.1 hValue
    obtain ⟨j, hj, hAgree⟩ := hTest i hi
    obtain ⟨other, hOther⟩ : ∃ other, InternalFunctionValue M g j other := hg.1.2.1 j hj
    have hBoth (bit : M.Carrier) (hBit : M.mem bit omega) :
        M.mem bit value ↔ M.mem bit other :=
      (zfModel_packedRead_iff M hZF hSquare hf hFirst hi hBit hValue).symm.trans
        ((hAgree bit hBit).trans (zfModel_packedRead_iff M hZF hSquare hg hSecond hj hBit hOther))
    have hEq : value = other := hZF.extensionality value other fun bit =>
      ⟨fun h => (hBoth bit ((hReals value).mp (hf.2 i value hValue) bit h)).mp h,
        fun h => (hBoth bit ((hReals other).mp (hg.2 j other hOther) bit h)).mpr h⟩
    exact ⟨j, hEq.symm ▸ hOther⟩
  · intro hInclusion i hi
    obtain ⟨value, hValue⟩ : ∃ value, InternalFunctionValue M f i value := hf.1.2.1 i hi
    obtain ⟨j, hOther⟩ := hInclusion value ⟨i, hValue⟩
    have hj := packedRange_value_mem_domain M hZF hg.1 hOther
    exact ⟨j, hj, fun bit hBit =>
      (zfModel_packedRead_iff M hZF hSquare hf hFirst hi hBit hValue).trans
        (zfModel_packedRead_iff M hZF hSquare hg hSecond hj hBit hOther).symm⟩

/-- The two fixed patterns of bit tests express exact equality of the decoded ranges. -/
theorem zfModel_packedRangeTest_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing first second f g : M.Carrier}
    (hReals : M.IsPowerSet omega reals)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hf : IsInternalSequenceIn M omega reals f) (hg : IsInternalSequenceIn M omega reals g)
    (hFirst : IsInternalPackedSequence M square pairing first f)
    (hSecond : IsInternalPackedSequence M square pairing second g) :
    (InternalPackedRangeInclusion M omega pairing first second ∧
      InternalPackedRangeInclusion M omega pairing second first) ↔
        IsInternalSequenceRangeEqual M f g := by
  have forward := zfModel_packedRangeInclusion_iff M hZF hReals hSquare hf hg hFirst hSecond
  have reverse := zfModel_packedRangeInclusion_iff M hZF hReals hSquare hg hf hSecond hFirst
  exact (and_congr forward reverse).trans
    ⟨fun h value => ⟨h.1 value, h.2 value⟩,
      fun h => ⟨fun value => (h value).mp, fun value => (h value).mpr⟩⟩

/-- The relation graph from the packed quotient has exactly the fixed bit tests on its carrier. -/
theorem zfModel_packedRangeRelation_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing space decode relation first second : M.Carrier}
    (hReals : M.IsPowerSet omega reals)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hSpace : ∀ f, M.mem f space ↔ IsInternalSequenceIn M omega reals f)
    (hDecode : IsInternalSurjection M reals space decode)
    (hRead : ∀ r f, InternalFunctionValue M decode r f ↔
      M.mem r reals ∧ M.mem f space ∧ IsInternalPackedSequence M square pairing r f)
    (hRelation : ∀ r s, InternalRelation M relation r s ↔
      ∃ f g, InternalFunctionValue M decode r f ∧ InternalFunctionValue M decode s g ∧
        IsInternalSequenceRangeEqual M f g)
    (hFirst : M.mem first reals) (hSecond : M.mem second reals) :
    InternalRelation M relation first second ↔
      InternalPackedRangeInclusion M omega pairing first second ∧
        InternalPackedRangeInclusion M omega pairing second first := by
  obtain ⟨f, hf⟩ : ∃ f, InternalFunctionValue M decode first f :=
    hDecode.1.2.1 first hFirst
  obtain ⟨g, hg⟩ : ∃ g, InternalFunctionValue M decode second g :=
    hDecode.1.2.1 second hSecond
  obtain ⟨_, hfSpace, hPackedF⟩ := (hRead first f).mp hf
  obtain ⟨_, hgSpace, hPackedG⟩ := (hRead second g).mp hg
  have hTest := zfModel_packedRangeTest_iff M hZF hReals hSquare
    ((hSpace f).mp hfSpace) ((hSpace g).mp hgSpace) hPackedF hPackedG
  constructor
  · intro h
    obtain ⟨f', g', hf', hg', hEqual⟩ := (hRelation first second).mp h
    have hF := graphValue_unique M hDecode.1 hf' hf
    have hG := graphValue_unique M hDecode.1 hg' hg
    subst f'
    subst g'
    exact hTest.mpr hEqual
  · intro h
    exact (hRelation first second).mpr ⟨f, g, hf, hg, hTest.mp h⟩

end Papers.DixmierSpectra260926319v2.Certificate
