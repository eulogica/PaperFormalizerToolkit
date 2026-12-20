module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
# Packing represented sequences of real codes into bit tables

A sequence of subsets of omega determines a subset of the represented
square of omega. Separation gives the rows of a table. Replacement
assembles their graph, so decoding does not use Choice in the model.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF separateMembershipFormula kuratowskiPair_exists kuratowskiPair_injective
    kuratowskiPair_unique)

def IsInternalBitTable (M : MembershipModel) (sequence table : M.Carrier) : Prop :=
  ∀ entry, M.mem entry table ↔ ∃ index bit value,
    M.IsKuratowskiPair index bit entry ∧ InternalFunctionValue M sequence index value ∧
      M.mem bit value

private noncomputable def bitTableEntryAt {α : Type*}
    (sequence entry : α) : MembershipLanguage.Formula α :=
  exOne fun a index => exOne fun b bit => exOne fun c value =>
    pairAt (c (b index)) (c bit) (c (b (a entry))) ⊓
      (valueAt (c (b (a sequence))) (c (b index)) value ⊓ memAt (c bit) value)

private theorem realize_bitTableEntryAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (sequence entry : α) :
    (bitTableEntryAt sequence entry).Realize valuation ↔
      ∃ index bit value, M.IsKuratowskiPair index bit (valuation entry) ∧
        InternalFunctionValue M (valuation sequence) index value ∧ M.mem bit value := by
  simp only [bitTableEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    realize_valueAt M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def tableBitAt {α : Type*}
    (table index bit : α) : MembershipLanguage.Formula α :=
  exOne fun lift entry => memAt entry (lift table) ⊓
    pairAt (lift index) (lift bit) entry

private theorem realize_tableBitAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (table index bit : α) :
    (tableBitAt table index bit).Realize valuation ↔
      ∃ entry, M.mem entry (valuation table) ∧
        M.IsKuratowskiPair (valuation index) (valuation bit) entry := by
  simp only [tableBitAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_pairAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def tableRowAt {α : Type*}
    (table index row : α) : MembershipLanguage.Formula α :=
  allOne fun lift bit => (memAt bit (lift row)).iff (tableBitAt (lift table) (lift index) bit)

private theorem realize_tableRowAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (table index row : α) :
    (tableRowAt table index row).Realize valuation ↔
      ∀ bit, M.mem bit (valuation row) ↔
        ∃ entry, M.mem entry (valuation table) ∧ M.IsKuratowskiPair (valuation index) bit entry := by
  simp only [tableRowAt, realize_allOne M, Formula.realize_iff, realize_memAt M,
    realize_tableBitAt M, Sum.elim_inl, Sum.elim_inr]

/-- Every represented sequence has a unique bit table in the power set of the square. -/
theorem zfModel_bitTableOfSequence (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square sequence : M.Carrier}
    (hReals : M.IsPowerSet omega reals) (hSquare : IsInternalCartesianProduct M omega omega square)
    (hSequence : IsInternalSequenceIn M omega reals sequence) :
    ∃! table, InternalSubset M table square ∧ IsInternalBitTable M sequence table := by
  let formula : MembershipLanguage.Formula (Fin 2) := bitTableEntryAt 0 1
  let params : Fin 1 → M.Carrier := ![sequence]
  obtain ⟨table, hTable⟩ := separateMembershipFormula M hZF formula params square
  have hAt (entry : M.Carrier) :
      formula.Realize (Fin.snoc params entry) ↔
        ∃ index bit value, M.IsKuratowskiPair index bit entry ∧
          InternalFunctionValue M sequence index value ∧ M.mem bit value :=
    realize_bitTableEntryAt M (Fin.snoc params entry) 0 1
  have hExact : IsInternalBitTable M sequence table := by
    intro entry
    constructor
    · intro h
      exact (hAt entry).mp ((hTable entry).mp h).2
    · rintro ⟨index, bit, value, hPair, hValue, hBit⟩
      obtain ⟨p, hp, hValuePair⟩ := hValue
      obtain ⟨i, v, hi, hOtherPair⟩ := hSequence.1.1 p hp
      have hIndex : M.mem index omega :=
        (kuratowskiPair_injective M hZF hValuePair hOtherPair).1.symm ▸ hi
      have hGraphValue : InternalFunctionValue M sequence index value := ⟨p, hp, hValuePair⟩
      have hBitOmega := (hReals value).mp (hSequence.2 index value hGraphValue) bit hBit
      exact (hTable entry).mpr
        ⟨(hSquare entry).mpr ⟨index, bit, hIndex, hBitOmega, hPair⟩,
          (hAt entry).mpr ⟨index, bit, value, hPair, hGraphValue, hBit⟩⟩
  exact ⟨table, ⟨fun entry h => ((hTable entry).mp h).1, hExact⟩, fun other hOther =>
    hZF.extensionality other table fun entry => (hOther.2 entry).trans (hExact entry).symm⟩

/-- Separation in omega followed by Replacement decodes every represented bit table. -/
theorem zfModel_sequenceOfBitTable (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square table : M.Carrier}
    (hReals : M.IsPowerSet omega reals) (hSquare : IsInternalCartesianProduct M omega omega square)
    (hTable : InternalSubset M table square) :
    ∃! sequence, IsInternalSequenceIn M omega reals sequence ∧ IsInternalBitTable M sequence table := by
  let Row (index value : M.Carrier) := ∀ bit, M.mem bit value ↔
    ∃ entry, M.mem entry table ∧ M.IsKuratowskiPair index bit entry
  have hRowSubset {index value : M.Carrier} (hRow : Row index value) :
      InternalSubset M value omega := by
    intro bit hBit
    obtain ⟨entry, hEntry, hPair⟩ := (hRow bit).mp hBit
    obtain ⟨i, b, _, hB, hP⟩ := (hSquare entry).mp (hTable entry hEntry)
    exact (kuratowskiPair_injective M hZF hPair hP).2.symm ▸ hB
  let relation : MembershipLanguage.Formula (Fin 3) := tableRowAt 0 1 2
  let params : Fin 1 → M.Carrier := ![table]
  have hAt (index row : M.Carrier) :
      relation.Realize (Fin.snoc (Fin.snoc params index) row) ↔ Row index row :=
    realize_tableRowAt M (Fin.snoc (Fin.snoc params index) row) 0 1 2
  have hRowExists (index : M.Carrier) : ∃! value, Row index value := by
    let bitFormula : MembershipLanguage.Formula (Fin 3) := tableBitAt 0 1 2
    let bitParams : Fin 2 → M.Carrier := ![table, index]
    obtain ⟨value, hValue⟩ := separateMembershipFormula M hZF bitFormula bitParams omega
    have hBitAt (bit : M.Carrier) :
        bitFormula.Realize (Fin.snoc bitParams bit) ↔
          ∃ entry, M.mem entry table ∧ M.IsKuratowskiPair index bit entry :=
      realize_tableBitAt M (Fin.snoc bitParams bit) 0 1 2
    have hRow : Row index value := by
      intro bit
      constructor
      · intro h
        exact (hBitAt bit).mp ((hValue bit).mp h).2
      · rintro ⟨entry, hEntry, hPair⟩
        obtain ⟨i, b, _, hB, hP⟩ := (hSquare entry).mp (hTable entry hEntry)
        exact (hValue bit).mpr ⟨(kuratowskiPair_injective M hZF hPair hP).2.symm ▸ hB,
          (hBitAt bit).mpr ⟨entry, hEntry, hPair⟩⟩
    exact ⟨value, hRow, fun other hOther =>
      hZF.extensionality other value fun bit => (hOther bit).trans (hRow bit).symm⟩
  obtain ⟨sequence, hGraph, hLookup⟩ := zfModel_graphOfRealizedFunction
    M hZF omega relation params Row hAt (fun index _ => hRowExists index)
  have hSequence : IsInternalSequenceIn M omega reals sequence :=
    ⟨hGraph, fun index value hValue =>
      (hReals value).mpr (hRowSubset ((hLookup index value).mp hValue).2)⟩
  have hExact : IsInternalBitTable M sequence table := by
    intro entry
    constructor
    · intro hEntry
      obtain ⟨index, bit, hi, _, hp⟩ := (hSquare entry).mp (hTable entry hEntry)
      obtain ⟨value, hValue⟩ : ∃ value, InternalFunctionValue M sequence index value :=
        hGraph.2.1 index hi
      exact ⟨index, bit, value, hp, hValue,
        (((hLookup index value).mp hValue).2 bit).mpr ⟨entry, hEntry, hp⟩⟩
    · rintro ⟨index, bit, value, hp, hValue, hBit⟩
      obtain ⟨other, hOther, hOtherPair⟩ := (((hLookup index value).mp hValue).2 bit).mp hBit
      have hEq := kuratowskiPair_unique M hZF hOtherPair hp
      exact hEq ▸ hOther
  refine ⟨sequence, ⟨hSequence, hExact⟩, fun other hOther => ?_⟩
  have hOtherRows (index value : M.Carrier)
      (hValue : InternalFunctionValue M other index value) : Row index value := by
    intro bit
    constructor
    · intro hBit
      obtain ⟨entry, hp⟩ := kuratowskiPair_exists M hZF index bit
      exact ⟨entry, (hOther.2 entry).mpr ⟨index, bit, value, hp, hValue, hBit⟩, hp⟩
    · rintro ⟨entry, hEntry, hp⟩
      obtain ⟨i, b, v, hPair, hv, hMem⟩ := (hOther.2 entry).mp hEntry
      obtain ⟨rfl, rfl⟩ := kuratowskiPair_injective M hZF hPair hp
      exact (graphValue_unique M hOther.1.1 hv hValue) ▸ hMem
  apply hZF.extensionality
  intro pair
  constructor
  · intro hMem
    obtain ⟨index, value, hi, hp⟩ := hOther.1.1.1 pair hMem
    have hValue : InternalFunctionValue M other index value := ⟨pair, hMem, hp⟩
    obtain ⟨q, hq, hQ⟩ := (hLookup index value).mpr ⟨hi, hOtherRows index value hValue⟩
    have hEq := kuratowskiPair_unique M hZF hQ hp
    exact hEq ▸ hq
  · intro hMem
    obtain ⟨index, value, hi, hp⟩ := hGraph.1 pair hMem
    obtain ⟨otherValue, hOtherValue⟩ : ∃ v, InternalFunctionValue M other index v :=
      hOther.1.1.2.1 index hi
    have hRow := ((hLookup index value).mp ⟨pair, hMem, hp⟩).2
    have hOtherRow := hOtherRows index otherValue hOtherValue
    have hEq : otherValue = value :=
      hZF.extensionality otherValue value fun bit => (hOtherRow bit).trans (hRow bit).symm
    subst otherValue
    obtain ⟨q, hq, hQ⟩ := hOtherValue
    have hPairEq := kuratowskiPair_unique M hZF hQ hp
    exact hPairEq ▸ hq

end Papers.DixmierSpectra260926319v2.Certificate
