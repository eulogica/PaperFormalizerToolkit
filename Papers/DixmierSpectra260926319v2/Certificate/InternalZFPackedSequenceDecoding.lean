module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFBitTablePacking
public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableCoverQuotientObstruction

/-!
# Decoding represented real codes as sequences

A represented injection from the omega square into omega makes each real
code readable as a table. Bits at unused indices have no effect. Every
represented sequence has a real code obtained by collecting the used indices.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)

def IsInternalDecodedBitTable (M : MembershipModel)
    (square pairing code table : M.Carrier) : Prop :=
  ∀ entry, M.mem entry table ↔ M.mem entry square ∧
    ∃ index, InternalFunctionValue M pairing entry index ∧ M.mem index code

private noncomputable def decodedTableEntryAt {α : Type*}
    (pairing code entry : α) : MembershipLanguage.Formula α :=
  exOne fun lift index => valueAt (lift pairing) (lift entry) index ⊓ memAt index (lift code)

private theorem realize_decodedTableEntryAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing code entry : α) :
    (decodedTableEntryAt pairing code entry).Realize valuation ↔
      ∃ index, InternalFunctionValue M (valuation pairing) (valuation entry) index ∧
        M.mem index (valuation code) := by
  simp only [decodedTableEntryAt, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    realize_memAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def decodedTableAt {α : Type*}
    (square pairing code table : α) : MembershipLanguage.Formula α :=
  allOne fun lift entry => (memAt entry (lift table)).iff
    (memAt entry (lift square) ⊓ decodedTableEntryAt (lift pairing) (lift code) entry)

private theorem realize_decodedTableAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (square pairing code table : α) :
    (decodedTableAt square pairing code table).Realize valuation ↔
      IsInternalDecodedBitTable M (valuation square) (valuation pairing)
        (valuation code) (valuation table) := by
  simp only [decodedTableAt, IsInternalDecodedBitTable, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, realize_decodedTableEntryAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def packedCodeMemberAt {α : Type*}
    (pairing table index : α) : MembershipLanguage.Formula α :=
  exOne fun lift entry => memAt entry (lift table) ⊓ valueAt (lift pairing) entry (lift index)

private theorem realize_packedCodeMemberAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (pairing table index : α) :
    (packedCodeMemberAt pairing table index).Realize valuation ↔
      ∃ entry, M.mem entry (valuation table) ∧
        InternalFunctionValue M (valuation pairing) entry (valuation index) := by
  simp only [packedCodeMemberAt, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    realize_memAt M, Sum.elim_inl, Sum.elim_inr]

/-- A represented real code determines a unique represented bit table. -/
theorem zfModel_decodedBitTable (M : MembershipModel) (hZF : SatisfiesZF M)
    (square pairing code : M.Carrier) :
    ∃! table, IsInternalDecodedBitTable M square pairing code table := by
  let formula : MembershipLanguage.Formula (Fin 3) := decodedTableEntryAt 0 1 2
  let params : Fin 2 → M.Carrier := ![pairing, code]
  obtain ⟨table, hTable⟩ := separateMembershipFormula M hZF formula params square
  have hExact : IsInternalDecodedBitTable M square pairing code table := fun entry =>
    (hTable entry).trans (and_congr Iff.rfl
      (realize_decodedTableEntryAt M (Fin.snoc params entry) 0 1 2))
  exact ⟨table, hExact, fun other hOther =>
    hZF.extensionality other table fun entry => (hOther entry).trans (hExact entry).symm⟩

/-- The represented direct image under the index injection is a real code for any table. -/
theorem zfModel_code_of_bitTable (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing table : M.Carrier}
    (hReals : M.IsPowerSet omega reals) (hPairing : IsInternalInjection M square omega pairing)
    (hTable : InternalSubset M table square) :
    ∃ code, M.mem code reals ∧ IsInternalDecodedBitTable M square pairing code table := by
  let formula : MembershipLanguage.Formula (Fin 3) := packedCodeMemberAt 0 1 2
  let params : Fin 2 → M.Carrier := ![pairing, table]
  obtain ⟨code, hCode⟩ := separateMembershipFormula M hZF formula params omega
  have hAt (index : M.Carrier) :
      formula.Realize (Fin.snoc params index) ↔
        ∃ entry, M.mem entry table ∧ InternalFunctionValue M pairing entry index :=
    realize_packedCodeMemberAt M (Fin.snoc params index) 0 1 2
  refine ⟨code, (hReals code).mpr (fun i hi => ((hCode i).mp hi).1), fun entry => ?_⟩
  constructor
  · intro hEntry
    have hEntrySquare := hTable entry hEntry
    obtain ⟨index, hIndex⟩ : ∃ index, InternalFunctionValue M pairing entry index :=
      hPairing.1.2.1 entry hEntrySquare
    exact ⟨hEntrySquare, index, hIndex, (hCode index).mpr
      ⟨hPairing.2.1 entry index hIndex, (hAt index).mpr ⟨entry, hEntry, hIndex⟩⟩⟩
  · rintro ⟨_, index, hIndex, hMem⟩
    obtain ⟨other, hOther, hOtherValue⟩ := (hAt index).mp ((hCode index).mp hMem).2
    exact (hPairing.2.2 other entry index hOtherValue hIndex) ▸ hOther

private noncomputable def encodedTableEntryAt {α : Type*}
    (sequence entry : α) : MembershipLanguage.Formula α :=
  exOne fun a index => exOne fun b bit => exOne fun c value =>
    pairAt (c (b index)) (c bit) (c (b (a entry))) ⊓
      (valueAt (c (b (a sequence))) (c (b index)) value ⊓ memAt (c bit) value)

private theorem realize_encodedTableEntryAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (sequence entry : α) :
    (encodedTableEntryAt sequence entry).Realize valuation ↔
      ∃ index bit value, M.IsKuratowskiPair index bit (valuation entry) ∧
        InternalFunctionValue M (valuation sequence) index value ∧ M.mem bit value := by
  simp only [encodedTableEntryAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    realize_valueAt M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

def IsInternalPackedSequence (M : MembershipModel)
    (square pairing code sequence : M.Carrier) : Prop :=
  ∃ table, IsInternalDecodedBitTable M square pairing code table ∧
    IsInternalBitTable M sequence table

private noncomputable def packedSequenceAt {α : Type*}
    (square pairing code sequence : α) : MembershipLanguage.Formula α :=
  exOne fun lift table => decodedTableAt (lift square) (lift pairing) (lift code) table ⊓
    (allOne fun a entry => (memAt entry (a table)).iff
      (encodedTableEntryAt (a (lift sequence)) entry))

private theorem realize_packedSequenceAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (square pairing code sequence : α) :
    (packedSequenceAt square pairing code sequence).Realize valuation ↔
      IsInternalPackedSequence M (valuation square) (valuation pairing)
        (valuation code) (valuation sequence) := by
  simp only [packedSequenceAt, IsInternalPackedSequence, IsInternalBitTable, realize_exOne M,
    Formula.realize_inf, realize_decodedTableAt M, realize_allOne M, Formula.realize_iff,
    realize_memAt M, realize_encodedTableEntryAt M, Sum.elim_inl, Sum.elim_inr]

/-- The decoder is a represented surjection from real codes onto the represented sequence space. -/
theorem zfModel_packedSequenceDecoder (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals square pairing space : M.Carrier}
    (hReals : M.IsPowerSet omega reals) (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing)
    (hSpace : ∀ s, M.mem s space ↔ IsInternalSequenceIn M omega reals s) :
    ∃ graph, IsInternalSurjection M reals space graph ∧
      ∀ code s, InternalFunctionValue M graph code s ↔ M.mem code reals ∧
        (M.mem s space ∧ IsInternalPackedSequence M square pairing code s) := by
  let formula : MembershipLanguage.Formula (Fin 5) :=
    memAt 4 2 ⊓ packedSequenceAt 0 1 3 4
  let params : Fin 3 → M.Carrier := ![square, pairing, space]
  let R (code s : M.Carrier) := M.mem s space ∧ IsInternalPackedSequence M square pairing code s
  have hAt (code s : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params code) s) ↔ R code s := by
    change ((memAt 4 2 ⊓ packedSequenceAt 0 1 3 4 :
      MembershipLanguage.Formula (Fin 5))).Realize (Fin.snoc (Fin.snoc params code) s) ↔ R code s
    rw [Formula.realize_inf]
    exact and_congr (realize_memAt M (Fin.snoc (Fin.snoc params code) s) 4 2)
      (realize_packedSequenceAt M (Fin.snoc (Fin.snoc params code) s) 0 1 3 4)
  have hTotal (code : M.Carrier) (_ : M.mem code reals) : ∃! s, R code s := by
    obtain ⟨table, hTable, hTableUnique⟩ := zfModel_decodedBitTable M hZF square pairing code
    have hTableSubset : InternalSubset M table square := fun entry h =>
      ((hTable entry).mp h).1
    obtain ⟨s, hs, hUnique⟩ := zfModel_sequenceOfBitTable M hZF hReals hSquare hTableSubset
    refine ⟨s, ⟨(hSpace s).mpr hs.1, table, hTable, hs.2⟩, ?_⟩
    rintro other ⟨hOther, t, ht, hOtherTable⟩
    have hEq := hTableUnique t ht
    subst t
    exact hUnique other ⟨(hSpace other).mp hOther, hOtherTable⟩
  obtain ⟨graph, hGraph, hRead⟩ :=
    zfModel_graphOfRealizedFunction M hZF reals formula params R hAt hTotal
  refine ⟨graph, ⟨hGraph, fun code s h => ((hRead code s).mp h).2.1, ?_⟩, hRead⟩
  intro s hs
  obtain ⟨table, hTable, _⟩ := zfModel_bitTableOfSequence M hZF hReals hSquare ((hSpace s).mp hs)
  obtain ⟨code, hCode, hDecoded⟩ := zfModel_code_of_bitTable M hZF hReals hPairing hTable.1
  exact ⟨code, hCode, (hRead code s).mpr ⟨hCode, hs, table, hDecoded, hTable.2⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
