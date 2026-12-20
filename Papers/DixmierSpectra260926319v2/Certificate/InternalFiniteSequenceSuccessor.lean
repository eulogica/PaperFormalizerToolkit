module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax

/-!
# Restricting and extending represented sequences at a successor

Separation restricts the domain to its predecessor. Pairing and binary
union append the value at the new index. The graph specifications keep
track of every represented function value before and after each operation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (zfcModel_restrictGraph zfcModel_binaryUnion)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- Foundation applied to the represented singleton gives internal membership irreflexivity. -/
theorem zfcModel_internalMem_irrefl (Z : ZFCModel) (n : Z.1.Carrier) :
    ¬ Z.1.mem n n := by
  intro hSelf
  obtain ⟨one, hOne⟩ := Z.2.pairing n n
  have hMember : Z.1.mem n one := (hOne n).mpr (Or.inl rfl)
  obtain ⟨least, hLeast, hMin⟩ := Z.2.foundation one ⟨n, hMember⟩
  have hEq : least = n := ((hOne least).mp hLeast).elim id id
  subst least
  exact hMin n hSelf hMember

/-- Restrict a represented successor-domain sequence to its predecessor. -/
theorem zfcModel_internalSequence_restrictSuccessor (Z : ZFCModel)
    {n s cylinders g : Z.1.Carrier}
    (hs : Z.1.IsSuccessor n s)
    (hSeq : IsInternalSequenceIn Z.1 s cylinders g) :
    ∃ restricted, IsInternalSequenceIn Z.1 n cylinders restricted ∧
      ∀ i a, InternalFunctionValue Z.1 restricted i a ↔
        Z.1.mem i n ∧ InternalFunctionValue Z.1 g i a := by
  obtain ⟨restricted, hRestriction⟩ := zfcModel_restrictGraph Z g n
  have hValue (i a : Z.1.Carrier) :
      InternalFunctionValue Z.1 restricted i a ↔
        Z.1.mem i n ∧ InternalFunctionValue Z.1 g i a := by
    constructor
    · rintro ⟨p, hp, hPair⟩
      obtain ⟨hpG, j, b, hPair', hj⟩ := (hRestriction p).mp hp
      have hEq : i = j := (zfcModel_kuratowskiPair_injective Z hPair hPair').1
      exact ⟨hEq.symm ▸ hj, p, hpG, hPair⟩
    · rintro ⟨hi, p, hp, hPair⟩
      exact ⟨p, (hRestriction p).mpr ⟨hp, i, a, hPair, hi⟩, hPair⟩
  refine ⟨restricted, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hValue⟩
  · intro p hp
    obtain ⟨_, i, a, hPair, hi⟩ := (hRestriction p).mp hp
    exact ⟨i, a, hi, hPair⟩
  · intro i hi
    obtain ⟨a, p, hp, hPair⟩ := hSeq.1.2.1 i ((hs i).mpr (Or.inl hi))
    exact ⟨a, p, (hRestriction p).mpr ⟨hp, i, a, hPair, hi⟩, hPair⟩
  · intro i a b p q hp hq hPairP hPairQ
    exact hSeq.1.2.2 i a b p q ((hRestriction p).mp hp).1
      ((hRestriction q).mp hq).1 hPairP hPairQ
  · intro i a ha
    exact hSeq.2 i a ((hValue i a).mp ha).2

/-- Append one value, represented by an ordered pair at the new index `n`. -/
theorem zfcModel_internalSequence_appendSuccessor (Z : ZFCModel)
    {n s cylinders g a₀ : Z.1.Carrier}
    (hs : Z.1.IsSuccessor n s) (hIrrefl : ¬ Z.1.mem n n)
    (hSeq : IsInternalSequenceIn Z.1 n cylinders g) (ha₀ : Z.1.mem a₀ cylinders) :
    ∃ extended, IsInternalSequenceIn Z.1 s cylinders extended ∧
      ∀ i a, InternalFunctionValue Z.1 extended i a ↔
        InternalFunctionValue Z.1 g i a ∨ (i = n ∧ a = a₀) := by
  obtain ⟨newPair, hNewPair⟩ := zfcModel_kuratowskiPair_exists Z n a₀
  obtain ⟨one, hOne⟩ := Z.2.pairing newPair newPair
  obtain ⟨extended, hUnion⟩ := zfcModel_binaryUnion Z g one
  have hEntry (p : Z.1.Carrier) : Z.1.mem p extended ↔ Z.1.mem p g ∨ p = newPair :=
    (hUnion p).trans (or_congr Iff.rfl ((hOne p).trans ⟨fun h => h.elim id id, Or.inl⟩))
  have hValue (i a : Z.1.Carrier) :
      InternalFunctionValue Z.1 extended i a ↔
        InternalFunctionValue Z.1 g i a ∨ (i = n ∧ a = a₀) := by
    constructor
    · rintro ⟨p, hp, hPair⟩
      rcases (hEntry p).mp hp with hp | he
      · exact Or.inl ⟨p, hp, hPair⟩
      · exact Or.inr (zfcModel_kuratowskiPair_injective Z hPair (he.symm ▸ hNewPair))
    · rintro (⟨p, hp, hPair⟩ | ⟨hi, ha⟩)
      · exact ⟨p, (hEntry p).mpr (Or.inl hp), hPair⟩
      · subst i
        subst a
        exact ⟨newPair, (hEntry newPair).mpr (Or.inr rfl), hNewPair⟩
  have hNotOld (a : Z.1.Carrier) : ¬ InternalFunctionValue Z.1 g n a := by
    rintro ⟨p, hp, hPair⟩
    obtain ⟨i, b, hi, hPair'⟩ := hSeq.1.1 p hp
    have hEq : n = i := (zfcModel_kuratowskiPair_injective Z hPair hPair').1
    exact hIrrefl (hEq.symm ▸ hi)
  refine ⟨extended, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hValue⟩
  · intro p hp
    rcases (hEntry p).mp hp with hp | he
    · obtain ⟨i, a, hi, hPair⟩ := hSeq.1.1 p hp
      exact ⟨i, a, (hs i).mpr (Or.inl hi), hPair⟩
    · exact ⟨n, a₀, (hs n).mpr (Or.inr rfl), he.symm ▸ hNewPair⟩
  · intro i hi
    rcases (hs i).mp hi with hi | hi
    · obtain ⟨a, p, hp, hPair⟩ := hSeq.1.2.1 i hi
      exact ⟨a, p, (hEntry p).mpr (Or.inl hp), hPair⟩
    · exact ⟨a₀, (hValue i a₀).mpr (Or.inr ⟨hi, rfl⟩)⟩
  · intro i a b p q hp hq hPairP hPairQ
    rcases (hValue i a).mp ⟨p, hp, hPairP⟩ with ha | ⟨hi, ha⟩
    · rcases (hValue i b).mp ⟨q, hq, hPairQ⟩ with hb | ⟨hi, _⟩
      · obtain ⟨p', hp', hPairP'⟩ := ha
        obtain ⟨q', hq', hPairQ'⟩ := hb
        exact hSeq.1.2.2 i a b p' q' hp' hq' hPairP' hPairQ'
      · exact (hNotOld a (hi ▸ ha)).elim
    · rcases (hValue i b).mp ⟨q, hq, hPairQ⟩ with hb | ⟨_, hb⟩
      · exact (hNotOld b (hi ▸ hb)).elim
      · exact ha.trans hb.symm
  · intro i a ha
    rcases (hValue i a).mp ha with hOld | ⟨_, he⟩
    · exact hSeq.2 i a hOld
    · exact he.symm ▸ ha₀

end Papers.DixmierSpectra260926319v2.Certificate
