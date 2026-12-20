module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.ModelZFKuratowskiPair

/-!
Appending a value to the graph of a represented sequence uses Pairing and Union in semantic ZF.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF kuratowskiPair_exists kuratowskiPair_injective)

private theorem zfSequenceSuccessor_binaryUnion (M : MembershipModel) (hZF : SatisfiesZF M)
    (left right : M.Carrier) :
    ∃ union, ∀ x, M.mem x union ↔ M.mem x left ∨ M.mem x right := by
  obtain ⟨factors, hFactors⟩ := hZF.pairing left right
  obtain ⟨union, hUnion⟩ := hZF.union factors
  refine ⟨union, fun x => (hUnion x).trans ?_⟩
  constructor
  · rintro ⟨factor, hFactor, hx⟩
    rcases (hFactors factor).mp hFactor with hLeft | hRight
    · exact Or.inl (hLeft ▸ hx)
    · exact Or.inr (hRight ▸ hx)
  · rintro (hx | hx)
    · exact ⟨left, (hFactors left).mpr (Or.inl rfl), hx⟩
    · exact ⟨right, (hFactors right).mpr (Or.inr rfl), hx⟩

/-- Append one value, represented by an ordered pair at the new index `n`. -/
theorem zfModel_internalSequence_appendSuccessor (M : MembershipModel) (hZF : SatisfiesZF M)
    {n s cylinders g a₀ : M.Carrier}
    (hs : M.IsSuccessor n s) (hIrrefl : ¬ M.mem n n)
    (hSeq : IsInternalSequenceIn M n cylinders g) (ha₀ : M.mem a₀ cylinders) :
    ∃ extended, IsInternalSequenceIn M s cylinders extended ∧
      ∀ i a, InternalFunctionValue M extended i a ↔
        InternalFunctionValue M g i a ∨ (i = n ∧ a = a₀) := by
  obtain ⟨newPair, hNewPair⟩ := kuratowskiPair_exists M hZF n a₀
  obtain ⟨one, hOne⟩ := hZF.pairing newPair newPair
  obtain ⟨extended, hUnion⟩ := zfSequenceSuccessor_binaryUnion M hZF g one
  have hEntry (p : M.Carrier) : M.mem p extended ↔ M.mem p g ∨ p = newPair :=
    (hUnion p).trans (or_congr Iff.rfl ((hOne p).trans ⟨fun h => h.elim id id, Or.inl⟩))
  have hValue (i a : M.Carrier) :
      InternalFunctionValue M extended i a ↔
        InternalFunctionValue M g i a ∨ (i = n ∧ a = a₀) := by
    constructor
    · rintro ⟨p, hp, hPair⟩
      rcases (hEntry p).mp hp with hp | he
      · exact Or.inl ⟨p, hp, hPair⟩
      · exact Or.inr (kuratowskiPair_injective M hZF hPair (he.symm ▸ hNewPair))
    · rintro (⟨p, hp, hPair⟩ | ⟨hi, ha⟩)
      · exact ⟨p, (hEntry p).mpr (Or.inl hp), hPair⟩
      · subst i
        subst a
        exact ⟨newPair, (hEntry newPair).mpr (Or.inr rfl), hNewPair⟩
  have hNotOld (a : M.Carrier) : ¬ InternalFunctionValue M g n a := by
    rintro ⟨p, hp, hPair⟩
    obtain ⟨i, b, hi, hPair'⟩ := hSeq.1.1 p hp
    have hEq : n = i := (kuratowskiPair_injective M hZF hPair hPair').1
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
