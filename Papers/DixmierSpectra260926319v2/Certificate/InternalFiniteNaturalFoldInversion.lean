module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteNaturalFold

/-!
# Inverting a represented natural fold step

At a defined source index, the step uses the actual source value. Equality
of the next values then determines the two pair codes, and injectivity of
the represented natural pairing determines both coordinates.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

/-- A defined lookup determines the read value in the fold step. -/
theorem internalNaturalSequenceRead_eq_of_value (M : MembershipModel)
    {source zero length i a b : M.Carrier} (hGraph : IsFunctionGraphOn M length source)
    (hRead : IsInternalNaturalSequenceRead M source zero i a)
    (hb : InternalFunctionValue M source i b) : a = b := by
  rcases hRead with ha | ⟨_, hMissing⟩
  · exact graphValue_unique M hGraph ha hb
  · exact (hMissing ⟨b, hb⟩).elim

/-- A represented successor has a unique predecessor. -/
theorem zfcModel_internalSuccessor_predecessor_unique (Z : ZFCModel)
    {a b s : Z.1.Carrier} (ha : Z.1.IsSuccessor a s) (hb : Z.1.IsSuccessor b s) : a = b := by
  rcases (hb a).mp ((ha a).mpr (Or.inr rfl)) with hab | hEq
  · rcases (ha b).mp ((hb b).mpr (Or.inr rfl)) with hba | hEq
    · obtain ⟨pair, hPair⟩ := Z.2.pairing a b
      have haPair : Z.1.mem a pair := (hPair a).mpr (Or.inl rfl)
      have hbPair : Z.1.mem b pair := (hPair b).mpr (Or.inr rfl)
      obtain ⟨least, hLeast, hMinimal⟩ := Z.2.foundation pair ⟨a, haPair⟩
      rcases (hPair least).mp hLeast with hA | hB
      · subst least
        exact (hMinimal b hba hbPair).elim
      · subst least
        exact (hMinimal a hab haPair).elim
    · exact hEq.symm
  · exact hEq

/-- The equation of a represented fold graph gives its semantic step. -/
theorem internalFiniteNaturalFoldStep_of_graph (M : MembershipModel)
    {omega zero source graph i j a b : M.Carrier}
    (hGraph : IsInternalOmegaRecursionGraph M internalFiniteNaturalFoldStepFormula
      ![omega, zero, source] omega omega zero zero graph)
    (hi : M.mem i omega) (hs : M.IsSuccessor i j)
    (ha : InternalFunctionValue M graph i a) (hb : InternalFunctionValue M graph j b) :
    IsInternalFiniteNaturalFoldStep M omega zero source i a b :=
  (internalFiniteNaturalFoldStepFormula_realizes M omega zero source i a b).mp
    (hGraph.2.2 i j a b hi hs ha hb)

/-- Equal next values at a common defined index determine the previous
values and the two actual source entries. -/
theorem zfcModel_internalFiniteNaturalFoldStep_injective_of_reads (Z : ZFCModel)
    {omega zero n m source other i current current' next a b : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hSource : IsInternalSequenceIn Z.1 n omega source)
    (hOther : IsInternalSequenceIn Z.1 m omega other)
    (hCurrent : Z.1.mem current omega) (hCurrent' : Z.1.mem current' omega)
    (ha : InternalFunctionValue Z.1 source i a) (hb : InternalFunctionValue Z.1 other i b)
    (hLeft : IsInternalFiniteNaturalFoldStep Z.1 omega zero source i current next)
    (hRight : IsInternalFiniteNaturalFoldStep Z.1 omega zero other i current' next) :
    current = current' ∧ a = b := by
  obtain ⟨x, pair, code, hRead, hPair, hCode, hSucc⟩ := hLeft
  obtain ⟨y, pair', code', hRead', hPair', hCode', hSucc'⟩ := hRight
  have hx : x = a := internalNaturalSequenceRead_eq_of_value Z.1 hSource.1 hRead ha
  have hy : y = b := internalNaturalSequenceRead_eq_of_value Z.1 hOther.1 hRead' hb
  subst x
  subst y
  have hCodeEq : code' = code := zfcModel_internalSuccessor_predecessor_unique Z hSucc' hSucc
  subst code'
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct Z omega
  obtain ⟨coding, hInject, hValue⟩ := zfcModel_internalNaturalPairInjection Z hOmega hZero hProduct
  have hPairMem : Z.1.mem pair product :=
    (hProduct pair).mpr ⟨current, a, hCurrent, hSource.2 i a ha, hPair⟩
  have hPairMem' : Z.1.mem pair' product :=
    (hProduct pair').mpr ⟨current', b, hCurrent', hOther.2 i b hb, hPair'⟩
  have hPairEq : pair' = pair := hInject.2.2 pair' pair code
    ((hValue pair' code).mpr ⟨hPairMem', hCode'⟩)
    ((hValue pair code).mpr ⟨hPairMem, hCode⟩)
  subst pair'
  exact zfcModel_kuratowskiPair_injective Z hPair hPair'

end Papers.DixmierSpectra260926319v2.Certificate
