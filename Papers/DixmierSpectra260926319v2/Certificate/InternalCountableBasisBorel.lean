module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax

/-!
# Internal Borel generation from a represented countable basis

For a represented open set, filter the represented basis enumeration by
replacing each entry that fails the inclusion test with the empty set.
Separation on a Kuratowski square produces the resulting function graph.
The union of this sequence equals the open set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

/-- The graph has domain `omega` and range precisely the represented basis. -/
def IsInternalBasisEnumeration (M : MembershipModel) (omega basis graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M omega graph ∧
    ∀ b : M.Carrier, M.mem b basis ↔
      ∃ i : M.Carrier, M.mem i omega ∧ InternalFunctionValue M graph i b

/-- The basis consists of opens, and each open is covered by basic sets inside it. -/
def IsInternalBasisCover (M : MembershipModel) (x opens basis : M.Carrier) : Prop :=
  InternalSubset M basis opens ∧
    (∀ u : M.Carrier, M.mem u opens → InternalSubset M u x) ∧
    ∀ u : M.Carrier, M.mem u opens → ∀ y : M.Carrier, M.mem y u →
      ∃ b : M.Carrier, M.mem b basis ∧ InternalSubset M b u ∧ M.mem y b

/-- Retain a basic set inside `u` and use `empty` for each discarded value. -/
def IsInternalMaskedBasisValue (M : MembershipModel)
    (enumeration u empty i a : M.Carrier) : Prop :=
  ∃ b : M.Carrier, InternalFunctionValue M enumeration i b ∧
    ((InternalSubset M b u ∧ a = b) ∨ (¬ InternalSubset M b u ∧ a = empty))

private def basisEqAt {α : Type*} (x y : α) : MembershipLanguage.Formula α :=
  (Term.var x).equal (Term.var y)

private theorem basisEqAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (x y : α) : (basisEqAt x y).Realize v ↔ v x = v y := by
  simp only [basisEqAt, Formula.realize_equal, Term.realize_var]

@[no_expose] noncomputable def internalMaskedBasisValueFormula {α : Type*}
    (enumeration u empty i a : α) : MembershipLanguage.Formula α :=
  exOne fun j b => valueAt (j enumeration) (j i) b ⊓
    ((internalSubsetFormula b (j u) ⊓ basisEqAt (j a) b) ⊔
      ((internalSubsetFormula b (j u)).not ⊓ basisEqAt (j a) (j empty)))

theorem internalMaskedBasisValueFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (enumeration u empty i a : α) :
    (internalMaskedBasisValueFormula enumeration u empty i a).Realize v ↔
      IsInternalMaskedBasisValue M (v enumeration) (v u) (v empty) (v i) (v a) := by
  simp only [internalMaskedBasisValueFormula, realize_exOne M, Formula.realize_inf,
    realize_valueAt M, Formula.realize_sup, internalSubsetFormula_realizes M, Formula.realize_not,
    basisEqAt_realizes M, Sum.elim_inl, Sum.elim_inr, IsInternalMaskedBasisValue]

private noncomputable def maskedBasisEntryFormula {α : Type*}
    (omega enumeration u empty entry : α) : MembershipLanguage.Formula α :=
  exOne fun j i => exOne fun k a => memAt (k i) (k (j omega)) ⊓
    (internalMaskedBasisValueFormula (k (j enumeration)) (k (j u)) (k (j empty)) (k i) a ⊓
      pairAt (k i) a (k (j entry)))

private theorem maskedBasisEntryFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega enumeration u empty entry : α) :
    (maskedBasisEntryFormula omega enumeration u empty entry).Realize v ↔
      ∃ i a : M.Carrier, M.mem i (v omega) ∧
        IsInternalMaskedBasisValue M (v enumeration) (v u) (v empty) i a ∧
          M.IsKuratowskiPair i a (v entry) := by
  simp only [maskedBasisEntryFormula, realize_exOne M, Formula.realize_inf, realize_memAt M,
    internalMaskedBasisValueFormula_realizes M, realize_pairAt M, Sum.elim_inl, Sum.elim_inr]

/-- Separation constructs the masked enumeration on the exact original domain.
Its values lie in any supplied family containing the basis and the fallback. -/
theorem zfcModel_internalMaskedBasisSequence (Z : ZFCModel)
    (omega basis enumeration family u empty : Z.1.Carrier)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega basis enumeration)
    (hBasis : InternalSubset Z.1 basis family) (hEmpty : Z.1.mem empty family) :
    ∃ graph, IsInternalSequenceIn Z.1 omega family graph ∧
      ∀ i a : Z.1.Carrier, InternalFunctionValue Z.1 graph i a ↔
        Z.1.mem i omega ∧ IsInternalMaskedBasisValue Z.1 enumeration u empty i a := by
  classical
  have hRange (i a : Z.1.Carrier) (hi : Z.1.mem i omega)
      (ha : IsInternalMaskedBasisValue Z.1 enumeration u empty i a) : Z.1.mem a family := by
    obtain ⟨b, hb, hCase⟩ := ha
    rcases hCase with ⟨_, ha⟩ | ⟨_, ha⟩
    · rw [ha]
      exact hBasis b ((hEnumeration.2 b).mpr ⟨i, hi, hb⟩)
    · exact ha.symm ▸ hEmpty
  obtain ⟨pair, hPair⟩ := Z.2.pairing omega family
  obtain ⟨domain, hDomain⟩ := Z.2.union pair
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z domain
  let formula : MembershipLanguage.Formula (Fin 5) := maskedBasisEntryFormula 0 1 2 3 4
  let params : Fin 4 → Z.1.Carrier := ![omega, enumeration, u, empty]
  obtain ⟨graph, hGraph⟩ := zfcModel_separateMembershipFormula Z formula params square
  have hEntry (entry : Z.1.Carrier) : Z.1.mem entry graph ↔
      ∃ i a : Z.1.Carrier, Z.1.mem i omega ∧
        IsInternalMaskedBasisValue Z.1 enumeration u empty i a ∧
          Z.1.IsKuratowskiPair i a entry := by
    have hTruth : formula.Realize (Fin.snoc params entry) ↔
        ∃ i a : Z.1.Carrier, Z.1.mem i omega ∧
          IsInternalMaskedBasisValue Z.1 enumeration u empty i a ∧
            Z.1.IsKuratowskiPair i a entry :=
      maskedBasisEntryFormula_realizes Z.1 (Fin.snoc params entry) 0 1 2 3 4
    constructor
    · intro h
      exact hTruth.mp ((hGraph entry).mp h).2
    · rintro ⟨i, a, hi, ha, hEntryPair⟩
      have hiDomain := (hDomain i).mpr ⟨omega, (hPair omega).mpr (Or.inl rfl), hi⟩
      have haDomain := (hDomain a).mpr ⟨family, (hPair family).mpr (Or.inr rfl), hRange i a hi ha⟩
      exact (hGraph entry).mpr ⟨(hSquare entry).mpr ⟨i, a, hiDomain, haDomain, hEntryPair⟩,
        hTruth.mpr ⟨i, a, hi, ha, hEntryPair⟩⟩
  have hValue (i a : Z.1.Carrier) : InternalFunctionValue Z.1 graph i a ↔
      Z.1.mem i omega ∧ IsInternalMaskedBasisValue Z.1 enumeration u empty i a := by
    constructor
    · rintro ⟨entry, he, hp⟩
      obtain ⟨j, b, hj, hb, hp'⟩ := (hEntry entry).mp he
      obtain ⟨rfl, rfl⟩ :=
        ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_injective Z hp hp'
      exact ⟨hj, hb⟩
    · rintro ⟨hi, ha⟩
      obtain ⟨entry, hp⟩ := ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_exists Z i a
      exact ⟨entry, (hEntry entry).mpr ⟨i, a, hi, ha, hp⟩, hp⟩
  refine ⟨graph, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hValue⟩
  · intro entry he
    obtain ⟨i, a, hi, _, hp⟩ := (hEntry entry).mp he
    exact ⟨i, a, hi, hp⟩
  · intro i hi
    obtain ⟨b, entry, he, hp⟩ := hEnumeration.1.2.1 i hi
    have hb : InternalFunctionValue Z.1 enumeration i b := ⟨entry, he, hp⟩
    by_cases hSub : InternalSubset Z.1 b u
    · exact ⟨b, (hValue i b).mpr ⟨hi, b, hb, Or.inl ⟨hSub, rfl⟩⟩⟩
    · exact ⟨empty, (hValue i empty).mpr ⟨hi, b, hb, Or.inr ⟨hSub, rfl⟩⟩⟩
  · intro i a a' entry entry' he he' hp hp'
    obtain ⟨b, ⟨e, heB, hpB⟩, hCase⟩ := ((hValue i a).mp ⟨entry, he, hp⟩).2
    obtain ⟨b', ⟨e', heB', hpB'⟩, hCase'⟩ := ((hValue i a').mp ⟨entry', he', hp'⟩).2
    have hEq : b = b' := hEnumeration.1.2.2 i b b' e e' heB heB' hpB hpB'
    subst b'
    by_cases hSub : InternalSubset Z.1 b u <;> simp [hSub] at hCase hCase' <;>
      exact hCase.trans hCase'.symm
  · intro i a ha
    exact hRange i a ((hValue i a).mp ha).1 ((hValue i a).mp ha).2

/-- The range consists of the retained basic sets and the fallback when a basic set is discarded. -/
theorem internalMaskedBasisSequence_range (M : MembershipModel)
    {omega basis enumeration u empty graph : M.Carrier}
    (hEnumeration : IsInternalBasisEnumeration M omega basis enumeration)
    (hValue : ∀ i a : M.Carrier, InternalFunctionValue M graph i a ↔
      M.mem i omega ∧ IsInternalMaskedBasisValue M enumeration u empty i a)
    (a : M.Carrier) :
    (∃ i : M.Carrier, InternalFunctionValue M graph i a) ↔
      (M.mem a basis ∧ InternalSubset M a u) ∨
        (a = empty ∧ ∃ b : M.Carrier, M.mem b basis ∧ ¬ InternalSubset M b u) := by
  constructor
  · rintro ⟨i, ha⟩
    obtain ⟨hi, b, hb, hCase⟩ := (hValue i a).mp ha
    have hbBasis := (hEnumeration.2 b).mpr ⟨i, hi, hb⟩
    rcases hCase with ⟨hSub, ha⟩ | ⟨hMiss, ha⟩
    · exact Or.inl (ha.symm ▸ (show M.mem b basis ∧ InternalSubset M b u from ⟨hbBasis, hSub⟩))
    · exact Or.inr ⟨ha, b, hbBasis, hMiss⟩
  · rintro (⟨ha, hSub⟩ | ⟨hEmpty, b, hb, hMiss⟩)
    · obtain ⟨i, hi, hEnum⟩ := (hEnumeration.2 a).mp ha
      exact ⟨i, (hValue i a).mpr ⟨hi, a, hEnum, Or.inl ⟨hSub, rfl⟩⟩⟩
    · obtain ⟨i, hi, hEnum⟩ := (hEnumeration.2 b).mp hb
      exact ⟨i, (hValue i a).mpr ⟨hi, b, hEnum, Or.inr ⟨hMiss, hEmpty⟩⟩⟩

/-- A represented sigma family containing the basis contains every represented open. -/
theorem zfcModel_internalSigmaFamily_contains_opens_of_basis (Z : ZFCModel)
    (omega x opens basis enumeration family : Z.1.Carrier)
    (hCover : IsInternalBasisCover Z.1 x opens basis)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega basis enumeration)
    (hSigma : IsInternalSigmaFamily Z.1 omega x family)
    (hBasis : InternalSubset Z.1 basis family) : InternalSubset Z.1 opens family := by
  intro u hu
  obtain ⟨empty, hEmpty, hComplement⟩ := hSigma.2.2.1 x hSigma.2.1
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfcModel_internalMaskedBasisSequence Z omega basis enumeration family u empty
      hEnumeration hBasis hEmpty
  obtain ⟨v, hv, hUnion⟩ := hSigma.2.2.2 graph hGraph
  have hOpenUnion : IsInternalSequenceUnion Z.1 omega x graph u := by
    intro y
    constructor
    · intro hy
      obtain ⟨b, hb, hSub, hyb⟩ := hCover.2.2 u hu y hy
      obtain ⟨i, hi, hEnumValue⟩ := (hEnumeration.2 b).mp hb
      exact ⟨hCover.2.1 u hu y hy, i, b, hi,
        (hValue i b).mpr ⟨hi, b, hEnumValue, Or.inl ⟨hSub, rfl⟩⟩, hyb⟩
    · rintro ⟨_, i, a, _, ha, hy⟩
      obtain ⟨b, _, hCase⟩ := ((hValue i a).mp ha).2
      rcases hCase with ⟨hSub, rfl⟩ | ⟨_, rfl⟩
      · exact hSub y hy
      · exact (((hComplement y).mp hy).2 ((hComplement y).mp hy).1).elim
  have hEq := Z.2.extensionality u v (fun y => (hOpenUnion y).trans (hUnion y).symm)
  exact hEq.symm ▸ hv

/-- The smallest represented families generated by the basis and opens coincide. -/
theorem zfcModel_internalGeneratedSigmaFamily_basis_eq_opens (Z : ZFCModel)
    (omega x opens basis enumeration basisFamily openFamily : Z.1.Carrier)
    (hCover : IsInternalBasisCover Z.1 x opens basis)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega basis enumeration)
    (hBasisFamily : IsInternalGeneratedSigmaFamily Z.1 omega x basis basisFamily)
    (hOpenFamily : IsInternalGeneratedSigmaFamily Z.1 omega x opens openFamily) :
    basisFamily = openFamily := by
  have hBasisInOpen : InternalSubset Z.1 basis openFamily :=
    fun b hb => hOpenFamily.2.1 b (hCover.1 b hb)
  have hOpensInBasis : InternalSubset Z.1 opens basisFamily :=
    zfcModel_internalSigmaFamily_contains_opens_of_basis Z omega x opens basis enumeration
      basisFamily hCover hEnumeration hBasisFamily.1 hBasisFamily.2.1
  have hForward := hBasisFamily.2.2 openFamily hOpenFamily.1 hBasisInOpen
  have hBackward := hOpenFamily.2.2 basisFamily hBasisFamily.1 hOpensInBasis
  exact Z.2.extensionality basisFamily openFamily (fun a => ⟨hForward a, hBackward a⟩)

/-- The model has a common smallest sigma family generated by the basis and the opens. -/
theorem zfcModel_internalCommonBasisBorelFamily (Z : ZFCModel)
    (omega x opens basis enumeration : Z.1.Carrier)
    (hCover : IsInternalBasisCover Z.1 x opens basis)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega basis enumeration) :
    ∃ family, IsInternalGeneratedSigmaFamily Z.1 omega x basis family ∧
      IsInternalGeneratedSigmaFamily Z.1 omega x opens family := by
  obtain ⟨basisFamily, hBasis⟩ := zfcModel_internalGeneratedSigmaFamily Z omega x basis
    (fun b hb => hCover.2.1 b (hCover.1 b hb))
  obtain ⟨openFamily, hOpens⟩ := zfcModel_internalGeneratedSigmaFamily Z omega x opens hCover.2.1
  have hEq := zfcModel_internalGeneratedSigmaFamily_basis_eq_opens Z omega x opens basis enumeration
    basisFamily openFamily hCover hEnumeration hBasis hOpens
  exact ⟨basisFamily, hBasis, hEq.symm ▸ hOpens⟩

end Papers.DixmierSpectra260926319v2.Certificate
