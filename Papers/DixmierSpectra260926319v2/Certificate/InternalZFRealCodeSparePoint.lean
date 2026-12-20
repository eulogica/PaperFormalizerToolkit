module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteRecursionExistence
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
# A spare point in the represented real codes

Shifting every member of a represented subset of omega to its successor
gives another represented subset of omega. Foundation makes this operation
injective. The singleton of a represented empty set in omega is omitted.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)

/-- A real code obtained by shifting the members of a source code to their successors. -/
def IsInternalRealCodeShiftValue (M : MembershipModel) (source shifted : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z shifted ↔
    ∃ x : M.Carrier, M.mem x source ∧ M.IsSuccessor x z

private noncomputable def realCodeShiftMemberAt {α : Type*} (source z : α) :
    MembershipLanguage.Formula α :=
  exOne fun i x => memAt x (i source) ⊓ recursionPrefixSuccessorAt x (i z)

private theorem realCodeShiftMemberAt_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (source z : α) :
    (realCodeShiftMemberAt source z).Realize valuation ↔
      ∃ x : M.Carrier, M.mem x (valuation source) ∧ M.IsSuccessor x (valuation z) := by
  simp only [realCodeShiftMemberAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    recursionPrefixSuccessorAt_realizes M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalRealCodeShiftFormula {α : Type*}
    (source shifted : α) : MembershipLanguage.Formula α :=
  allOne fun i z => (memAt z (i shifted)).iff (realCodeShiftMemberAt (i source) z)

theorem internalRealCodeShiftFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (source shifted : α) :
    (internalRealCodeShiftFormula source shifted).Realize valuation ↔
      IsInternalRealCodeShiftValue M (valuation source) (valuation shifted) := by
  simp only [internalRealCodeShiftFormula, realize_allOne M, Formula.realize_iff,
    realize_memAt M, realCodeShiftMemberAt_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalRealCodeShiftValue]

/-- A common successor determines its predecessor by Pairing and Foundation. -/
theorem zfModel_internalSuccessor_predecessor_unique (M : MembershipModel) (hZF : SatisfiesZF M)
    {a b s : M.Carrier} (ha : M.IsSuccessor a s) (hb : M.IsSuccessor b s) : a = b := by
  rcases (hb a).mp ((ha a).mpr (Or.inr rfl)) with hab | hEq
  · rcases (ha b).mp ((hb b).mpr (Or.inr rfl)) with hba | hEq
    · obtain ⟨pair, hPair⟩ := hZF.pairing a b
      have haPair : M.mem a pair := (hPair a).mpr (Or.inl rfl)
      have hbPair : M.mem b pair := (hPair b).mpr (Or.inr rfl)
      obtain ⟨least, hLeast, hMinimal⟩ := hZF.foundation pair ⟨a, haPair⟩
      rcases (hPair least).mp hLeast with hA | hB
      · subst least
        exact (hMinimal b hba hbPair).elim
      · subst least
        exact (hMinimal a hab haPair).elim
    · exact hEq.symm
  · exact hEq

private theorem realCodeShift_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega reals source : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hReals : M.IsPowerSet omega reals) (hSource : M.mem source reals) :
    ∃! shifted, IsInternalRealCodeShiftValue M source shifted := by
  let formula : MembershipLanguage.Formula (Fin 2) := realCodeShiftMemberAt 0 1
  let params : Fin 1 → M.Carrier := ![source]
  obtain ⟨shifted, hShifted⟩ := separateMembershipFormula M hZF formula params omega
  have hAt (z : M.Carrier) : formula.Realize (Fin.snoc params z) ↔
      ∃ x : M.Carrier, M.mem x source ∧ M.IsSuccessor x z :=
    realCodeShiftMemberAt_realizes M (Fin.snoc params z) 0 1
  have hMembership : IsInternalRealCodeShiftValue M source shifted := by
    intro z
    constructor
    · intro hz
      exact (hAt z).mp ((hShifted z).mp hz).2
    · rintro ⟨x, hx, hs⟩
      have hxOmega : M.mem x omega := (hReals source).mp hSource x hx
      obtain ⟨s, hs', hsOmega⟩ := hOmega.1.2 x hxOmega
      have hEq : z = s := hZF.extensionality z s fun y => (hs y).trans (hs' y).symm
      exact (hShifted z).mpr ⟨hEq.symm ▸ hsOmega, (hAt z).mpr ⟨x, hx, hs⟩⟩
  exact ⟨shifted, hMembership, fun other hOther =>
    hZF.extensionality other shifted fun z => (hOther z).trans (hMembership z).symm⟩

/-- The represented real-code shift omits a supplied singleton of zero. -/
theorem zfModel_internalRealCodeShift_omitsSingletonZero (M : MembershipModel)
    (hZF : SatisfiesZF M) {omega reals zero spare : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hReals : M.IsPowerSet omega reals)
    (hZero : M.IsEmptySet zero) (hZeroOmega : M.mem zero omega)
    (hSpare : M.IsUnorderedPair zero zero spare) :
    ∃ shift, IsInternalInjection M reals reals shift ∧ M.mem spare reals ∧
      (∀ source, ¬ InternalFunctionValue M shift source spare) ∧
      ∀ source shifted, InternalFunctionValue M shift source shifted ↔
        M.mem source reals ∧ IsInternalRealCodeShiftValue M source shifted := by
  let formula : MembershipLanguage.Formula (Fin 2) := internalRealCodeShiftFormula 0 1
  let params : Fin 0 → M.Carrier := Fin.elim0
  have hRealizes (source shifted : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params source) shifted) ↔
        IsInternalRealCodeShiftValue M source shifted :=
    internalRealCodeShiftFormula_realizes M (Fin.snoc (Fin.snoc params source) shifted) 0 1
  obtain ⟨shift, hGraph, hValue⟩ :=
    zfModel_graphOfRealizedFunction M hZF reals formula params
      (IsInternalRealCodeShiftValue M) hRealizes
      (fun source hSource => realCodeShift_existsUnique M hZF hOmega hReals hSource)
  have hTransfer {source other shifted x : M.Carrier} (hSource : M.mem source reals)
      (hLeft : IsInternalRealCodeShiftValue M source shifted)
      (hRight : IsInternalRealCodeShiftValue M other shifted) (hx : M.mem x source) :
      M.mem x other := by
    have hxOmega : M.mem x omega := (hReals source).mp hSource x hx
    obtain ⟨s, hs, _⟩ := hOmega.1.2 x hxOmega
    obtain ⟨y, hy, hs'⟩ := (hRight s).mp ((hLeft s).mpr ⟨x, hx, hs⟩)
    exact (zfModel_internalSuccessor_predecessor_unique M hZF hs' hs) ▸ hy
  refine ⟨shift, ⟨hGraph, ?_, ?_⟩, ?_, ?_, hValue⟩
  · intro source shifted hs
    obtain ⟨hSource, hShifted⟩ := (hValue source shifted).mp hs
    apply (hReals shifted).mpr
    intro z hz
    obtain ⟨x, hx, hs⟩ := (hShifted z).mp hz
    have hxOmega : M.mem x omega := (hReals source).mp hSource x hx
    obtain ⟨s, hs', hsOmega⟩ := hOmega.1.2 x hxOmega
    have hEq : s = z := hZF.extensionality s z fun y => (hs' y).trans (hs y).symm
    exact hEq ▸ hsOmega
  · intro source other shifted hLeft hRight
    obtain ⟨hSource, hLeft⟩ := (hValue source shifted).mp hLeft
    obtain ⟨hOther, hRight⟩ := (hValue other shifted).mp hRight
    exact hZF.extensionality source other fun x =>
      ⟨hTransfer hSource hLeft hRight, hTransfer hOther hRight hLeft⟩
  · apply (hReals spare).mpr
    intro x hx
    rcases (hSpare x).mp hx with h | h <;> exact h.symm ▸ hZeroOmega
  · intro source hs
    have hZeroSpare : M.mem zero spare := (hSpare zero).mpr (Or.inl rfl)
    obtain ⟨x, _, hx⟩ := (((hValue source spare).mp hs).2 zero).mp hZeroSpare
    exact hZero x ((hx x).mpr (Or.inr rfl))

/-- The represented real codes admit an internal self-injection with a spare point. -/
theorem zfModel_internalRealCodeInjectionWithSparePoint (M : MembershipModel)
    (hZF : SatisfiesZF M) {omega reals : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hReals : M.IsPowerSet omega reals) :
    ∃ shift spare, IsInternalInjection M reals reals shift ∧ M.mem spare reals ∧
      (∀ source, ¬ InternalFunctionValue M shift source spare) ∧
      ∀ source shifted, InternalFunctionValue M shift source shifted ↔
        M.mem source reals ∧ IsInternalRealCodeShiftValue M source shifted := by
  obtain ⟨zero, hZero, hZeroOmega⟩ := hOmega.1.1
  obtain ⟨spare, hSpare⟩ := hZF.pairing zero zero
  obtain ⟨shift, hInjection, hSpareMem, hOmitted, hValue⟩ :=
    zfModel_internalRealCodeShift_omitsSingletonZero M hZF hOmega hReals hZero hZeroOmega hSpare
  exact ⟨shift, spare, hInjection, hSpareMem, hOmitted, hValue⟩

end Papers.DixmierSpectra260926319v2.Certificate
