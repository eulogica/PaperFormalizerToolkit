module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFCountableSubsets
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFCountableEnumeration
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOrdinalImageCountable
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceRangeCode

/-!
# The represented range map

The range map on a represented sequence space is surjective onto the
represented nonempty countable subsets. Its kernel is equality of ranges.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF separateMembershipFormula kuratowskiPair_injective)

def IsInternalNonemptyCountableSubsetFamily (M : MembershipModel)
    (omega target family : M.Carrier) : Prop :=
  ∀ subset, M.mem subset family ↔ InternalSubset M subset target ∧
    (∃ injection, IsInternalInjection M subset omega injection) ∧ ∃ x, M.mem x subset

private noncomputable def nonemptyMembershipSetAt {α : Type*}
    (set : α) : MembershipLanguage.Formula α :=
  exOne fun i x => memAt x (i set)

private theorem realize_nonemptyMembershipSetAt {α : Type*}
    (M : MembershipModel) (valuation : α → M.Carrier) (set : α) :
    (nonemptyMembershipSetAt set).Realize valuation ↔ ∃ x, M.mem x (valuation set) := by
  simp only [nonemptyMembershipSetAt, realize_exOne M, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

theorem zfModel_nonemptyCountableSubsetFamily_exists (M : MembershipModel) (hZF : SatisfiesZF M)
    (omega target : M.Carrier) :
    ∃ family, IsInternalNonemptyCountableSubsetFamily M omega target family := by
  obtain ⟨allSubsets, hSubsets⟩ := zfModel_internalCountableSubsetFamily_exists M hZF omega target
  let formula : MembershipLanguage.Formula (Fin 1) := nonemptyMembershipSetAt 0
  let params : Fin 0 → M.Carrier := Fin.elim0
  obtain ⟨family, hFamily⟩ := separateMembershipFormula M hZF formula params allSubsets
  have hAt (subset : M.Carrier) : formula.Realize (Fin.snoc params subset) ↔
      ∃ x, M.mem x subset :=
    realize_nonemptyMembershipSetAt M (Fin.snoc params subset) 0
  refine ⟨family, fun subset => (hFamily subset).trans ?_⟩
  rw [hSubsets subset, hAt subset, and_assoc]

private theorem zfModel_internalIdentityInjection (M : MembershipModel) (hZF : SatisfiesZF M)
    (domain : M.Carrier) :
    ∃ graph, IsInternalInjection M domain domain graph := by
  let formula : MembershipLanguage.Formula (Fin 2) := (Term.var 1).equal (Term.var 0)
  let params : Fin 0 → M.Carrier := Fin.elim0
  have hAt (x y : M.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params x) y) ↔ y = x := by
    simp only [formula, Formula.realize_equal, Term.realize_var] <;> rfl
  obtain ⟨graph, hGraph, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF domain formula params
    (fun x y ↦ y = x) hAt (fun x _ => ⟨x, rfl, fun _ h ↦ h⟩)
  refine ⟨graph, hGraph, ?_, ?_⟩
  · intro x y hValue
    obtain ⟨hMem, hEq⟩ := (hLookup x y).mp hValue
    exact hEq.symm ▸ hMem
  · intro x x' y hx hx'
    exact ((hLookup x y).mp hx).2.symm.trans ((hLookup x' y).mp hx').2

/-- The represented range map hits exactly the represented nonempty countable subsets. -/
theorem zfModel_internalSequenceRangeSurjection (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target space family : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOrdinal : IsMembershipOrdinal M omega)
    (hSpace : ∀ sequence, M.mem sequence space ↔ IsInternalSequenceIn M omega target sequence)
    (hFamily : IsInternalNonemptyCountableSubsetFamily M omega target family) :
    ∃ graph, IsInternalSurjection M space family graph ∧
      ∀ sequence range, InternalFunctionValue M graph sequence range ↔
        M.mem sequence space ∧ IsInternalUnrestrictedRange M target sequence range := by
  obtain ⟨identity, hIdentity⟩ := zfModel_internalIdentityInjection M hZF omega
  obtain ⟨zero, _, hZero⟩ := hOmega.1.1
  have hRangeExists (sequence : M.Carrier) (hMember : M.mem sequence space) :
      ∃ range, M.mem range family ∧ IsInternalUnrestrictedRange M target sequence range := by
    have hSequence := (hSpace sequence).mp hMember
    obtain ⟨range, hRange, injection, hInjection⟩ :=
      zfModel_internalCountableImage_of_ordinal M hZF hOrdinal hSequence hIdentity
    obtain ⟨output, hOutput⟩ : ∃ output, InternalFunctionValue M sequence zero output :=
      hSequence.1.2.1 zero hZero
    have hNonempty : ∃ x, M.mem x range :=
      ⟨output, (hRange output).mpr ⟨hSequence.2 zero output hOutput, zero, hZero, hOutput⟩⟩
    refine ⟨range, (hFamily range).mpr
      ⟨fun x hx ↦ ((hRange x).mp hx).1, ⟨injection, hInjection⟩, hNonempty⟩, ?_⟩
    intro x
    refine (hRange x).trans (and_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨i, _, hValue⟩
      exact ⟨i, hValue⟩
    · rintro ⟨i, entry, hEntry, hPair⟩
      obtain ⟨j, _, hj, hPair'⟩ := hSequence.1.1 entry hEntry
      exact ⟨i, (kuratowskiPair_injective M hZF hPair hPair').1.symm ▸ hj, entry, hEntry, hPair⟩
  let formula : MembershipLanguage.Formula (Fin 3) := internalUnrestrictedRangeFormula 0 1 2
  let params : Fin 1 → M.Carrier := ![target]
  have hAt (sequence range : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params sequence) range) ↔
        IsInternalUnrestrictedRange M target sequence range :=
    internalUnrestrictedRangeFormula_realizes M (Fin.snoc (Fin.snoc params sequence) range) 0 1 2
  obtain ⟨graph, hGraph, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF space formula params
    (IsInternalUnrestrictedRange M target) hAt (by
      intro sequence hMember
      obtain ⟨range, _, hRange⟩ := hRangeExists sequence hMember
      exact ⟨range, hRange, fun other hOther =>
        hZF.extensionality other range fun x ↦ (hOther x).trans (hRange x).symm⟩)
  refine ⟨graph, ⟨hGraph, ?_, ?_⟩, hLookup⟩
  · intro sequence range hValue
    obtain ⟨hMem, hRange⟩ := (hLookup sequence range).mp hValue
    obtain ⟨other, hOther, hOtherRange⟩ := hRangeExists sequence hMem
    have hEq : other = range := hZF.extensionality other range fun x ↦
      (hOtherRange x).trans (hRange x).symm
    exact hEq ▸ hOther
  · intro range hMem
    obtain ⟨hSubset, hCountable, hNonempty⟩ := (hFamily range).mp hMem
    obtain ⟨sequence, hEnumeration⟩ := zfModel_internalCountableEnumeration M hZF hNonempty hCountable
    have hSequence : IsInternalSequenceIn M omega target sequence :=
      ⟨hEnumeration.1, fun i x hx ↦ hSubset x (hEnumeration.2.1 i x hx)⟩
    have hRange : IsInternalUnrestrictedRange M target sequence range := by
      intro x
      constructor
      · intro hx
        obtain ⟨i, _, hi⟩ := hEnumeration.2.2 x hx
        exact ⟨hSubset x hx, i, hi⟩
      · rintro ⟨_, i, hi⟩
        exact hEnumeration.2.1 i x hi
    have hMemSequence := (hSpace sequence).mpr hSequence
    exact ⟨sequence, hMemSequence, (hLookup sequence range).mpr ⟨hMemSequence, hRange⟩⟩

/-- Equality of the values of the range map is exactly equality of the represented ranges. -/
theorem internalSequenceRangeValue_eq_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target first second x y : M.Carrier}
    (hFirst : IsInternalSequenceIn M omega target first)
    (hSecond : IsInternalSequenceIn M omega target second)
    (hx : IsInternalUnrestrictedRange M target first x)
    (hy : IsInternalUnrestrictedRange M target second y) :
    x = y ↔ ∀ value, (∃ i, InternalFunctionValue M first i value) ↔
      ∃ j, InternalFunctionValue M second j value := by
  have hxAt (value : M.Carrier) : M.mem value x ↔ ∃ i, InternalFunctionValue M first i value := by
    refine (hx value).trans ⟨And.right, ?_⟩
    rintro ⟨i, hi⟩
    exact ⟨hFirst.2 i value hi, i, hi⟩
  have hyAt (value : M.Carrier) : M.mem value y ↔ ∃ i, InternalFunctionValue M second i value := by
    refine (hy value).trans ⟨And.right, ?_⟩
    rintro ⟨i, hi⟩
    exact ⟨hSecond.2 i value hi, i, hi⟩
  constructor
  · intro hEq value
    subst y
    exact (hxAt value).symm.trans (hyAt value)
  · intro hEqual
    exact hZF.extensionality x y fun value ↦
      (hxAt value).trans ((hEqual value).trans (hyAt value).symm)

end Papers.DixmierSpectra260926319v2.Certificate
