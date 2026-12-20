module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSurjectionFibers
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
# Countable images of represented ordinal-indexed functions

Separation forms the image in the given target. Each represented fiber
over an image point has a unique least member by Foundation and ordinal
comparability. Replacement forms the graph of these least preimages,
which injects the image into the domain ordinal.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open ForcingSemantics (IsMembershipOrdinal)
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- A preimage in the ordinal with no strictly earlier preimage. -/
def IsInternalLeastOrdinalPreimage (M : MembershipModel)
    (ordinal graph output index : M.Carrier) : Prop :=
  M.mem index ordinal ∧ InternalFunctionValue M graph index output ∧
    ∀ earlier, M.mem earlier index → ¬ InternalFunctionValue M graph earlier output

/-- The membership-language formula defining the least preimage of an output. -/
@[no_expose] noncomputable def internalLeastOrdinalPreimageFormula {α : Type*}
    (ordinal graph output index : α) : MembershipLanguage.Formula α :=
  memAt index ordinal ⊓ (valueAt graph index output ⊓
    allOne fun i earlier =>
      (memAt earlier (i index)).imp (valueAt (i graph) earlier (i output)).not)

theorem internalLeastOrdinalPreimageFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (ordinal graph output index : α) :
    (internalLeastOrdinalPreimageFormula ordinal graph output index).Realize valuation ↔
      IsInternalLeastOrdinalPreimage M (valuation ordinal) (valuation graph)
        (valuation output) (valuation index) := by
  simp only [internalLeastOrdinalPreimageFormula, IsInternalLeastOrdinalPreimage,
    Formula.realize_inf, realize_memAt M, realize_valueAt M, realize_allOne M,
    Formula.realize_imp, Formula.realize_not, Sum.elim_inl, Sum.elim_inr]

/-- Every nonempty represented fiber in an ordinal has a unique least preimage. -/
theorem zfModel_internalLeastOrdinalPreimage_existsUnique (M : MembershipModel)
    (hZF : SatisfiesZF M) {ordinal graph output : M.Carrier}
    (hOrdinal : IsMembershipOrdinal M ordinal)
    (hPreimage : ∃ index, M.mem index ordinal ∧ InternalFunctionValue M graph index output) :
    ∃! index, IsInternalLeastOrdinalPreimage M ordinal graph output index := by
  obtain ⟨fiber, hFiber, _⟩ :=
    zfModel_internalFunctionFiber_existsUnique M hZF ordinal graph output
  have hAt (index : M.Carrier) :
      M.mem index fiber ↔ M.mem index ordinal ∧ InternalFunctionValue M graph index output := by
    simpa only [InternalRelation, InternalFunctionValue,
      ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton,
      ForcingSemantics.IsUnorderedPair, MembershipModel.IsKuratowskiPair,
      MembershipModel.IsUnorderedPair] using hFiber index
  obtain ⟨index, hIndex⟩ := hPreimage
  obtain ⟨least, hLeast, hMinimal⟩ := hZF.foundation fiber ⟨index, (hAt index).mpr hIndex⟩
  obtain ⟨hLeastOrdinal, hLeastValue⟩ := (hAt least).mp hLeast
  have hFirst : IsInternalLeastOrdinalPreimage M ordinal graph output least := by
    refine ⟨hLeastOrdinal, hLeastValue, ?_⟩
    intro earlier hEarlier hValue
    exact hMinimal earlier hEarlier
      ((hAt earlier).mpr ⟨hOrdinal.1 least hLeastOrdinal earlier hEarlier, hValue⟩)
  refine ⟨least, hFirst, ?_⟩
  intro other hOther
  rcases hOrdinal.2.2 other hOther.1 least hLeastOrdinal with hEq | hBefore | hAfter
  · exact hEq
  · exact (hFirst.2.2 other hBefore hOther.2.1).elim
  · exact (hOther.2.2 least hAfter hLeastValue).elim

private noncomputable def ordinalImageMemberAt {α : Type*}
    (ordinal graph output : α) : MembershipLanguage.Formula α :=
  exOne fun i index => memAt index (i ordinal) ⊓ valueAt (i graph) index (i output)

private theorem realize_ordinalImageMemberAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (ordinal graph output : α) :
    (ordinalImageMemberAt ordinal graph output).Realize valuation ↔
      ∃ index, M.mem index (valuation ordinal) ∧
        InternalFunctionValue M (valuation graph) index (valuation output) := by
  simp only [ordinalImageMemberAt, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- The represented image of a function on a countable ordinal is countable. -/
theorem zfModel_internalCountableImage_of_ordinal (M : MembershipModel) (hZF : SatisfiesZF M)
    {ordinal target omega graph count : M.Carrier}
    (hOrdinal : IsMembershipOrdinal M ordinal)
    (hGraph : IsInternalSequenceIn M ordinal target graph)
    (hCount : IsInternalInjection M ordinal omega count) :
    ∃ image,
      (∀ output, M.mem output image ↔ M.mem output target ∧
        ∃ index, M.mem index ordinal ∧ InternalFunctionValue M graph index output) ∧
      ∃ injection, IsInternalInjection M image omega injection := by
  let formula : MembershipLanguage.Formula (Fin 3) := ordinalImageMemberAt 0 1 2
  let params : Fin 2 → M.Carrier := ![ordinal, graph]
  obtain ⟨image, hImage⟩ := separateMembershipFormula M hZF formula params target
  have hAt (output : M.Carrier) : formula.Realize (Fin.snoc params output) ↔
      ∃ index, M.mem index ordinal ∧ InternalFunctionValue M graph index output :=
    realize_ordinalImageMemberAt M (Fin.snoc params output) 0 1 2
  have hRange (output : M.Carrier) : M.mem output image ↔ M.mem output target ∧
      ∃ index, M.mem index ordinal ∧ InternalFunctionValue M graph index output :=
    (hImage output).trans (and_congr Iff.rfl (hAt output))
  let firstFormula : MembershipLanguage.Formula (Fin 4) :=
    internalLeastOrdinalPreimageFormula 0 1 2 3
  have hFirstAt (output index : M.Carrier) :
      firstFormula.Realize (Fin.snoc (Fin.snoc params output) index) ↔
        IsInternalLeastOrdinalPreimage M ordinal graph output index :=
    internalLeastOrdinalPreimageFormula_realizes M (Fin.snoc (Fin.snoc params output) index) 0 1 2 3
  obtain ⟨first, hFirstGraph, hLookup⟩ := zfModel_graphOfRealizedFunction M hZF image
    firstFormula params (IsInternalLeastOrdinalPreimage M ordinal graph) hFirstAt
    (fun output hOutput => zfModel_internalLeastOrdinalPreimage_existsUnique M hZF hOrdinal
      ((hRange output).mp hOutput).2)
  have hFirstInjection : IsInternalInjection M image ordinal first := by
    refine ⟨hFirstGraph, ?_, ?_⟩
    · intro output index hValue
      exact ((hLookup output index).mp hValue).2.1
    · intro output other index hValue hOther
      exact graphValue_unique M hGraph.1
        ((hLookup output index).mp hValue).2.2.1 ((hLookup other index).mp hOther).2.2.1
  exact ⟨image, hRange, zfModel_internalInjection_comp M hZF hFirstInjection hCount⟩

end Papers.DixmierSpectra260926319v2.Certificate
