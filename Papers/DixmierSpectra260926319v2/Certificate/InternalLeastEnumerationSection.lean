module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaOrdinal

/-!
# Least-index sections of internal enumerations

Foundation produces a minimal member of the separated fiber. Internal
ordinal comparison makes that member unique. Replacement then collects
the least-index section without using the model's Choice field.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The specified index is a preimage with no strictly earlier preimage. -/
def IsInternalLeastEnumerationPreimage (M : MembershipModel)
    (omega enumeration value index : M.Carrier) : Prop :=
  M.mem index omega ∧ InternalFunctionValue M enumeration index value ∧
    ∀ earlier, M.mem earlier index → ¬ InternalFunctionValue M enumeration earlier value

@[no_expose] noncomputable def internalLeastEnumerationPreimageFormula {α : Type*}
    (omega enumeration value index : α) : MembershipLanguage.Formula α :=
  memAt index omega ⊓ (valueAt enumeration index value ⊓
    allOne fun lift earlier => (memAt earlier (lift index)).imp
      (valueAt (lift enumeration) earlier (lift value)).not)

theorem internalLeastEnumerationPreimageFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (omega enumeration value index : α) :
    (internalLeastEnumerationPreimageFormula omega enumeration value index).Realize v ↔
      IsInternalLeastEnumerationPreimage M (v omega) (v enumeration) (v value) (v index) := by
  simp only [internalLeastEnumerationPreimageFormula, IsInternalLeastEnumerationPreimage,
    Formula.realize_inf, realize_memAt M, realize_valueAt M, realize_allOne M,
    Formula.realize_imp, Formula.realize_not, Sum.elim_inl, Sum.elim_inr]

/-- A nonempty fiber of an internal enumeration has one least index. -/
theorem zfcModel_internalLeastEnumerationPreimage_existsUnique (Z : ZFCModel)
    {omega enumeration value : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hHas : ∃ k, Z.1.mem k omega ∧ InternalFunctionValue Z.1 enumeration k value) :
    ∃! k, IsInternalLeastEnumerationPreimage Z.1 omega enumeration value k := by
  let formula : MembershipLanguage.Formula (Fin 3) := valueAt 0 2 1
  let params : Fin 2 → Z.1.Carrier := ![enumeration, value]
  obtain ⟨fiber, hFiber⟩ := zfcModel_separateMembershipFormula Z formula params omega
  have hMem (k : Z.1.Carrier) : Z.1.mem k fiber ↔
      Z.1.mem k omega ∧ InternalFunctionValue Z.1 enumeration k value :=
    (hFiber k).trans (and_congr Iff.rfl (realize_valueAt Z.1 (Fin.snoc params k) 0 2 1))
  obtain ⟨k₀, hk₀⟩ := hHas
  obtain ⟨least, hLeast, hMinimal⟩ := Z.2.foundation fiber ⟨k₀, (hMem k₀).mpr hk₀⟩
  obtain ⟨hLeastOmega, hLeastValue⟩ := (hMem least).mp hLeast
  have hEarlier (i : Z.1.Carrier) (hi : Z.1.mem i least) :
      ¬ InternalFunctionValue Z.1 enumeration i value := by
    intro hValue
    exact hMinimal i hi ((hMem i).mpr
      ⟨zfcModel_internalOmega_mem_downward Z hOmega hLeastOmega hi, hValue⟩)
  refine ⟨least, ⟨hLeastOmega, hLeastValue, hEarlier⟩, ?_⟩
  rintro other ⟨hOther, hOtherValue, hOtherMinimal⟩
  have hOrdOther := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hOther).1
  have hOrdLeast := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hLeastOmega).1
  rcases zfcModel_membershipOrdinal_compare Z hOrdOther hOrdLeast with hEq | hLess | hMore
  · exact hEq
  · exact (hEarlier other hLess hOtherValue).elim
  · exact (hOtherMinimal least hMore hLeastValue).elim

/-- Replacement represents the section that selects a least index in each fiber. -/
theorem zfcModel_internalNaturalEnumerationSection (Z : ZFCModel)
    {omega target enumeration : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hSurj : ∀ value, Z.1.mem value target →
      ∃ k, Z.1.mem k omega ∧ InternalFunctionValue Z.1 enumeration k value) :
    ∃ inverse, IsInternalSequenceIn Z.1 target omega inverse ∧
      ∀ a k, InternalFunctionValue Z.1 inverse a k → InternalFunctionValue Z.1 enumeration k a := by
  let formula : MembershipLanguage.Formula (Fin 4) := internalLeastEnumerationPreimageFormula 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![omega, enumeration]
  have hAt (a k : Z.1.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params a) k) ↔
      IsInternalLeastEnumerationPreimage Z.1 omega enumeration a k :=
    internalLeastEnumerationPreimageFormula_realizes Z.1 (Fin.snoc (Fin.snoc params a) k) 0 1 2 3
  obtain ⟨inverse, hGraph, hValue⟩ :=
    zfcModel_graphOfRealizedFunction Z target formula params
      (IsInternalLeastEnumerationPreimage Z.1 omega enumeration) hAt
      (fun a ha => zfcModel_internalLeastEnumerationPreimage_existsUnique Z hOmega (hSurj a ha))
  exact ⟨inverse, ⟨hGraph, fun a k hk => ((hValue a k).mp hk).2.1⟩,
    fun a k hk => ((hValue a k).mp hk).2.2.1⟩

/-- Transport finite sequences via the canonical least-index section on internal omega. -/
theorem zfcModel_internalFiniteCylinderSequences_of_naturalIndexEnumeration (Z : ZFCModel)
    {omega cylinders enumeration naturalEnumeration : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hEnumeration : IsInternalBasisEnumeration Z.1 omega cylinders enumeration)
    (hNatural : IsInternalFiniteCylinderSequenceEnumeration Z.1 omega omega naturalEnumeration) :
    ∃ enumerated, IsInternalFiniteCylinderSequenceEnumeration Z.1 omega cylinders enumerated := by
  obtain ⟨_, hInverse, hSection⟩ :=
    zfcModel_internalNaturalEnumerationSection Z hOmega (fun a => (hEnumeration.2 a).mp)
  exact zfcModel_internalFiniteCylinderSequences_of_section Z omega cylinders enumeration
    naturalEnumeration hEnumeration hNatural hInverse hSection

end Papers.DixmierSpectra260926319v2.Certificate
