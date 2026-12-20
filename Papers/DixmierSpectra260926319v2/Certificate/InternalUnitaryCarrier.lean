module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Mathlib.Algebra.Star.Unitary

/-!
# The represented carrier of unitary elements

The unitary test reads the adjoint and checks both products against the
specified unit. Separation applies the test to the supplied algebra set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- Both products of an algebra element with its represented adjoint are the unit. -/
def IsInternalUnitaryElement (M : MembershipModel)
    (algebra adjoint mul one u : M.Carrier) : Prop :=
  M.mem u algebra ∧
    ∃ v : M.Carrier, M.mem v algebra ∧ InternalFunctionValue M adjoint u v ∧
      InternalBinaryOperationValue M mul u v one ∧ InternalBinaryOperationValue M mul v u one

/-- The supplied set contains exactly the elements satisfying the represented unitary test. -/
def IsInternalUnitaryCarrier (M : MembershipModel)
    (algebra adjoint mul one unitaries : M.Carrier) : Prop :=
  ∀ u : M.Carrier, M.mem u unitaries ↔ IsInternalUnitaryElement M algebra adjoint mul one u

/-- The membership-language formula for the represented unitary test. -/
@[no_expose] noncomputable def internalUnitaryElementFormula {α : Type*}
    (algebra adjoint mul one u : α) : MembershipLanguage.Formula α :=
  memAt u algebra ⊓
    exOne fun lift v => memAt v (lift algebra) ⊓
      (valueAt (lift adjoint) (lift u) v ⊓
        (binaryValueAt (lift mul) (lift u) v (lift one) ⊓
          binaryValueAt (lift mul) v (lift u) (lift one)))

theorem internalUnitaryElementFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (algebra adjoint mul one u : α) :
    (internalUnitaryElementFormula algebra adjoint mul one u).Realize valuation ↔
      IsInternalUnitaryElement M (valuation algebra) (valuation adjoint) (valuation mul)
        (valuation one) (valuation u) := by
  simp only [internalUnitaryElementFormula, IsInternalUnitaryElement, Formula.realize_inf,
    realize_exOne M, realize_memAt M, realize_valueAt M, realize_binaryValueAt M,
    Sum.elim_inl, Sum.elim_inr]

/-- Separate the represented unitary elements from the represented algebra. -/
theorem zfcModel_internalUnitaryCarrier (Z : ZFCModel)
    (algebra adjoint mul one : Z.1.Carrier) :
    ∃ unitaries : Z.1.Carrier, IsInternalUnitaryCarrier Z.1 algebra adjoint mul one unitaries := by
  let formula : MembershipLanguage.Formula (Fin 5) := internalUnitaryElementFormula 0 1 2 3 4
  let params : Fin 4 → Z.1.Carrier := ![algebra, adjoint, mul, one]
  obtain ⟨unitaries, hSeparated⟩ := zfcModel_separateMembershipFormula Z formula params algebra
  refine ⟨unitaries, fun u => ?_⟩
  have hTruth : formula.Realize (Fin.snoc params u) ↔
      IsInternalUnitaryElement Z.1 algebra adjoint mul one u :=
    internalUnitaryElementFormula_realizes Z.1 (Fin.snoc params u) 0 1 2 3 4
  constructor
  · intro hu
    exact hTruth.mp ((hSeparated u).mp hu).2
  · intro hu
    exact (hSeparated u).mpr ⟨hu.1, hTruth.mpr hu⟩

/-- A faithful decoding of the represented operations identifies the represented unitary test
with ambient membership in the unitary submonoid. -/
theorem internalUnitaryElement_iff_decode_mem_unitary (M : MembershipModel)
    {A : Type*} [Monoid A] [StarMul A] {algebra adjoint mul one : M.Carrier}
    (decode : {x : M.Carrier // M.mem x algebra} ≃ A)
    (hOneMem : M.mem one algebra) (hOne : decode ⟨one, hOneMem⟩ = 1)
    (hAdjoint : ∀ u v : {x : M.Carrier // M.mem x algebra},
      InternalFunctionValue M adjoint u.val v.val ↔ decode v = star (decode u))
    (hMul : ∀ u v w : {x : M.Carrier // M.mem x algebra},
      InternalBinaryOperationValue M mul u.val v.val w.val ↔ decode w = decode u * decode v)
    (u : {x : M.Carrier // M.mem x algebra}) :
    IsInternalUnitaryElement M algebra adjoint mul one u.val ↔ decode u ∈ unitary A := by
  let oneCode : {x : M.Carrier // M.mem x algebra} := ⟨one, hOneMem⟩
  have hOneCode : decode oneCode = 1 := hOne
  rw [Unitary.mem_iff]
  constructor
  · rintro ⟨_, v, hv, hValue, hRight, hLeft⟩
    let adjointCode : {x : M.Carrier // M.mem x algebra} := ⟨v, hv⟩
    have hStar := (hAdjoint u adjointCode).mp hValue
    have hL := (hMul adjointCode u oneCode).mp hLeft
    have hR := (hMul u adjointCode oneCode).mp hRight
    rw [hOneCode, hStar] at hL hR
    exact ⟨hL.symm, hR.symm⟩
  · rintro ⟨hLeft, hRight⟩
    let adjointCode := decode.symm (star (decode u))
    have hStar : decode adjointCode = star (decode u) := decode.apply_symm_apply _
    refine ⟨u.property, adjointCode.val, adjointCode.property,
      (hAdjoint u adjointCode).mpr hStar, ?_, ?_⟩
    · exact (hMul u adjointCode oneCode).mpr (by rw [hOneCode, hStar, hRight])
    · exact (hMul adjointCode u oneCode).mpr (by rw [hOneCode, hStar, hLeft])

/-- The supplied algebra decoding restricts to an equivalence with the ambient unitary carrier. -/
noncomputable def internalUnitaryCarrierEquiv (M : MembershipModel)
    {A : Type*} [Monoid A] [StarMul A] {algebra adjoint mul one unitaries : M.Carrier}
    (hCarrier : IsInternalUnitaryCarrier M algebra adjoint mul one unitaries)
    (decode : {x : M.Carrier // M.mem x algebra} ≃ A)
    (hOneMem : M.mem one algebra) (hOne : decode ⟨one, hOneMem⟩ = 1)
    (hAdjoint : ∀ u v : {x : M.Carrier // M.mem x algebra},
      InternalFunctionValue M adjoint u.val v.val ↔ decode v = star (decode u))
    (hMul : ∀ u v w : {x : M.Carrier // M.mem x algebra},
      InternalBinaryOperationValue M mul u.val v.val w.val ↔ decode w = decode u * decode v) :
    {u : M.Carrier // M.mem u unitaries} ≃ unitary A := by
  let e : {u : M.Carrier // M.mem u unitaries} ≃
      {u : {x : M.Carrier // M.mem x algebra} //
        IsInternalUnitaryElement M algebra adjoint mul one u.val} :=
    { toFun := fun u =>
        let hu := (hCarrier u.val).mp u.property
        ⟨⟨u.val, hu.1⟩, hu⟩
      invFun := fun u => ⟨u.val.val, (hCarrier u.val.val).mpr u.property⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Subtype.ext rfl) }
  exact e.trans (decode.subtypeEquiv fun u =>
    internalUnitaryElement_iff_decode_mem_unitary M decode hOneMem hOne hAdjoint hMul u)

end Papers.DixmierSpectra260926319v2.Certificate
