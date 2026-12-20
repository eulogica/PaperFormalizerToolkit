module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace

/-!
# Inverse conjugation of represented pure states

The source and target are state graphs on the supplied algebra carrier.
At each element of this carrier the target value is the source value at
the product of the adjoint of the unitary, the element, and the unitary.
Separation collects the ordered pairs of pure states related in this way.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

/-- Inverse conjugation by a unitary from the represented algebra carrier. -/
def IsInternalPureStateInverseConjugate (M : MembershipModel)
    (algebra unitaries adjoint mul f g : M.Carrier) : Prop :=
  ∃ u uAdjoint : M.Carrier,
    M.mem u unitaries ∧ M.mem u algebra ∧ M.mem uAdjoint algebra ∧
      InternalFunctionValue M adjoint u uAdjoint ∧
      ∀ a : M.Carrier, M.mem a algebra →
        ∃ intermediate conjugated z : M.Carrier,
          M.mem intermediate algebra ∧ M.mem conjugated algebra ∧
            InternalBinaryOperationValue M mul uAdjoint a intermediate ∧
            InternalBinaryOperationValue M mul intermediate u conjugated ∧
            InternalFunctionValue M g a z ∧ InternalFunctionValue M f conjugated z

private noncomputable def inverseConjugateEvaluationAt {α : Type*}
    (algebra mul u uAdjoint f g a : α) : MembershipLanguage.Formula α :=
  exOne fun liftIntermediate intermediate => exOne fun liftConjugated conjugated =>
    exOne fun liftScalar z =>
      let liftOld := liftScalar ∘ liftConjugated ∘ liftIntermediate
      let intermediate' := liftScalar (liftConjugated intermediate)
      let conjugated' := liftScalar conjugated
      memAt intermediate' (liftOld algebra) ⊓
        (memAt conjugated' (liftOld algebra) ⊓
          (binaryValueAt (liftOld mul) (liftOld uAdjoint) (liftOld a) intermediate' ⊓
            (binaryValueAt (liftOld mul) intermediate' (liftOld u) conjugated' ⊓
              (valueAt (liftOld g) (liftOld a) z ⊓ valueAt (liftOld f) conjugated' z))))

private theorem inverseConjugateEvaluationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (algebra mul u uAdjoint f g a : α) :
    (inverseConjugateEvaluationAt algebra mul u uAdjoint f g a).Realize v ↔
      ∃ intermediate conjugated z : M.Carrier,
        M.mem intermediate (v algebra) ∧ M.mem conjugated (v algebra) ∧
          InternalBinaryOperationValue M (v mul) (v uAdjoint) (v a) intermediate ∧
          InternalBinaryOperationValue M (v mul) intermediate (v u) conjugated ∧
          InternalFunctionValue M (v g) (v a) z ∧ InternalFunctionValue M (v f) conjugated z := by
  simp only [inverseConjugateEvaluationAt, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_binaryValueAt M, realize_valueAt M, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr]

/-- The membership-language formula for inverse conjugation of two state graphs. -/
@[no_expose] noncomputable def internalPureStateInverseConjugacyFormula {α : Type*}
    (algebra unitaries adjoint mul f g : α) : MembershipLanguage.Formula α :=
  exOne fun liftUnitary u => exOne fun liftAdjoint uAdjoint =>
    let liftOld := liftAdjoint ∘ liftUnitary
    let u' := liftAdjoint u
    memAt u' (liftOld unitaries) ⊓
      (memAt u' (liftOld algebra) ⊓
        (memAt uAdjoint (liftOld algebra) ⊓
          (valueAt (liftOld adjoint) u' uAdjoint ⊓
            allOne fun liftInput a => (memAt a (liftInput (liftOld algebra))).imp
              (inverseConjugateEvaluationAt (liftInput (liftOld algebra))
                (liftInput (liftOld mul)) (liftInput u') (liftInput uAdjoint)
                (liftInput (liftOld f)) (liftInput (liftOld g)) a))))

theorem internalPureStateInverseConjugacyFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (algebra unitaries adjoint mul f g : α) :
    (internalPureStateInverseConjugacyFormula algebra unitaries adjoint mul f g).Realize v ↔
      IsInternalPureStateInverseConjugate M (v algebra) (v unitaries) (v adjoint) (v mul)
        (v f) (v g) := by
  simp only [internalPureStateInverseConjugacyFormula, IsInternalPureStateInverseConjugate,
    realize_exOne M, realize_allOne M, Formula.realize_inf, Formula.realize_imp, realize_memAt M,
    realize_valueAt M, inverseConjugateEvaluationAt_realizes M, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr]

/-- The inverse-conjugacy relation on the ordered square of the represented pure states. -/
@[no_expose] noncomputable def internalPureStateInnerOrbitPairFormula {α : Type*}
    (algebra unitaries adjoint mul pure pair : α) : MembershipLanguage.Formula α :=
  exOne fun liftSource f => exOne fun liftTarget g =>
    let liftOld := liftTarget ∘ liftSource
    let f' := liftTarget f
    memAt f' (liftOld pure) ⊓
      (memAt g (liftOld pure) ⊓
        (pairAt f' g (liftOld pair) ⊓
          internalPureStateInverseConjugacyFormula (liftOld algebra) (liftOld unitaries)
            (liftOld adjoint) (liftOld mul) f' g))

theorem internalPureStateInnerOrbitPairFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (algebra unitaries adjoint mul pure pair : α) :
    (internalPureStateInnerOrbitPairFormula algebra unitaries adjoint mul pure pair).Realize v ↔
      ∃ f g : M.Carrier, M.mem f (v pure) ∧ M.mem g (v pure) ∧
        M.IsKuratowskiPair f g (v pair) ∧
        IsInternalPureStateInverseConjugate M (v algebra) (v unitaries) (v adjoint) (v mul) f g := by
  simp only [internalPureStateInnerOrbitPairFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_pairAt M, internalPureStateInverseConjugacyFormula_realizes M,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- Separate the represented inverse-conjugacy relation from the pure-state square. -/
theorem zfcModel_internalPureStateInnerOrbitGraph (Z : ZFCModel)
    (algebra unitaries adjoint mul pure : Z.1.Carrier) :
    ∃ relation : Z.1.Carrier, ∀ pair : Z.1.Carrier, Z.1.mem pair relation ↔
      ∃ f g : Z.1.Carrier, Z.1.mem f pure ∧ Z.1.mem g pure ∧
        Z.1.IsKuratowskiPair f g pair ∧
        IsInternalPureStateInverseConjugate Z.1 algebra unitaries adjoint mul f g := by
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z pure
  let formula : MembershipLanguage.Formula (Fin 6) :=
    internalPureStateInnerOrbitPairFormula 0 1 2 3 4 5
  let params : Fin 5 → Z.1.Carrier := ![algebra, unitaries, adjoint, mul, pure]
  obtain ⟨relation, hRelation⟩ := zfcModel_separateMembershipFormula Z formula params square
  refine ⟨relation, fun pair => ?_⟩
  have hTruth : formula.Realize (Fin.snoc params pair) ↔
      ∃ f g : Z.1.Carrier, Z.1.mem f pure ∧ Z.1.mem g pure ∧
        Z.1.IsKuratowskiPair f g pair ∧
        IsInternalPureStateInverseConjugate Z.1 algebra unitaries adjoint mul f g :=
    internalPureStateInnerOrbitPairFormula_realizes Z.1 (Fin.snoc params pair) 0 1 2 3 4 5
  constructor
  · intro hPair
    exact hTruth.mp ((hRelation pair).mp hPair).2
  · rintro ⟨f, g, hf, hg, hPair, hConjugate⟩
    exact (hRelation pair).mpr
      ⟨(hSquare pair).mpr ⟨f, g, hf, hg, hPair⟩, hTruth.mpr ⟨f, g, hf, hg, hPair, hConjugate⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
