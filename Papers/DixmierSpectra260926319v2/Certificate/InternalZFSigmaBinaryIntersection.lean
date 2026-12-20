module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSigmaIntersections

/-!
# Binary intersections in a represented sigma family over ZF

The represented sequence takes the left value at zero and the right value
at every other index. Both values occur because zero and its successor
belong to the represented omega and are distinct.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private noncomputable def zfSigmaBinaryIntersectionValueAt {α : Type*}
    (zero left right i a : α) : MembershipLanguage.Formula α :=
  (((Term.var i).equal (Term.var zero)) ⊓ ((Term.var a).equal (Term.var left))) ⊔
    (((Term.var i).equal (Term.var zero)).not ⊓ ((Term.var a).equal (Term.var right)))

private theorem zfSigmaBinaryIntersectionValueAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (zero left right i a : α) :
    (zfSigmaBinaryIntersectionValueAt zero left right i a).Realize v ↔
      (v i = v zero ∧ v a = v left) ∨ (v i ≠ v zero ∧ v a = v right) := by
  simp only [zfSigmaBinaryIntersectionValueAt, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, Term.realize_var]

/-- A represented sigma family is closed under binary intersections relative to its base. -/
theorem zfModel_internalSigmaFamily_binaryIntersection (M : MembershipModel)
    (hZF : SatisfiesZF M) {omega base family left right : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hSigma : IsInternalSigmaFamily M omega base family)
    (hLeft : M.mem left family) (hRight : M.mem right family) :
    ∃ result : M.Carrier, M.mem result family ∧
      ∀ x : M.Carrier, M.mem x result ↔ M.mem x base ∧ M.mem x left ∧ M.mem x right := by
  classical
  obtain ⟨zero, hZero, hZeroOmega⟩ := hOmega.1.1
  obtain ⟨one, hOne, hOneOmega⟩ := hOmega.1.2 zero hZeroOmega
  have hOneNe : one ≠ zero := by
    intro hEq
    have hInOne : M.mem zero one := (hOne zero).mpr (Or.inr rfl)
    exact hZero zero (hEq ▸ hInOne)
  let formula : MembershipLanguage.Formula (Fin 5) := zfSigmaBinaryIntersectionValueAt 0 1 2 3 4
  let params : Fin 3 → M.Carrier := ![zero, left, right]
  let R (i a : M.Carrier) : Prop := (i = zero ∧ a = left) ∨ (i ≠ zero ∧ a = right)
  have hAt (i a : M.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔ R i a :=
    zfSigmaBinaryIntersectionValueAt_realizes M (Fin.snoc (Fin.snoc params i) a) 0 1 2 3 4
  have hFunction (i : M.Carrier) (_hi : M.mem i omega) : ∃! a, R i a := by
    by_cases hEq : i = zero
    · refine ⟨left, Or.inl ⟨hEq, rfl⟩, ?_⟩
      intro a ha
      rcases ha with ⟨_, ha⟩ | ⟨hNe, _⟩
      · exact ha
      · exact (hNe hEq).elim
    · refine ⟨right, Or.inr ⟨hEq, rfl⟩, ?_⟩
      intro a ha
      rcases ha with ⟨hi, _⟩ | ⟨_, ha⟩
      · exact (hEq hi).elim
      · exact ha
  obtain ⟨graph, hGraph, hLookup⟩ :=
    zfModel_graphOfRealizedFunction M hZF omega formula params R hAt hFunction
  have hSequence : IsInternalSequenceIn M omega family graph := by
    refine ⟨hGraph, ?_⟩
    intro i a hValue
    rcases ((hLookup i a).mp hValue).2 with ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ha.symm ▸ hLeft
    · exact ha.symm ▸ hRight
  have hAtZero : InternalFunctionValue M graph zero left :=
    (hLookup zero left).mpr ⟨hZeroOmega, Or.inl ⟨rfl, rfl⟩⟩
  have hAtOne : InternalFunctionValue M graph one right :=
    (hLookup one right).mpr ⟨hOneOmega, Or.inr ⟨hOneNe, rfl⟩⟩
  obtain ⟨result, hResultFamily, hResult⟩ :=
    zfModel_internalSigmaFamily_sequenceIntersection M hZF hSigma hSequence
  refine ⟨result, hResultFamily, fun x ↦ (hResult x).trans ?_⟩
  constructor
  · rintro ⟨hxBase, hAll⟩
    exact ⟨hxBase, hAll zero left hZeroOmega hAtZero, hAll one right hOneOmega hAtOne⟩
  · rintro ⟨hxBase, hxLeft, hxRight⟩
    refine ⟨hxBase, ?_⟩
    intro i a _ hValue
    rcases ((hLookup i a).mp hValue).2 with ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ha.symm ▸ hxLeft
    · exact ha.symm ▸ hxRight

end Papers.DixmierSpectra260926319v2.Certificate
