module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
# Countable intersections in a represented sigma family over ZF

Functionality of the original graph and extensionality make each relative
complement unique. Replacement represents the sequence of complements, so
closure under represented unions and relative complements gives the
intersection.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private noncomputable def zfSigmaComplementAt {α : Type*}
    (base a b : α) : MembershipLanguage.Formula α :=
  allOne fun i x => (memAt x (i b)).iff (memAt x (i base) ⊓ (memAt x (i a)).not)

private theorem zfSigmaComplementAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (base a b : α) :
    (zfSigmaComplementAt base a b).Realize v ↔
      IsInternalComplement M (v base) (v a) (v b) := by
  simp only [zfSigmaComplementAt, IsInternalComplement, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, Formula.realize_not, realize_memAt M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def zfSigmaComplementValueAt {α : Type*}
    (base family graph index b : α) : MembershipLanguage.Formula α :=
  exOne fun i a =>
    valueAt (i graph) (i index) a ⊓ (memAt (i b) (i family) ⊓ zfSigmaComplementAt (i base) a (i b))

private theorem zfSigmaComplementValueAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (base family graph index b : α) :
    (zfSigmaComplementValueAt base family graph index b).Realize v ↔
      ∃ a, InternalFunctionValue M (v graph) (v index) a ∧ M.mem (v b) (v family) ∧
        IsInternalComplement M (v base) a (v b) := by
  simp only [zfSigmaComplementValueAt, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    realize_memAt M, zfSigmaComplementAt_realizes M, Sum.elim_inl, Sum.elim_inr]

/-- A represented sequence in a sigma family has a represented sequence of relative complements. -/
theorem zfModel_internalSigmaFamily_complementSequence (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega base family graph : M.Carrier} (hSigma : IsInternalSigmaFamily M omega base family)
    (hSequence : IsInternalSequenceIn M omega family graph) :
    ∃ complements : M.Carrier, IsInternalSequenceIn M omega family complements ∧
      ∀ i b : M.Carrier, InternalFunctionValue M complements i b ↔
        M.mem i omega ∧ ∃ a, InternalFunctionValue M graph i a ∧ M.mem b family ∧
          IsInternalComplement M base a b := by
  let formula : MembershipLanguage.Formula (Fin 5) := zfSigmaComplementValueAt 0 1 2 3 4
  let params : Fin 3 → M.Carrier := ![base, family, graph]
  let R (i b : M.Carrier) : Prop :=
    ∃ a, InternalFunctionValue M graph i a ∧ M.mem b family ∧ IsInternalComplement M base a b
  have hAt (i b : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) b) ↔ R i b :=
    zfSigmaComplementValueAt_realizes M (Fin.snoc (Fin.snoc params i) b) 0 1 2 3 4
  have hFunction (i : M.Carrier) (hi : M.mem i omega) : ∃! b, R i b := by
    obtain ⟨a, ha⟩ : ∃ a, InternalFunctionValue M graph i a := hSequence.1.2.1 i hi
    obtain ⟨b, hb, hComplement⟩ := hSigma.2.2.1 a (hSequence.2 i a ha)
    refine ⟨b, ⟨a, ha, hb, hComplement⟩, ?_⟩
    rintro b' ⟨a', ha', _, hComplement'⟩
    have haEq := graphValue_unique M hSequence.1 ha' ha
    subst a'
    exact hZF.extensionality b' b fun x ↦ (hComplement' x).trans (hComplement x).symm
  obtain ⟨complements, hGraph, hLookup⟩ :=
    zfModel_graphOfRealizedFunction M hZF omega formula params R hAt hFunction
  refine ⟨complements, ⟨hGraph, ?_⟩, hLookup⟩
  intro i b hb
  obtain ⟨_, _, hFamily, _⟩ := ((hLookup i b).mp hb).2
  exact hFamily

/-- A represented sigma family is closed under intersections relative to its base. -/
theorem zfModel_internalSigmaFamily_sequenceIntersection (M : MembershipModel)
    (hZF : SatisfiesZF M) {omega base family graph : M.Carrier}
    (hSigma : IsInternalSigmaFamily M omega base family)
    (hSequence : IsInternalSequenceIn M omega family graph) :
    ∃ intersection : M.Carrier, M.mem intersection family ∧
      ∀ x : M.Carrier, M.mem x intersection ↔ M.mem x base ∧
        ∀ i a : M.Carrier, M.mem i omega → InternalFunctionValue M graph i a → M.mem x a := by
  classical
  obtain ⟨complements, hComplementSequence, hLookup⟩ :=
    zfModel_internalSigmaFamily_complementSequence M hZF hSigma hSequence
  obtain ⟨union, hUnionFamily, hUnion⟩ := hSigma.2.2.2 complements hComplementSequence
  obtain ⟨intersection, hIntersectionFamily, hIntersection⟩ := hSigma.2.2.1 union hUnionFamily
  refine ⟨intersection, hIntersectionFamily, fun x ↦ (hIntersection x).trans ?_⟩
  constructor
  · rintro ⟨hxBase, hxNotUnion⟩
    refine ⟨hxBase, ?_⟩
    intro i a hi hValue
    by_contra hxNotA
    obtain ⟨b, hb, hComplement⟩ := hSigma.2.2.1 a (hSequence.2 i a hValue)
    have hValueB := (hLookup i b).mpr ⟨hi, a, hValue, hb, hComplement⟩
    have hxb := (hComplement x).mpr ⟨hxBase, hxNotA⟩
    exact hxNotUnion ((hUnion x).mpr ⟨hxBase, i, b, hi, hValueB, hxb⟩)
  · rintro ⟨hxBase, hAll⟩
    refine ⟨hxBase, ?_⟩
    intro hxUnion
    obtain ⟨_, i, b, hi, hValueB, hxb⟩ := (hUnion x).mp hxUnion
    obtain ⟨_, a, hValueA, _, hComplement⟩ := (hLookup i b).mp hValueB
    exact ((hComplement x).mp hxb).2 (hAll i a hi hValueA)

end Papers.DixmierSpectra260926319v2.Certificate
