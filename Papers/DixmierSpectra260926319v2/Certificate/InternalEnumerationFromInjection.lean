module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# Enumerations from represented injections into omega

The enumeration inverts the injection at each index in its range and
uses a fixed represented element at the remaining indices. Replacement
produces one graph on the entire model's omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)

/-- Invert a represented injection where possible and use the specified fallback elsewhere. -/
def IsInternalInverseEnumerationValue (M : MembershipModel)
    (injection fallback index value : M.Carrier) : Prop :=
  InternalFunctionValue M injection value index ∨
    (¬ ∃ b : M.Carrier, InternalFunctionValue M injection b index) ∧ value = fallback

private noncomputable def inverseEnumerationAt {α : Type*}
    (injection fallback index value : α) : MembershipLanguage.Formula α :=
  valueAt injection value index ⊔
    ((exOne fun i b => valueAt (i injection) b (i index)).not ⊓
      (Term.var value).equal (Term.var fallback))

private theorem inverseEnumerationAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (injection fallback index value : α) :
    (inverseEnumerationAt injection fallback index value).Realize v ↔
      IsInternalInverseEnumerationValue M (v injection) (v fallback) (v index) (v value) := by
  simp only [inverseEnumerationAt, IsInternalInverseEnumerationValue, Formula.realize_sup,
    Formula.realize_inf, Formula.realize_not, Formula.realize_equal, Term.realize_var,
    realize_exOne M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- A represented injection of a nonempty set into omega yields a represented
enumeration of the set on the entire omega. -/
theorem zfcModel_internalEnumerationFromInjection (Z : ZFCModel)
    {domain omega injection fallback : Z.1.Carrier}
    (hInj : IsInternalInjection Z.1 domain omega injection)
    (hFallback : Z.1.mem fallback domain) :
    ∃ enumeration, IsInternalBasisEnumeration Z.1 omega domain enumeration ∧
      ∀ i a, InternalFunctionValue Z.1 enumeration i a ↔ Z.1.mem i omega ∧
        IsInternalInverseEnumerationValue Z.1 injection fallback i a := by
  classical
  let formula : MembershipLanguage.Formula (Fin 4) := inverseEnumerationAt 0 1 2 3
  let params : Fin 2 → Z.1.Carrier := ![injection, fallback]
  have hRealizes (i a : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔
        IsInternalInverseEnumerationValue Z.1 injection fallback i a :=
    inverseEnumerationAt_realizes Z.1 (Fin.snoc (Fin.snoc params i) a) 0 1 2 3
  have hTotal (i : Z.1.Carrier) (_ : Z.1.mem i omega) :
      ∃! a, IsInternalInverseEnumerationValue Z.1 injection fallback i a := by
    by_cases h : ∃ b : Z.1.Carrier, InternalFunctionValue Z.1 injection b i
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, Or.inl hb, ?_⟩
      rintro a (ha | ⟨hn, _⟩)
      · exact hInj.2.2 a b i ha hb
      · exact (hn ⟨b, hb⟩).elim
    · refine ⟨fallback, Or.inr ⟨h, rfl⟩, ?_⟩
      rintro a (ha | ⟨_, ha⟩)
      · exact (h ⟨a, ha⟩).elim
      · exact ha
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z omega formula params
    (IsInternalInverseEnumerationValue Z.1 injection fallback) hRealizes hTotal
  refine ⟨graph, ⟨hGraph, fun a => ?_⟩, hValue⟩
  constructor
  · intro ha
    obtain ⟨i, p, hp, hPair⟩ := hInj.1.2.1 a ha
    have hLookup : InternalFunctionValue Z.1 injection a i := ⟨p, hp, hPair⟩
    have hi := hInj.2.1 a i hLookup
    exact ⟨i, hi, (hValue i a).mpr ⟨hi, Or.inl hLookup⟩⟩
  · rintro ⟨i, _, hLookup⟩
    rcases ((hValue i a).mp hLookup).2 with ⟨p, hp, hPair⟩ | ⟨_, hEq⟩
    · obtain ⟨b, j, hb, hPair'⟩ := hInj.1.1 p hp
      have hFirst : b = a := (zfcModel_kuratowskiPair_injective Z hPair' hPair).1
      exact hFirst ▸ hb
    · exact hEq.symm ▸ hFallback

end Papers.DixmierSpectra260926319v2.Certificate
