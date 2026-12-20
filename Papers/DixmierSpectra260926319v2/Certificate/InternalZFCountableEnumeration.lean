module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumerationFromInjection
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction
public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableCoverQuotientObstruction

/-!
# Enumerating represented nonempty countable sets in ZF

The enumeration inverts the represented injection at indices in its
range. At every other index it uses a single fixed member of the set.
Replacement collects the graph of this formula-defined function.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

/-- The value of the inverse enumeration, with the fixed fallback off the range. -/
@[no_expose] noncomputable def internalZFInverseEnumerationValueFormula {α : Type*}
    (injection fallback index value : α) : MembershipLanguage.Formula α :=
  valueAt injection value index ⊔
    ((exOne fun i b => valueAt (i injection) b (i index)).not ⊓
      (Term.var value).equal (Term.var fallback))

theorem internalZFInverseEnumerationValueFormula_realizes {α : Type*}
    (M : MembershipModel) (valuation : α → M.Carrier) (injection fallback index value : α) :
    (internalZFInverseEnumerationValueFormula injection fallback index value).Realize valuation ↔
      IsInternalInverseEnumerationValue M (valuation injection) (valuation fallback)
        (valuation index) (valuation value) := by
  simp only [internalZFInverseEnumerationValueFormula, IsInternalInverseEnumerationValue,
    Formula.realize_sup, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    Term.realize_var, realize_exOne M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- A represented injection into omega and one fallback member give an exact inverse enumeration. -/
theorem zfModel_internalEnumerationFromInjection (M : MembershipModel) (hZF : SatisfiesZF M)
    {subset omega injection fallback : M.Carrier}
    (hInj : IsInternalInjection M subset omega injection)
    (hFallback : M.mem fallback subset) :
    ∃ enumeration, IsInternalSurjection M omega subset enumeration ∧
      ∀ i a, InternalFunctionValue M enumeration i a ↔ M.mem i omega ∧
        IsInternalInverseEnumerationValue M injection fallback i a := by
  let formula : MembershipLanguage.Formula (Fin 4) :=
    internalZFInverseEnumerationValueFormula 0 1 2 3
  let params : Fin 2 → M.Carrier := ![injection, fallback]
  have hRealizes (i a : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔
        IsInternalInverseEnumerationValue M injection fallback i a :=
    internalZFInverseEnumerationValueFormula_realizes M
      (Fin.snoc (Fin.snoc params i) a) 0 1 2 3
  have hTotal (i : M.Carrier) (_ : M.mem i omega) :
      ∃! a, IsInternalInverseEnumerationValue M injection fallback i a := by
    classical
    by_cases h : ∃ b : M.Carrier, InternalFunctionValue M injection b i
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, Or.inl hb, ?_⟩
      rintro a (ha | ⟨hn, _⟩)
      · exact hInj.2.2 a b i ha hb
      · exact (hn ⟨b, hb⟩).elim
    · refine ⟨fallback, Or.inr ⟨h, rfl⟩, ?_⟩
      rintro a (ha | ⟨_, ha⟩)
      · exact (h ⟨a, ha⟩).elim
      · exact ha
  obtain ⟨enumeration, hGraph, hValue⟩ :=
    zfModel_graphOfRealizedFunction M hZF omega formula params
      (IsInternalInverseEnumerationValue M injection fallback) hRealizes hTotal
  refine ⟨enumeration, ⟨hGraph, ?_, ?_⟩, hValue⟩
  · intro i a ha
    rcases ((hValue i a).mp ha).2 with ⟨entry, hEntry, hPair⟩ | ⟨_, hEq⟩
    · obtain ⟨b, _, hb, hPair'⟩ := hInj.1.1 entry hEntry
      have hFirst : b = a := (kuratowskiPair_injective M hZF hPair' hPair).1
      exact hFirst ▸ hb
    · exact hEq.symm ▸ hFallback
  · intro a ha
    obtain ⟨i, entry, hEntry, hPair⟩ := hInj.1.2.1 a ha
    have hLookup : InternalFunctionValue M injection a i := ⟨entry, hEntry, hPair⟩
    have hi : M.mem i omega := hInj.2.1 a i hLookup
    exact ⟨i, hi, (hValue i a).mpr ⟨hi, Or.inl hLookup⟩⟩

/-- Every nonempty represented subset admitting an injection into omega has a represented
surjection from omega. -/
theorem zfModel_internalCountableEnumeration (M : MembershipModel) (hZF : SatisfiesZF M)
    {subset omega : M.Carrier} (hNonempty : ∃ a, M.mem a subset)
    (hCountable : ∃ injection, IsInternalInjection M subset omega injection) :
    ∃ enumeration, IsInternalSurjection M omega subset enumeration := by
  obtain ⟨fallback, hFallback⟩ := hNonempty
  obtain ⟨injection, hInj⟩ := hCountable
  obtain ⟨enumeration, hSurj, _⟩ :=
    zfModel_internalEnumerationFromInjection M hZF hInj hFallback
  exact ⟨enumeration, hSurj⟩

end Papers.DixmierSpectra260926319v2.Certificate
