module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# The represented range of an internal enumeration

Replacement collects the values of the original graph on its exact domain.
When the domain is the model's omega, the same graph enumerates this range.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_replacementImageWithParams)

/-- A represented sequence has a represented range, indexed by its original exact domain. -/
theorem zfcModel_internalEnumeration_range (Z : ZFCModel)
    {indices carrier graph : Z.1.Carrier} (hGraph : IsInternalSequenceIn Z.1 indices carrier graph) :
    ∃ range : Z.1.Carrier,
      IsInternalBasisEnumeration Z.1 indices range graph ∧ InternalSubset Z.1 range carrier := by
  let formula : MembershipLanguage.Formula (Fin 3) := valueAt 0 1 2
  let params : Fin 1 → Z.1.Carrier := ![graph]
  have hAt (i a : Z.1.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔
      InternalFunctionValue Z.1 graph i a :=
    realize_valueAt Z.1 (Fin.snoc (Fin.snoc params i) a) 0 1 2
  have hTotal (i : Z.1.Carrier) (hi : Z.1.mem i indices) :
      ∃! a, formula.Realize (Fin.snoc (Fin.snoc params i) a) := by
    obtain ⟨a, p, hp, hpPair⟩ := hGraph.1.2.1 i hi
    have ha : InternalFunctionValue Z.1 graph i a := ⟨p, hp, hpPair⟩
    exact ⟨a, (hAt i a).mpr ha, fun b hb => graphValue_unique Z.1 hGraph.1 ((hAt i b).mp hb) ha⟩
  obtain ⟨range, hRange⟩ := zfcModel_replacementImageWithParams Z formula params indices hTotal
  have hValues (a : Z.1.Carrier) : Z.1.mem a range ↔
      ∃ i : Z.1.Carrier, Z.1.mem i indices ∧ InternalFunctionValue Z.1 graph i a := by
    simpa only [hAt] using hRange a
  refine ⟨range, ⟨hGraph.1, hValues⟩, ?_⟩
  intro a ha
  obtain ⟨i, _, hValue⟩ := (hValues a).mp ha
  exact hGraph.2 i a hValue

end Papers.DixmierSpectra260926319v2.Certificate
