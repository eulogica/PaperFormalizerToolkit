module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEnumerationFromInjection
public import Papers.DixmierSpectra260926319v2.Certificate.InternalEvaluationCylinderEnumeration
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaOrdinal

/-!
# Represented carriers for natural pairs and finite sequences

The model contains the set of function graphs from its finite ordinal
segments into omega. Injections into omega yield enumerations of this
set and the ordered pairs of naturals, with the empty sequence or
the pair of zeros as the fallback.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_exists)

/-- The family of function graphs from model-finite ordinal segments into omega. -/
def IsInternalFiniteNaturalSequenceFamily (M : MembershipModel) (omega family : M.Carrier) : Prop :=
  ∀ graph : M.Carrier, M.mem graph family ↔
    ∃ n : M.Carrier, M.mem n omega ∧ IsInternalSequenceIn M n omega graph

private noncomputable def finiteNaturalGraphAt {α : Type*} (omega graph : α) :
    MembershipLanguage.Formula α :=
  exOne fun i n => memAt n (i omega) ⊓ internalFunctionGraphIntoFormula n (i omega) (i graph)

private theorem finiteNaturalGraphAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega graph : α) :
    (finiteNaturalGraphAt omega graph).Realize v ↔
      ∃ n : M.Carrier, M.mem n (v omega) ∧ IsInternalSequenceIn M n (v omega) (v graph) := by
  simp only [finiteNaturalGraphAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    internalFunctionGraphIntoFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalFunctionGraphInto, IsInternalSequenceIn]

/-- Power Set and Separation represent the family of all internal finite natural sequences. -/
theorem zfcModel_internalFiniteNaturalSequenceFamily (Z : ZFCModel)
    {omega : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega) :
    ∃ family : Z.1.Carrier, IsInternalFiniteNaturalSequenceFamily Z.1 omega family := by
  obtain ⟨product, hProduct⟩ := zfcModel_kuratowskiProduct Z omega
  obtain ⟨powers, hPowers⟩ := Z.2.power_set product
  let formula : MembershipLanguage.Formula (Fin 2) := finiteNaturalGraphAt 0 1
  obtain ⟨family, hFamily⟩ := zfcModel_separateMembershipFormula Z formula ![omega] powers
  refine ⟨family, fun graph => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![omega] graph) ↔
      ∃ n : Z.1.Carrier, Z.1.mem n omega ∧ IsInternalSequenceIn Z.1 n omega graph :=
    finiteNaturalGraphAt_realizes Z.1 (Fin.snoc ![omega] graph) 0 1
  constructor
  · intro hg
    exact hTruth.mp ((hFamily graph).mp hg).2
  · rintro ⟨n, hn, hSeq⟩
    have hSub : InternalSubset Z.1 graph product := by
      intro p hp
      obtain ⟨i, a, hi, hPair⟩ := hSeq.1.1 p hp
      exact (hProduct p).mpr ⟨i, a, zfcModel_internalOmega_mem_downward Z hOmega hn hi,
        hSeq.2 i a ⟨p, hp, hPair⟩, hPair⟩
    exact (hFamily graph).mpr ⟨(hPowers graph).mpr hSub, hTruth.mpr ⟨n, hn, hSeq⟩⟩

/-- A represented injection of the finite natural sequences yields their internal enumeration. -/
theorem zfcModel_internalFiniteNaturalSequenceEnumeration_of_injection (Z : ZFCModel)
    {omega family injection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hFamily : IsInternalFiniteNaturalSequenceFamily Z.1 omega family)
    (hInj : IsInternalInjection Z.1 family omega injection) :
    ∃ enumeration : Z.1.Carrier,
      IsInternalFiniteCylinderSequenceEnumeration Z.1 omega omega enumeration := by
  obtain ⟨empty, hEmpty, hEmptyOmega⟩ := hOmega.1.1
  have hEmptySequence : IsInternalSequenceIn Z.1 empty omega empty := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact (hEmpty p hp).elim
    · intro i hi
      exact (hEmpty i hi).elim
    · intro _ _ _ p _ hp _ _ _
      exact (hEmpty p hp).elim
    · rintro _ _ ⟨p, hp, _⟩
      exact (hEmpty p hp).elim
  have hFallback : Z.1.mem empty family := (hFamily empty).mpr ⟨empty, hEmptyOmega, hEmptySequence⟩
  obtain ⟨enumeration, hEnumeration, _⟩ :=
    zfcModel_internalEnumerationFromInjection Z hInj hFallback
  exact ⟨enumeration, hEnumeration.1, fun graph => (hFamily graph).symm.trans (hEnumeration.2 graph)⟩

/-- An internal injection of the ordered pairs of naturals yields their internal enumeration. -/
theorem zfcModel_internalNaturalPairEnumeration_of_injection (Z : ZFCModel)
    {omega product injection : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (hProduct : ∀ p : Z.1.Carrier, Z.1.mem p product ↔
      ∃ i j : Z.1.Carrier, Z.1.mem i omega ∧ Z.1.mem j omega ∧ Z.1.IsKuratowskiPair i j p)
    (hInj : IsInternalInjection Z.1 product omega injection) :
    ∃ enumeration : Z.1.Carrier, IsInternalNaturalPairEnumeration Z.1 omega enumeration := by
  obtain ⟨zero, _, hZeroOmega⟩ := hOmega.1.1
  obtain ⟨p, hp⟩ := zfcModel_kuratowskiPair_exists Z zero zero
  have hFallback : Z.1.mem p product := (hProduct p).mpr ⟨zero, zero, hZeroOmega, hZeroOmega, hp⟩
  obtain ⟨enumeration, hEnumeration, _⟩ :=
    zfcModel_internalEnumerationFromInjection Z hInj hFallback
  exact ⟨enumeration, hEnumeration.1, fun pair => (hEnumeration.2 pair).symm.trans (hProduct pair)⟩

end Papers.DixmierSpectra260926319v2.Certificate
