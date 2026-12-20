module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalIntegerDifferenceGraph
public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalPairing

/-!
# Enumerating the represented integer carrier

Every integer class has a representative pair of model naturals.
Compose the represented enumeration of pairs with the represented
quotient projection to enumerate all integer classes.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)

/-- The model contains an enumeration onto its quotient of formal differences. -/
theorem zfcModel_internalIntegerEnumeration (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    ∃ product relation integers projection enumeration : Z.1.Carrier,
      (∀ p q : Z.1.Carrier, InternalRelation Z.1 relation p q ↔
        IsInternalIntegerDifferenceEquality Z.1 omega zero p q) ∧
      Equivalence (fun p q : {p : Z.1.Carrier // Z.1.mem p product} =>
        InternalRelation Z.1 relation p.val q.val) ∧
      IsInternalQuotientCarrier Z.1 product relation integers ∧
      IsInternalQuotientProjection Z.1 product relation projection ∧
      IsInternalBasisEnumeration Z.1 omega integers enumeration := by
  obtain ⟨product, relation, integers, projection, hProduct, hRelation, hEquiv, hIntegers, hProj⟩ :=
    zfcModel_internalIntegerCarrier Z hOmega hZero
  obtain ⟨pairs, hPairs⟩ := zfcModel_internalNaturalPairEnumeration Z hOmega hZero
  have hPairSequence : IsInternalSequenceIn Z.1 omega product pairs := by
    refine ⟨hPairs.1, ?_⟩
    intro i p hp
    obtain ⟨entry, he, hPair⟩ := hp
    obtain ⟨j, v, hj, hPair'⟩ := hPairs.1.1 entry he
    have hi : Z.1.mem i omega := (zfcModel_kuratowskiPair_injective Z hPair hPair').1.symm ▸ hj
    exact (hProduct p).mpr ((hPairs.2 p).mp ⟨i, hi, entry, he, hPair⟩)
  have hProjectionSequence : IsInternalSequenceIn Z.1 product integers projection :=
    ⟨hProj.1, fun p c hc => (hIntegers c).mpr ⟨p, (hProj.2 p c).mp hc⟩⟩
  obtain ⟨enumeration, hEnum, hLookup⟩ :=
    zfcModel_internalSequenceComposition Z hPairSequence hProjectionSequence
  refine ⟨product, relation, integers, projection, enumeration,
    hRelation, hEquiv, hIntegers, hProj, hEnum.1, fun c => ?_⟩
  constructor
  · intro hc
    obtain ⟨p, hp, hFiber⟩ := (hIntegers c).mp hc
    obtain ⟨i, hi, hPairValue⟩ := (hPairs.2 p).mpr ((hProduct p).mp hp)
    exact ⟨i, hi, (hLookup i c).mpr ⟨p, hPairValue, (hProj.2 p c).mpr ⟨hp, hFiber⟩⟩⟩
  · rintro ⟨i, _, hi⟩
    exact hEnum.2 i c hi

end Papers.DixmierSpectra260926319v2.Certificate
