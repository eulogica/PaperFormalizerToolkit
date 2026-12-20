module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalPairing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedRangeFormula

/-!
# The equal-range relation on all represented real codes

The triangular injection provides the bit positions. The semantic ZF
decoder makes the quotient a literal quotient of the real-code carrier.
The fixed membership-language test has the same interpretation as the
relation. A real serialization of the Borel operation tree is a further
construction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- The internal ZF pairing, rather than a supplied numerical decoder, suffices
for the quotient and the exact bit-test interpretation. -/
theorem zfModel_countableCoverPackedRangePartition
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence) :
    ∃ square pairing relation quotient,
      IsInternalCartesianProduct M omega omega square ∧
      IsInternalInjection M square omega pairing ∧
      Equivalence (fun r s : {r : M.Carrier // M.mem r reals} =>
        InternalRelation M relation r.val s.val) ∧
      IsInternalQuotientCarrier M reals relation quotient ∧
      (∀ r s, M.mem r reals → M.mem s reals →
        ((internalPackedRangeFormula (0 : Fin 4) 1 2 3).Realize ![omega, pairing, r, s] ↔
          InternalRelation M relation r s)) ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨square, hSquare⟩ := zfModel_internalCartesianProduct M hZF omega omega
  obtain ⟨zero, hZero, _⟩ := hOmega.1.1
  obtain ⟨pairing, hPairing, _⟩ :=
    zfModel_internalNaturalPairInjection M hZF hOmega hZero hSquare
  obtain ⟨space, decode, relation, quotient, hSpace, hDecode, hRead, hRelation,
    hEquiv, hQuotient, hObstruction⟩ :=
    zfModel_packedRangePartition_noInjection M hZF hOmega hOmegaOne hReals hCover hSquare hPairing
  refine ⟨square, pairing, relation, quotient, hSquare, hPairing, hEquiv, hQuotient, ?_,
    hObstruction⟩
  intro r s hr hs
  exact (internalPackedRangeFormula_realizes M ![omega, pairing, r, s] (0 : Fin 4) 1 2 3).trans
    (zfModel_packedRangeRelation_iff M hZF hReals hSquare hSpace hDecode hRead hRelation hr hs).symm

end Papers.DixmierSpectra260926319v2.Certificate
