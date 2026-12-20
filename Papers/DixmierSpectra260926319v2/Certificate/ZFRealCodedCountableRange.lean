module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFEqualRangeRealCode
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedRangeTests
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalPairing

/-!
# The represented real-coded obstruction under a countable cover

The same numerical pairing decodes the individual reals and the single
real storing the Borel tree. The rank-four evaluation agrees pointwise
with the equivalence relation on the actual represented quotient.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- Proposition cucc-partition's coded-Borel obstruction, with the real
code, valid tree, and noninjecting quotient in the same model. -/
theorem zfModel_countableCover_realCodedRangeQuotient
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence) :
    ∃ square pairing zero relation quotient code,
      IsInternalCartesianProduct M omega omega square ∧
      M.IsEmptySet zero ∧
      (∀ pair index, InternalFunctionValue M pairing pair index ↔
        M.mem pair square ∧ IsInternalNaturalPairCode M omega zero pair index) ∧
      M.mem code reals ∧ M.mem zero omega ∧
      Equivalence (fun r s : {r : M.Carrier // M.mem r reals} =>
        InternalRelation M relation r.val s.val) ∧
      IsInternalQuotientCarrier M reals relation quotient ∧
      (∃ tags : InternalBorelCodeTags M omega,
        (∀ t, IsInternalCodeNumeral M t.val (tags.tag t)) ∧
        InternalBorelCodeValidAt M tags pairing zero code 4 zero ∧
        ∀ first second, M.mem first reals → M.mem second reals →
          (InternalBorelCodeHoldsAt M tags pairing zero code first second 4 zero ↔
            InternalRelation M relation first second)) ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨square, hSquare⟩ := zfModel_internalCartesianProduct M hZF omega omega
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  obtain ⟨pairing, hPairing, hNumericalRead⟩ :=
    zfModel_internalNaturalPairInjection M hZF hOmega hZero hSquare
  obtain ⟨space, decode, relation, quotient, hSpace, hDecode, hRead, hRelation,
    hEquiv, hQuotient, hObstruction⟩ :=
    zfModel_packedRangePartition_noInjection M hZF hOmega hOmegaOne hReals hCover hSquare hPairing
  obtain ⟨code, hCode, tags, hTags, tree, hRoot⟩ :=
    zfModel_equalRangeTreeReal M hZF hOmega hZeroMem hZero hReals hSquare hPairing hNumericalRead
  refine ⟨square, pairing, zero, relation, quotient, code, hSquare, hZero, hNumericalRead,
    hCode, hZeroMem, hEquiv, hQuotient, ?_, hObstruction⟩
  refine ⟨tags, hTags, ?_, ?_⟩
  · simpa only [hRoot, EqualRangeTreeNode.depth] using
      zfModel_equalRangeTree_valid M hZF hSquare hPairing tree .root
  · intro first second hFirst hSecond
    simpa only [hRoot] using
      (zfModel_equalRangeTree_evaluates M hZF (left := first) (right := second)
        hSquare hPairing tree).trans
        (zfModel_packedRangeRelation_iff M hZF hReals hSquare hSpace hDecode hRead hRelation
          hFirst hSecond).symm

end Papers.DixmierSpectra260926319v2.Certificate
