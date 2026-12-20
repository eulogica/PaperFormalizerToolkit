module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFPackedSequenceDecoding
public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableRangePartition

/-! The equal-range quotient on the represented real-code carrier. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- Pull equality of ranges back to the real-code carrier using the represented decoder.
The exact quotient still has no represented injection into the reals. -/
theorem zfModel_packedRangePartition_noInjection
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence square pairing : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence)
    (hSquare : IsInternalCartesianProduct M omega omega square)
    (hPairing : IsInternalInjection M square omega pairing) :
    ∃ space decode relation quotient,
      (∀ f, M.mem f space ↔ IsInternalSequenceIn M omega reals f) ∧
      IsInternalSurjection M reals space decode ∧
      (∀ r f, InternalFunctionValue M decode r f ↔
        M.mem r reals ∧ M.mem f space ∧ IsInternalPackedSequence M square pairing r f) ∧
      (∀ r s, InternalRelation M relation r s ↔
        ∃ f g, InternalFunctionValue M decode r f ∧ InternalFunctionValue M decode s g ∧
          IsInternalSequenceRangeEqual M f g) ∧
      Equivalence (fun r s : {r : M.Carrier // M.mem r reals} =>
        InternalRelation M relation r.val s.val) ∧
      IsInternalQuotientCarrier M reals relation quotient ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨space, hSpace⟩ := zfModel_internalSequenceSpace M hZF omega reals
  obtain ⟨decode, hDecode, hReadDecode⟩ :=
    zfModel_packedSequenceDecoder M hZF hReals hSquare hPairing hSpace
  obtain ⟨family, hFamily⟩ := zfModel_nonemptyCountableSubsetFamily_exists M hZF omega reals
  have hOrdinal := zfModel_internalOmega_isMembershipOrdinal M hZF hOmega
  obtain ⟨range, hRange, hReadRange⟩ :=
    zfModel_internalSequenceRangeSurjection M hZF hOmega hOrdinal hSpace hFamily
  obtain ⟨composed, hComposed, hRead⟩ := zfModel_internalSequenceComposition M hZF
    (left := decode) (right := range) ⟨hDecode.1, hDecode.2.1⟩ ⟨hRange.1, hRange.2.1⟩
  have hSurjection : IsInternalSurjection M reals family composed := by
    refine ⟨hComposed.1, hComposed.2, ?_⟩
    intro value hValue
    obtain ⟨f, hfMem, hOutput⟩ := hRange.2.2 value hValue
    obtain ⟨r, hrMem, hDecoded⟩ := hDecode.2.2 f hfMem
    exact ⟨r, hrMem, (hRead r value).mpr ⟨f, hDecoded, hOutput⟩⟩
  obtain ⟨relation, hRelation⟩ := zfModel_internalGraphKernel_exists M hZF reals composed
  obtain ⟨quotient, bijection, hQuotient, hBijection⟩ :=
    zfModel_internalSurjectionFiberBijection M hZF hSurjection
  have hRelated (r s : M.Carrier) : InternalRelation M relation r s ↔
      ∃ f g, InternalFunctionValue M decode r f ∧ InternalFunctionValue M decode s g ∧
        IsInternalSequenceRangeEqual M f g := by
    constructor
    · intro h
      obtain ⟨_, _, value, hr, hs⟩ := (hRelation r s).mp h
      obtain ⟨f, hf, hfRange⟩ := (hRead r value).mp hr
      obtain ⟨g, hg, hgRange⟩ := (hRead s value).mp hs
      exact ⟨f, g, hf, hg,
        (internalSequenceRangeValue_eq_iff M hZF
          ((hSpace f).mp (hDecode.2.1 r f hf)) ((hSpace g).mp (hDecode.2.1 s g hg))
          ((hReadRange f value).mp hfRange).2 ((hReadRange g value).mp hgRange).2).mp rfl⟩
    · rintro ⟨f, g, hf, hg, hEqRange⟩
      have hfMem := hDecode.2.1 r f hf
      have hgMem := hDecode.2.1 s g hg
      obtain ⟨x, hx⟩ : ∃ x, InternalFunctionValue M range f x := hRange.1.2.1 f hfMem
      obtain ⟨y, hy⟩ : ∃ y, InternalFunctionValue M range g y := hRange.1.2.1 g hgMem
      have hEq : x = y := (internalSequenceRangeValue_eq_iff M hZF
        ((hSpace f).mp hfMem) ((hSpace g).mp hgMem)
        ((hReadRange f x).mp hx).2 ((hReadRange g y).mp hy).2).mpr hEqRange
      subst y
      exact (hRelation r s).mpr ⟨((hReadDecode r f).mp hf).1, ((hReadDecode s g).mp hg).1,
        x, (hRead r x).mpr ⟨f, hf, hx⟩, (hRead s x).mpr ⟨g, hg, hy⟩⟩
  refine ⟨space, decode, relation, quotient, hSpace, hDecode, hReadDecode, hRelated, ?_,
    internalSurjectionFiberSet_isKernelQuotient M hSurjection hRelation hQuotient, ?_⟩
  · constructor
    · intro r
      obtain ⟨value, hValue⟩ : ∃ value, InternalFunctionValue M composed r.val value :=
        hComposed.1.2.1 r.val r.property
      exact (hRelation r.val r.val).mpr ⟨r.property, r.property, value, hValue, hValue⟩
    · intro r s h
      obtain ⟨hr, hs, value, hR, hS⟩ := (hRelation r.val s.val).mp h
      exact (hRelation s.val r.val).mpr ⟨hs, hr, value, hS, hR⟩
    · intro r s t hrs hst
      obtain ⟨hr, _, x, hR, hS⟩ := (hRelation r.val s.val).mp hrs
      obtain ⟨_, ht, y, hS', hT⟩ := (hRelation s.val t.val).mp hst
      have hEq := graphValue_unique M hComposed.1 hS hS'
      subst y
      exact (hRelation r.val t.val).mpr ⟨hr, ht, x, hR, hT⟩
  · rintro ⟨injection, hInjection⟩
    exact (zfModel_nonemptyCountableSubsets_noInjection_of_countableCover
      M hZF hOmega hOmegaOne hReals hCover hFamily)
      (zfModel_internalInjection_comp M hZF (left := bijection) (right := injection)
        hBijection.1 hInjection)

end Papers.DixmierSpectra260926319v2.Certificate
