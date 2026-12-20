module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFLiteralQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.ZFNonemptyCountableSubsetObstruction

/-!
# The noninjecting quotient of the represented sequence space

The range map onto the nonempty countable subsets has equality of
ranges as its kernel. Its represented fibers form a quotient in
bijection with those subsets. Their noninjection transfers to this quotient.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

theorem zfModel_sequenceRangeQuotient_noInjection_of_countableCover
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOrdinal : IsMembershipOrdinal M omega)
    (hOmegaOne : IsInternalOmegaOne M omega omegaOne) (hReals : M.IsPowerSet omega reals)
    (hCover : IsInternalCountableCover M omega reals sequence) :
    ∃ space family graph quotient,
      (∀ f, M.mem f space ↔ IsInternalSequenceIn M omega reals f) ∧
      IsInternalNonemptyCountableSubsetFamily M omega reals family ∧
      IsInternalSurjection M space family graph ∧
      (∀ f r, InternalFunctionValue M graph f r ↔
        M.mem f space ∧ IsInternalUnrestrictedRange M reals f r) ∧
      (∀ fiber, M.mem fiber quotient ↔
        ∃ r, M.mem r family ∧ IsInternalRelationFiber M space graph r fiber) ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  obtain ⟨space, hSpace⟩ := zfModel_internalSequenceSpace M hZF omega reals
  obtain ⟨family, hFamily⟩ := zfModel_nonemptyCountableSubsetFamily_exists M hZF omega reals
  obtain ⟨graph, hGraph, hLookup⟩ :=
    zfModel_internalSequenceRangeSurjection M hZF hOmega hOrdinal hSpace hFamily
  obtain ⟨quotient, bijection, hQuotient, hBijection⟩ :=
    zfModel_internalSurjectionFiberBijection M hZF hGraph
  refine ⟨space, family, graph, quotient, hSpace, hFamily, hGraph, hLookup, hQuotient, ?_⟩
  rintro ⟨injection, hInjection⟩
  exact (zfModel_nonemptyCountableSubsets_noInjection_of_countableCover
    M hZF hOmega hOmegaOne hReals hCover hFamily)
    (zfModel_internalInjection_comp M hZF (left := bijection) (right := injection)
      hBijection.1 hInjection)

end Papers.DixmierSpectra260926319v2.Certificate
