module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphKernel
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaOrdinal
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceRangeObstruction

/-!
# The represented partition by equality of ranges

The relation is the kernel of the represented range map on sequences.
Its exact quotient carrier is the noninjecting set of fibers obtained
from the countable-cover hypothesis.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

def IsInternalSequenceRangeEqual (M : MembershipModel) (first second : M.Carrier) : Prop :=
  ∀ value, (∃ i, InternalFunctionValue M first i value) ↔
    ∃ j, InternalFunctionValue M second j value

/-- The partition by equality of ranges has a represented quotient that does
not inject into the reals under the countable-cover hypothesis. -/
theorem zfModel_countableRangePartition_noInjection
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence) :
    ∃ space relation quotient,
      (∀ f, M.mem f space ↔ IsInternalSequenceIn M omega reals f) ∧
      (∀ f g, InternalRelation M relation f g ↔
        M.mem f space ∧ M.mem g space ∧ IsInternalSequenceRangeEqual M f g) ∧
      Equivalence (fun f g : {f : M.Carrier // M.mem f space} =>
        InternalRelation M relation f.val g.val) ∧
      IsInternalQuotientCarrier M space relation quotient ∧
      ¬ ∃ injection, IsInternalInjection M quotient reals injection := by
  have hOrdinal := zfModel_internalOmega_isMembershipOrdinal M hZF hOmega
  obtain ⟨space, family, graph, quotient, hSpace, _, hGraph, hLookup, hFibers, hNoInjection⟩ :=
    zfModel_sequenceRangeQuotient_noInjection_of_countableCover
      M hZF hOmega hOrdinal hOmegaOne hReals hCover
  obtain ⟨relation, hKernel⟩ := zfModel_internalGraphKernel_exists M hZF space graph
  have hExact (f g : M.Carrier) : InternalRelation M relation f g ↔
      M.mem f space ∧ M.mem g space ∧ IsInternalSequenceRangeEqual M f g := by
    refine (hKernel f g).trans ⟨?_, ?_⟩
    · rintro ⟨hf, hg, value, hF, hG⟩
      have hRangeF := ((hLookup f value).mp hF).2
      have hRangeG := ((hLookup g value).mp hG).2
      exact ⟨hf, hg, (internalSequenceRangeValue_eq_iff M hZF
        ((hSpace f).mp hf) ((hSpace g).mp hg) hRangeF hRangeG).mp rfl⟩
    · rintro ⟨hf, hg, hEqual⟩
      obtain ⟨x, hx⟩ : ∃ x, InternalFunctionValue M graph f x := hGraph.1.2.1 f hf
      obtain ⟨y, hy⟩ : ∃ y, InternalFunctionValue M graph g y := hGraph.1.2.1 g hg
      have hEq := (internalSequenceRangeValue_eq_iff M hZF ((hSpace f).mp hf) ((hSpace g).mp hg)
        ((hLookup f x).mp hx).2 ((hLookup g y).mp hy).2).mpr hEqual
      subst y
      exact ⟨hf, hg, x, hx, hy⟩
  refine ⟨space, relation, quotient, hSpace, hExact, ?_,
    internalSurjectionFiberSet_isKernelQuotient M hGraph hKernel hFibers, hNoInjection⟩
  constructor
  · intro f
    exact (hExact f.val f.val).mpr ⟨f.property, f.property, fun _ => Iff.rfl⟩
  · intro f g h
    have hRange := ((hExact f.val g.val).mp h).2.2
    exact (hExact g.val f.val).mpr ⟨g.property, f.property, fun x ↦ (hRange x).symm⟩
  · intro f g h hfg hgh
    have hRangeFG := ((hExact f.val g.val).mp hfg).2.2
    have hRangeGH := ((hExact g.val h.val).mp hgh).2.2
    exact (hExact f.val h.val).mpr ⟨f.property, h.property, fun x ↦ (hRangeFG x).trans (hRangeGH x)⟩

end Papers.DixmierSpectra260926319v2.Certificate
