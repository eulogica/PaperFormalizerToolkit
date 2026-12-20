module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSurjectionFibers
public import Toolkit.Foundations.SetTheory.ModelZFKuratowskiPair

/-!
# A prefix-range recursion cannot repeat a value

The ordinal recursion in the countable-cover argument sends an initial
range to its real code. If a represented output has any preimage,
Foundation gives its first preimage in the represented fiber. A later
preimage would give the same code to two prefix ranges, forcing the earlier
range to contain that output. This contradicts the choice of first preimage.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

def IsInternalPrefixRange (M : MembershipModel)
    (reals graph ordinal range : M.Carrier) : Prop :=
  ∀ x, M.mem x range ↔
    M.mem x reals ∧ ∃ earlier, M.mem earlier ordinal ∧ InternalFunctionValue M graph earlier x

/-- A represented graph satisfying the prefix-range rule is injective on its ordinal domain. -/
theorem internalPrefixRangeRecursion_injective (M : MembershipModel) (hZF : SatisfiesZF M)
    {ordinal reals family code graph : M.Carrier}
    (hOrdinal : IsMembershipOrdinal M ordinal)
    (hCode : IsInternalInjection M family reals code)
    (hGraph : IsInternalSequenceIn M ordinal reals graph)
    (hStep : ∀ index output, M.mem index ordinal → InternalFunctionValue M graph index output →
      ∃ range, IsInternalPrefixRange M reals graph index range ∧
        InternalFunctionValue M code range output) :
    IsInternalInjection M ordinal reals graph := by
  refine ⟨hGraph.1, hGraph.2, ?_⟩
  intro x y output hx hy
  have hDomain {index : M.Carrier} (hValue : InternalFunctionValue M graph index output) :
      M.mem index ordinal := by
    obtain ⟨entry, hxEntry, hPair⟩ := hValue
    obtain ⟨index', _, hIndex', hPair'⟩ := hGraph.1.1 entry hxEntry
    exact (kuratowskiPair_injective M hZF hPair hPair').1.symm ▸ hIndex'
  obtain ⟨fiber, hFiber⟩ :=
    (zfModel_internalFunctionFiber_existsUnique M hZF ordinal graph output).exists
  have hFiberAt (index : M.Carrier) : M.mem index fiber ↔
      M.mem index ordinal ∧ InternalFunctionValue M graph index output :=
    hFiber index
  have hxFiber : M.mem x fiber := (hFiberAt x).mpr ⟨hDomain hx, hx⟩
  obtain ⟨first, hFirst, hLeast⟩ := hZF.foundation fiber ⟨x, hxFiber⟩
  obtain ⟨hFirstOrdinal, hFirstValue⟩ := (hFiberAt first).mp hFirst
  obtain ⟨firstRange, hFirstRange, hFirstCode⟩ := hStep first output hFirstOrdinal hFirstValue
  have hOnly (index : M.Carrier) (hValue : InternalFunctionValue M graph index output) :
      index = first := by
    have hIndex := hDomain hValue
    rcases hOrdinal.2.2 index hIndex first hFirstOrdinal with hEq | hEarlier | hLater
    · exact hEq
    · exact ((hLeast index hEarlier) ((hFiberAt index).mpr ⟨hIndex, hValue⟩)).elim
    · obtain ⟨range, hRange, hRangeCode⟩ := hStep index output hIndex hValue
      have hSame : firstRange = range := hCode.2.2 firstRange range output hFirstCode hRangeCode
      have hOutRange : M.mem output range :=
        (hRange output).mpr ⟨hGraph.2 index output hValue, first, hLater, hFirstValue⟩
      have hOutFirst : M.mem output firstRange := hSame.symm ▸ hOutRange
      obtain ⟨_, earlier, hEarlier, hEarlierValue⟩ := (hFirstRange output).mp hOutFirst
      have hEarlierFiber := (hFiberAt earlier).mpr ⟨hDomain hEarlierValue, hEarlierValue⟩
      exact ((hLeast earlier hEarlier) hEarlierFiber).elim
  exact (hOnly x hx).trans (hOnly y hy).symm

/-- Specker's theorem excludes a represented prefix-range recursion on omega-one
under the countable-cover hypothesis. -/
theorem internalCountableCover_excludesPrefixRangeRecursion (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega omegaOne reals sequence family code : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hOmegaOne : IsInternalOmegaOne M omega omegaOne)
    (hReals : M.IsPowerSet omega reals) (hCover : IsInternalCountableCover M omega reals sequence)
    (hCode : IsInternalInjection M family reals code) :
    ¬ ∃ graph, IsInternalSequenceIn M omegaOne reals graph ∧
      ∀ index output, M.mem index omegaOne → InternalFunctionValue M graph index output →
        ∃ range, IsInternalPrefixRange M reals graph index range ∧
          InternalFunctionValue M code range output := by
  rintro ⟨graph, hGraph, hStep⟩
  exact (halbeisen2012_proposition_4_12_specker M hZF hOmega hOmegaOne hReals hCover)
    ⟨graph, internalPrefixRangeRecursion_injective M hZF hOmegaOne.1 hCode hGraph hStep⟩

end Papers.DixmierSpectra260926319v2.Certificate
