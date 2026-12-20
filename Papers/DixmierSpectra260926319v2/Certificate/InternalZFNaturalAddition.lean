module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAddition
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaRecursionGraph

/-!
# Addition on internal omega in semantic ZF

The canonical addition relation is realized by the represented recursion
whose initial value is the left summand and whose step takes a successor.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private theorem zfModel_internalNaturalAddition_graphExists
    (M : MembershipModel) (hZF : SatisfiesZF M) {omega zero left : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hLeft : M.mem left omega) :
    ∃ graph : M.Carrier,
      IsInternalOmegaRecursionGraph M internalNaturalAdditionStepFormula Fin.elim0
        omega omega zero left graph ∧
      ∀ right result : M.Carrier, InternalFunctionValue M graph right result ↔
        IsInternalNaturalAddition M omega zero left right result := by
  have hStep (index current : M.Carrier) (_hi : M.mem index omega)
      (hCurrent : M.mem current omega) :
      ∃! next : M.Carrier, M.mem next omega ∧ internalNaturalAdditionStepFormula.Realize
        (Sum.elim Fin.elim0 ![index, current, next]) := by
    obtain ⟨next, hSuccessor, hNext⟩ := hOmega.1.2 current hCurrent
    refine ⟨next, ⟨hNext,
      (internalNaturalAdditionStepFormula_realizes M index current next).mpr hSuccessor⟩, ?_⟩
    intro other hOther
    have hOtherSuccessor :=
      (internalNaturalAdditionStepFormula_realizes M index current other).mp hOther.2
    exact hZF.extensionality other next fun x => (hOtherSuccessor x).trans (hSuccessor x).symm
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalOmegaRecursion_graphExists M hZF
    hOmega hZero hLeft internalNaturalAdditionStepFormula Fin.elim0 hStep
  refine ⟨graph, hGraph, fun right result => ⟨?_, ?_⟩⟩
  · intro hLookup
    obtain ⟨hRight, hLast⟩ := (hValue right result).mp hLookup
    exact ⟨hLeft, hRight, hGraph.1.2 right result hLookup, hLast⟩
  · intro hAdd
    exact (hValue right result).mpr ⟨hAdd.2.1, hAdd.2.2.2⟩

/-- The canonical addition relation is total and single-valued on internal omega. -/
theorem zfModel_internalNaturalAddition_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left right : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hLeft : M.mem left omega) (hRight : M.mem right omega) :
    ∃! result, IsInternalNaturalAddition M omega zero left right result := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfModel_internalNaturalAddition_graphExists M hZF hOmega hZero hLeft
  obtain ⟨result, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 right hRight
  have hResult : InternalFunctionValue M graph right result := ⟨entry, hEntry, hPair⟩
  refine ⟨result, (hValue right result).mp hResult, ?_⟩
  intro other hOther
  exact graphValue_unique M hGraph.1.1 ((hValue right other).mpr hOther) hResult

/-- Adding zero on the right returns the left summand in a semantic ZF model. -/
theorem zfModel_internalNaturalAddition_zero_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left result : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hLeft : M.mem left omega) :
    IsInternalNaturalAddition M omega zero left zero result ↔ result = left := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfModel_internalNaturalAddition_graphExists M hZF hOmega hZero hLeft
  constructor
  · intro hAdd
    exact graphValue_unique M hGraph.1.1 ((hValue zero result).mpr hAdd) hGraph.2.1
  · intro hEq
    rw [hEq]
    exact (hValue zero left).mp hGraph.2.1

/-- Advancing the right summand advances the sum by one in a semantic ZF model. -/
theorem zfModel_internalNaturalAddition_successor_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero left right rightSucc result next : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition M omega zero left right result)
    (hRightSucc : M.IsSuccessor right rightSucc) :
    IsInternalNaturalAddition M omega zero left rightSucc next ↔ M.IsSuccessor result next := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfModel_internalNaturalAddition_graphExists M hZF hOmega hZero hAdd.1
  have hResult := (hValue right result).mpr hAdd
  have hNextSuccessor (candidate : M.Carrier)
      (hCandidate : InternalFunctionValue M graph rightSucc candidate) :
      M.IsSuccessor result candidate :=
    (internalNaturalAdditionStepFormula_realizes M right result candidate).mp
      (hGraph.2.2 right rightSucc result candidate hAdd.2.1 hRightSucc hResult hCandidate)
  constructor
  · intro hNext
    exact hNextSuccessor next ((hValue rightSucc next).mpr hNext)
  · intro hNext
    obtain ⟨s, hs, hsOmega⟩ := hOmega.1.2 right hAdd.2.1
    have hsEq : s = rightSucc := hZF.extensionality s rightSucc fun x =>
      (hs x).trans (hRightSucc x).symm
    have hRightSuccMem : M.mem rightSucc omega := hsEq ▸ hsOmega
    obtain ⟨candidate, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 rightSucc hRightSuccMem
    have hCandidate : InternalFunctionValue M graph rightSucc candidate := ⟨entry, hEntry, hPair⟩
    have hSuccessor := hNextSuccessor candidate hCandidate
    have hEq : candidate = next := hZF.extensionality candidate next fun x =>
      (hSuccessor x).trans (hNext x).symm
    exact hEq ▸ ((hValue rightSucc candidate).mp hCandidate)

end Papers.DixmierSpectra260926319v2.Certificate
