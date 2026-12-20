module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalTriangular
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalAddition

/-! The triangular recursion computed inside a semantic ZF model. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- The model contains the graph of the triangular recursion with the exact value relation. -/
theorem zfModel_internalNaturalTriangular_graphExists (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hZero : M.IsEmptySet zero) :
    ∃ graph : M.Carrier,
      IsInternalOmegaRecursionGraph M internalNaturalTriangularStepFormula ![omega, zero]
        omega omega zero zero graph ∧
      ∀ i result : M.Carrier, InternalFunctionValue M graph i result ↔
        IsInternalNaturalTriangular M omega zero i result := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heq : e = zero := hZF.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hZeroOmega : M.mem zero omega := heq ▸ heOmega
  have hStep (i a : M.Carrier) (hi : M.mem i omega) (ha : M.mem a omega) :
      ∃! b : M.Carrier, M.mem b omega ∧ internalNaturalTriangularStepFormula.Realize
        (Sum.elim ![omega, zero] ![i, a, b]) := by
    obtain ⟨j, hj, hjOmega⟩ := hOmega.1.2 i hi
    obtain ⟨b, hb, hUnique⟩ := zfModel_internalNaturalAddition_existsUnique M hZF hOmega hZero ha hjOmega
    refine ⟨b, ⟨hb.2.2.1,
      (internalNaturalTriangularStepFormula_realizes M omega zero i a b).mpr ⟨j, hj, hb⟩⟩, ?_⟩
    intro c hc
    obtain ⟨j', hj', hAdd⟩ :=
      (internalNaturalTriangularStepFormula_realizes M omega zero i a c).mp hc.2
    have hjEq : j' = j := hZF.extensionality j' j fun x => (hj' x).trans (hj x).symm
    subst j'
    exact hUnique c hAdd
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalOmegaRecursion_graphExists M hZF
    hOmega hZero hZeroOmega internalNaturalTriangularStepFormula ![omega, zero] hStep
  refine ⟨graph, hGraph, fun i result => ⟨?_, ?_⟩⟩
  · intro hLookup
    obtain ⟨hi, hLast⟩ := (hValue i result).mp hLookup
    exact ⟨hi, hGraph.1.2 i result hLookup, hLast⟩
  · intro hTri
    exact (hValue i result).mpr ⟨hTri.1, hTri.2.2⟩

/-- Each model natural has a unique represented triangular value. -/
theorem zfModel_internalNaturalTriangular_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero i : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hZero : M.IsEmptySet zero) (hi : M.mem i omega) :
    ∃! result, IsInternalNaturalTriangular M omega zero i result := by
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalNaturalTriangular_graphExists M hZF hOmega hZero
  obtain ⟨a, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 i hi
  have ha : InternalFunctionValue M graph i a := ⟨entry, hEntry, hPair⟩
  refine ⟨a, (hValue i a).mp ha, ?_⟩
  intro b hb
  exact graphValue_unique M hGraph.1.1 ((hValue i b).mpr hb) ha

/-- The triangular value at the represented zero is zero. -/
theorem zfModel_internalNaturalTriangular_zero_iff (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero result : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hZero : M.IsEmptySet zero) :
    IsInternalNaturalTriangular M omega zero zero result ↔ result = zero := by
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalNaturalTriangular_graphExists M hZF hOmega hZero
  constructor
  · intro hTri
    exact graphValue_unique M hGraph.1.1 ((hValue zero result).mpr hTri) hGraph.2.1
  · intro hEq
    subst result
    exact (hValue zero zero).mp hGraph.2.1

/-- At a successor index, the triangular value adds that index to the previous value. -/
theorem zfModel_internalNaturalTriangular_step (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero i j a b : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hZero : M.IsEmptySet zero) (hIndex : M.IsSuccessor i j)
    (ha : IsInternalNaturalTriangular M omega zero i a)
    (hb : IsInternalNaturalTriangular M omega zero j b) :
    IsInternalNaturalAddition M omega zero a j b := by
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalNaturalTriangular_graphExists M hZF hOmega hZero
  have hStep := hGraph.2.2 i j a b ha.1 hIndex ((hValue i a).mpr ha) ((hValue j b).mpr hb)
  obtain ⟨j', hj', hAdd⟩ :=
    (internalNaturalTriangularStepFormula_realizes M omega zero i a b).mp hStep
  have hEq : j' = j := hZF.extensionality j' j fun x => (hj' x).trans (hIndex x).symm
  exact hEq ▸ hAdd

/-- If c is the current triangular value plus its index, the next triangular
value is the successor of c. -/
theorem zfModel_internalNaturalTriangular_successor (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega zero i j a b c : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hZero : M.IsEmptySet zero) (hIndex : M.IsSuccessor i j)
    (ha : IsInternalNaturalTriangular M omega zero i a)
    (hb : IsInternalNaturalTriangular M omega zero j b)
    (hc : IsInternalNaturalAddition M omega zero a i c) : M.IsSuccessor c b :=
  (zfModel_internalNaturalAddition_successor_iff M hZF hOmega hZero hc hIndex).mp
    (zfModel_internalNaturalTriangular_step M hZF hOmega hZero hIndex ha hb)

end Papers.DixmierSpectra260926319v2.Certificate
