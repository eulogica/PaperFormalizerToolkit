module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteCylinderBasis

/-!
# Enumerating represented finite-cylinder intersections

An internal enumeration of all valid finite cylinder sequence graphs
induces an internal enumeration of their intersections. Separation
constructs the latter graph inside a Kuratowski square. The input
enumeration has represented omega as domain.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

/-- The range is exactly the function graphs of internal finite cylinder sequences. -/
def IsInternalFiniteCylinderSequenceEnumeration (M : MembershipModel)
    (omega cylinders enumeration : M.Carrier) : Prop :=
  IsFunctionGraphOn M omega enumeration ∧ ∀ graph : M.Carrier,
    (∃ n : M.Carrier, M.mem n omega ∧ IsInternalSequenceIn M n cylinders graph) ↔
      ∃ i : M.Carrier, M.mem i omega ∧ InternalFunctionValue M enumeration i graph

/-- Intersect the sequence graph coded by the specified enumeration value. -/
def IsInternalEnumeratedCylinderIntersection (M : MembershipModel)
    (omega x enumeration i b : M.Carrier) : Prop :=
  ∃ graph : M.Carrier, InternalFunctionValue M enumeration i graph ∧
    ∃ n : M.Carrier, M.mem n omega ∧ IsFunctionGraphOn M n graph ∧
      IsInternalSequenceIntersection M n x graph b

@[no_expose] noncomputable def internalEnumeratedCylinderIntersectionFormula {α : Type*}
    (omega x enumeration i b : α) : MembershipLanguage.Formula α :=
  exOne fun j graph => valueAt (j enumeration) (j i) graph ⊓
    exOne fun k n => memAt n (k (j omega)) ⊓
      (functionAt n (k graph) ⊓ internalSequenceIntersectionFormula n (k (j x)) (k graph) (k (j b)))

theorem internalEnumeratedCylinderIntersectionFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega x enumeration i b : α) :
    (internalEnumeratedCylinderIntersectionFormula omega x enumeration i b).Realize v ↔
      IsInternalEnumeratedCylinderIntersection M (v omega) (v x) (v enumeration) (v i) (v b) := by
  simp only [internalEnumeratedCylinderIntersectionFormula, realize_exOne M, Formula.realize_inf,
    realize_valueAt M, realize_memAt M, realize_functionAt M,
    internalSequenceIntersectionFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalEnumeratedCylinderIntersection]

private noncomputable def cylinderBasisEnumerationEntryFormula {α : Type*}
    (omega x enumeration entry : α) : MembershipLanguage.Formula α :=
  exOne fun j i => exOne fun k b => memAt (k i) (k (j omega)) ⊓
    (internalEnumeratedCylinderIntersectionFormula (k (j omega)) (k (j x)) (k (j enumeration))
      (k i) b ⊓ pairAt (k i) b (k (j entry)))

private theorem cylinderBasisEnumerationEntryFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega x enumeration entry : α) :
    (cylinderBasisEnumerationEntryFormula omega x enumeration entry).Realize v ↔
      ∃ i b : M.Carrier, M.mem i (v omega) ∧
        IsInternalEnumeratedCylinderIntersection M (v omega) (v x) (v enumeration) i b ∧
          M.IsKuratowskiPair i b (v entry) := by
  simp only [cylinderBasisEnumerationEntryFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, internalEnumeratedCylinderIntersectionFormula_realizes M, realize_pairAt M,
    Sum.elim_inl, Sum.elim_inr]

private theorem functionGraphDomain_iff (Z : ZFCModel) {n graph : Z.1.Carrier}
    (hGraph : IsFunctionGraphOn Z.1 n graph) (i : Z.1.Carrier) :
    Z.1.mem i n ↔ ∃ a : Z.1.Carrier, InternalFunctionValue Z.1 graph i a := by
  constructor
  · exact hGraph.2.1 i
  · rintro ⟨a, entry, he, hp⟩
    obtain ⟨j, b, hj, hp'⟩ := hGraph.1 entry he
    have hIndex :=
      (ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_injective Z hp hp').1
    exact hIndex.symm ▸ hj

/-- A functional enumeration selects a unique intersection at each index. -/
theorem internalEnumeratedCylinderIntersection_unique (Z : ZFCModel)
    {omega x enumeration i b c : Z.1.Carrier}
    (hEnumeration : IsFunctionGraphOn Z.1 omega enumeration)
    (hb : IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b)
    (hc : IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i c) : b = c := by
  obtain ⟨graph, ⟨entry, he, hp⟩, n, _, hnGraph, hbInt⟩ := hb
  obtain ⟨graph', ⟨entry', he', hp'⟩, n', _, hnGraph', hcInt⟩ := hc
  have hGraphEq := hEnumeration.2.2 i graph graph' entry entry' he he' hp hp'
  subst graph'
  have hDomainEq : n = n' := Z.2.extensionality n n' fun j =>
    (functionGraphDomain_iff Z hnGraph j).trans (functionGraphDomain_iff Z hnGraph' j).symm
  subst n'
  exact Z.2.extensionality b c fun y => (hbInt y).trans (hcInt y).symm

/-- Mapping each enumerated graph to its intersection gives an internal basis enumeration. -/
theorem zfcModel_internalCylinderBasisEnumeration (Z : ZFCModel)
    (omega x cylinders enumeration basis : Z.1.Carrier)
    (hEnumeration : IsInternalFiniteCylinderSequenceEnumeration Z.1 omega cylinders enumeration)
    (hBasis : IsInternalFiniteCylinderBasis Z.1 omega x cylinders basis) :
    ∃ graph, IsInternalBasisEnumeration Z.1 omega basis graph ∧
      ∀ i b : Z.1.Carrier, InternalFunctionValue Z.1 graph i b ↔
        Z.1.mem i omega ∧ IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b := by
  have hInBasis (i b : Z.1.Carrier) (hi : Z.1.mem i omega)
      (hb : IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b) :
      Z.1.mem b basis := by
    obtain ⟨g, hg, n, hn, hFunction, hIntersection⟩ := hb
    obtain ⟨_, _, hSequence⟩ := (hEnumeration.2 g).mpr ⟨i, hi, hg⟩
    exact (hBasis b).mpr ⟨n, hn, g, ⟨hFunction, hSequence.2⟩, hIntersection⟩
  obtain ⟨pair, hPair⟩ := Z.2.pairing omega basis
  obtain ⟨domain, hDomain⟩ := Z.2.union pair
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z domain
  let formula : MembershipLanguage.Formula (Fin 4) := cylinderBasisEnumerationEntryFormula 0 1 2 3
  obtain ⟨graph, hGraph⟩ :=
    zfcModel_separateMembershipFormula Z formula ![omega, x, enumeration] square
  have hEntry (entry : Z.1.Carrier) : Z.1.mem entry graph ↔
      ∃ i b : Z.1.Carrier, Z.1.mem i omega ∧
        IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b ∧
          Z.1.IsKuratowskiPair i b entry := by
    have hTruth : formula.Realize (Fin.snoc ![omega, x, enumeration] entry) ↔
        ∃ i b : Z.1.Carrier, Z.1.mem i omega ∧
          IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b ∧
            Z.1.IsKuratowskiPair i b entry :=
      cylinderBasisEnumerationEntryFormula_realizes Z.1
        (Fin.snoc ![omega, x, enumeration] entry) 0 1 2 3
    constructor
    · intro he
      exact hTruth.mp ((hGraph entry).mp he).2
    · rintro ⟨i, b, hi, hb, hp⟩
      have hiDomain := (hDomain i).mpr ⟨omega, (hPair omega).mpr (Or.inl rfl), hi⟩
      have hbDomain := (hDomain b).mpr ⟨basis, (hPair basis).mpr (Or.inr rfl), hInBasis i b hi hb⟩
      exact (hGraph entry).mpr ⟨(hSquare entry).mpr ⟨i, b, hiDomain, hbDomain, hp⟩,
        hTruth.mpr ⟨i, b, hi, hb, hp⟩⟩
  have hValue (i b : Z.1.Carrier) : InternalFunctionValue Z.1 graph i b ↔
      Z.1.mem i omega ∧ IsInternalEnumeratedCylinderIntersection Z.1 omega x enumeration i b := by
    constructor
    · rintro ⟨entry, he, hp⟩
      obtain ⟨j, c, hj, hc, hp'⟩ := (hEntry entry).mp he
      obtain ⟨rfl, rfl⟩ :=
        ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_injective Z hp hp'
      exact ⟨hj, hc⟩
    · rintro ⟨hi, hb⟩
      obtain ⟨entry, hp⟩ := ForcingSemantics.NameRankFormula.zfcModel_kuratowskiPair_exists Z i b
      exact ⟨entry, (hEntry entry).mpr ⟨i, b, hi, hb, hp⟩, hp⟩
  refine ⟨graph, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hValue⟩
  · intro entry he
    obtain ⟨i, b, hi, _, hp⟩ := (hEntry entry).mp he
    exact ⟨i, b, hi, hp⟩
  · intro i hi
    obtain ⟨g, hg⟩ : ∃ g : Z.1.Carrier, InternalFunctionValue Z.1 enumeration i g :=
      hEnumeration.1.2.1 i hi
    obtain ⟨n, hn, hSequence⟩ := (hEnumeration.2 g).mpr ⟨i, hi, hg⟩
    obtain ⟨b, hIntersection⟩ := zfcModel_internalSequenceIntersection Z n x g
    exact ⟨b, (hValue i b).mpr ⟨hi, g, hg, n, hn, hSequence.1, hIntersection⟩⟩
  · intro i b c entry entry' he he' hp hp'
    exact internalEnumeratedCylinderIntersection_unique Z hEnumeration.1
      ((hValue i b).mp ⟨entry, he, hp⟩).2 ((hValue i c).mp ⟨entry', he', hp'⟩).2
  · intro b
    constructor
    · intro hb
      obtain ⟨n, hn, g, hSequence, hIntersection⟩ := (hBasis b).mp hb
      obtain ⟨i, hi, hg⟩ := (hEnumeration.2 g).mp ⟨n, hn, hSequence⟩
      exact ⟨i, hi, (hValue i b).mpr ⟨hi, g, hg, n, hn, hSequence.1, hIntersection⟩⟩
    · rintro ⟨i, hi, hb⟩
      exact hInBasis i b hi ((hValue i b).mp hb).2

/-- A finite-sequence enumeration supplies the basis enumeration for Borel generation. -/
theorem zfcModel_internalCylinderBasisBorelFamily (Z : ZFCModel)
    (omega x cylinders enumeration : Z.1.Carrier)
    (hEnumeration : IsInternalFiniteCylinderSequenceEnumeration Z.1 omega cylinders enumeration) :
    ∃ basis opens basisEnumeration family,
      IsInternalFiniteCylinderBasis Z.1 omega x cylinders basis ∧
      IsInternalOpensFromBasis Z.1 x basis opens ∧
      IsInternalBasisEnumeration Z.1 omega basis basisEnumeration ∧
      IsInternalGeneratedSigmaFamily Z.1 omega x basis family ∧
      IsInternalGeneratedSigmaFamily Z.1 omega x opens family := by
  obtain ⟨basis, opens, hBasis, hOpens, hCover⟩ :=
    zfcModel_internalFiniteCylinderBasisCover Z omega x cylinders
  obtain ⟨basisEnumeration, hBasisEnum, _⟩ :=
    zfcModel_internalCylinderBasisEnumeration Z omega x cylinders enumeration basis
      hEnumeration hBasis
  obtain ⟨family, hByBasis, hByOpens⟩ :=
    zfcModel_internalCommonBasisBorelFamily Z omega x opens basis basisEnumeration hCover hBasisEnum
  exact ⟨basis, opens, basisEnumeration, family, hBasis, hOpens, hBasisEnum, hByBasis, hByOpens⟩

end Papers.DixmierSpectra260926319v2.Certificate
