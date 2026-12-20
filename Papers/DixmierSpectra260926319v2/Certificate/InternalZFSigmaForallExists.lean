module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSigmaIntersections

/-!
# Represented intersections of represented unions over ZF

The uniform formulas describe sets by their members. Extensionality makes
these sets unique, so Replacement collects their graphs without choosing
among alternative witnesses. Apply union closure to each row and
intersection closure to the graph of row unions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

private theorem zfSigmaFamily_sequenceOfRealizedSets {n : ℕ} (M : MembershipModel)
    (hZF : SatisfiesZF M) {omega base family : M.Carrier}
    (P : M.Carrier → M.Carrier → Prop) (formula : MembershipLanguage.Formula (Fin (n + 2)))
    (params : Fin n → M.Carrier)
    (hFormula : ∀ i u, formula.Realize (Fin.snoc (Fin.snoc params i) u) ↔
      ∀ x, M.mem x u ↔ M.mem x base ∧ P i x)
    (hExists : ∀ i, M.mem i omega → ∃ u, M.mem u family ∧
      ∀ x, M.mem x u ↔ M.mem x base ∧ P i x) :
    ∃ graph, IsInternalSequenceIn M omega family graph ∧
      ∀ i u, InternalFunctionValue M graph i u ↔
        M.mem i omega ∧ (∀ x, M.mem x u ↔ M.mem x base ∧ P i x) := by
  let R (i u : M.Carrier) : Prop := ∀ x, M.mem x u ↔ M.mem x base ∧ P i x
  have hFunction (i : M.Carrier) (hi : M.mem i omega) : ∃! u, R i u := by
    obtain ⟨u, _, hu⟩ := hExists i hi
    exact ⟨u, hu, fun v hv ↦ hZF.extensionality v u fun x ↦ (hv x).trans (hu x).symm⟩
  obtain ⟨graph, hGraph, hLookup⟩ :=
    zfModel_graphOfRealizedFunction M hZF omega formula params R hFormula hFunction
  refine ⟨graph, ⟨hGraph, ?_⟩, hLookup⟩
  intro i u hValue
  obtain ⟨hi, hu⟩ := (hLookup i u).mp hValue
  obtain ⟨v, hvFamily, hv⟩ := hExists i hi
  have hvEq : v = u := hZF.extensionality v u fun x ↦ (hv x).trans (hu x).symm
  exact hvEq ▸ hvFamily

/-- The represented sigma family contains the intersection of the represented row unions. -/
theorem zfModel_internalSigmaFamily_forallExists {n : ℕ} (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega base family : M.Carrier} (hSigma : IsInternalSigmaFamily M omega base family)
    (Q : M.Carrier → M.Carrier → M.Carrier → Prop) (params : Fin n → M.Carrier)
    (atomicFormula : MembershipLanguage.Formula (Fin (n + 3)))
    (rowFormula : MembershipLanguage.Formula (Fin (n + 2)))
    (hAtomicFormula : ∀ i j u,
      atomicFormula.Realize (Fin.snoc (Fin.snoc (Fin.snoc params i) j) u) ↔
        ∀ x, M.mem x u ↔ M.mem x base ∧ Q i j x)
    (hRowFormula : ∀ i u, rowFormula.Realize (Fin.snoc (Fin.snoc params i) u) ↔
      ∀ x, M.mem x u ↔ M.mem x base ∧ ∃ j, M.mem j omega ∧ Q i j x)
    (hAtomicExists : ∀ i, M.mem i omega → ∀ j, M.mem j omega →
      ∃ u, M.mem u family ∧ ∀ x, M.mem x u ↔ M.mem x base ∧ Q i j x) :
    ∃ result, M.mem result family ∧ ∀ x, M.mem x result ↔
      M.mem x base ∧ ∀ i, M.mem i omega → ∃ j, M.mem j omega ∧ Q i j x := by
  have hRowExists (i : M.Carrier) (hi : M.mem i omega) :
      ∃ row, M.mem row family ∧
        ∀ x, M.mem x row ↔ M.mem x base ∧ ∃ j, M.mem j omega ∧ Q i j x := by
    obtain ⟨entries, hEntries, hLookup⟩ :=
      zfSigmaFamily_sequenceOfRealizedSets (n := n + 1) M hZF
        (omega := omega) (base := base) (family := family) (Q i) atomicFormula (Fin.snoc params i)
        (hAtomicFormula i) (hAtomicExists i hi)
    obtain ⟨row, hRowFamily, hUnion⟩ := hSigma.2.2.2 entries hEntries
    refine ⟨row, hRowFamily, fun x ↦ (hUnion x).trans ?_⟩
    constructor
    · rintro ⟨hxBase, j, u, hj, hValue, hxu⟩
      have hExact := ((hLookup j u).mp hValue).2
      exact ⟨hxBase, j, hj, ((hExact x).mp hxu).2⟩
    · rintro ⟨hxBase, j, hj, hxQ⟩
      obtain ⟨u, hValue⟩ : ∃ u, InternalFunctionValue M entries j u := hEntries.1.2.1 j hj
      have hExact := ((hLookup j u).mp hValue).2
      exact ⟨hxBase, j, u, hj, hValue, (hExact x).mpr ⟨hxBase, hxQ⟩⟩
  obtain ⟨rows, hRows, hLookup⟩ :=
    zfSigmaFamily_sequenceOfRealizedSets (n := n) M hZF
      (omega := omega) (base := base) (family := family) (fun i x ↦ ∃ j, M.mem j omega ∧ Q i j x)
      rowFormula params hRowFormula hRowExists
  obtain ⟨result, hResultFamily, hResult⟩ :=
    zfModel_internalSigmaFamily_sequenceIntersection M hZF hSigma hRows
  refine ⟨result, hResultFamily, fun x ↦ (hResult x).trans ?_⟩
  constructor
  · rintro ⟨hxBase, hAll⟩
    refine ⟨hxBase, fun i hi ↦ ?_⟩
    obtain ⟨u, hValue⟩ : ∃ u, InternalFunctionValue M rows i u := hRows.1.2.1 i hi
    have hExact := ((hLookup i u).mp hValue).2
    exact ((hExact x).mp (hAll i u hi hValue)).2
  · rintro ⟨hxBase, hAll⟩
    refine ⟨hxBase, ?_⟩
    intro i u hi hValue
    have hExact := ((hLookup i u).mp hValue).2
    exact (hExact x).mpr ⟨hxBase, hAll i hi⟩

end Papers.DixmierSpectra260926319v2.Certificate
