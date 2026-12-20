module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.ModelZFCollection

/-!
# Generated represented sigma families in semantic ZF

Inside the power set of the base, Separation retains the sets that belong
to every represented sigma family containing the generators. Union and
complement witnesses agree across such families by extensionality.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)

private noncomputable def zfGeneratedSigmaUnionMemberFormula {α : Type*}
    (omega graph y : α) : MembershipLanguage.Formula α :=
  exOne fun i n => exOne fun j a =>
    memAt (j n) (j (i omega)) ⊓ (valueAt (j (i graph)) (j n) a ⊓ memAt (j (i y)) a)

private theorem zfGeneratedSigmaUnionMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega graph y : α) :
    (zfGeneratedSigmaUnionMemberFormula omega graph y).Realize v ↔
      ∃ i a : M.Carrier, M.mem i (v omega) ∧
        InternalFunctionValue M (v graph) i a ∧ M.mem (v y) a := by
  simp only [zfGeneratedSigmaUnionMemberFormula, realize_exOne M, Formula.realize_inf,
    realize_memAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- Power Set and Separation construct the generated represented sigma family in semantic ZF. -/
theorem zfModel_internalGeneratedSigmaFamily (M : MembershipModel) (hZF : SatisfiesZF M)
    (omega x generators : M.Carrier)
    (hGenerators : ∀ a : M.Carrier, M.mem a generators → InternalSubset M a x) :
    ∃ family, IsInternalGeneratedSigmaFamily M omega x generators family := by
  let contains : MembershipLanguage.Formula (Fin 4) :=
    internalGeneratedFamilyMemberFormula 0 1 2 3
  obtain ⟨p, hp⟩ := hZF.power_set x
  obtain ⟨family, hFamily⟩ :=
    separateMembershipFormula M hZF contains ![omega, x, generators] p
  have hMem (a : M.Carrier) : M.mem a family ↔ InternalSubset M a x ∧
      (∀ candidate : M.Carrier, IsInternalSigmaFamily M omega x candidate ∧
        InternalSubset M generators candidate → M.mem a candidate) :=
    (hFamily a).trans (and_congr (hp a)
      (internalGeneratedFamilyMemberFormula_realizes M (Fin.snoc ![omega, x, generators] a) 0 1 2 3))
  refine ⟨family, ?_, ?_, ?_⟩
  · refine ⟨fun a ha ↦ ((hMem a).mp ha).1, ?_, ?_, ?_⟩
    · exact (hMem x).mpr ⟨fun _ hx ↦ hx, fun _ h ↦ h.1.2.1⟩
    · intro a ha
      obtain ⟨b, hB⟩ := separateMembershipFormula M hZF
        ((memAt (2 : Fin 3) 1).not) ![x, a] x
      have hCompl : IsInternalComplement M x a b := fun y ↦
        (hB y).trans (and_congr Iff.rfl
          (by
            have hLast : (2 : Fin 3) = Fin.last 2 := rfl
            have hPrevious : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
            simp only [Formula.realize_not, realize_memAt M, hLast, hPrevious, Fin.snoc_last,
              Fin.snoc_castSucc, Matrix.cons_val_one, Matrix.cons_val_zero]))
      refine ⟨b, (hMem b).mpr ⟨fun y hy ↦ ((hCompl y).mp hy).1, ?_⟩, hCompl⟩
      intro candidate hCandidate
      have haCandidate := ((hMem a).mp ha).2 candidate hCandidate
      obtain ⟨b', hB', hCompl'⟩ := hCandidate.1.2.2.1 a haCandidate
      have hEq := hZF.extensionality b b' fun y ↦ (hCompl y).trans (hCompl' y).symm
      exact hEq.symm ▸ hB'
    · intro graph hGraph
      obtain ⟨u, hU⟩ := separateMembershipFormula M hZF
        (zfGeneratedSigmaUnionMemberFormula (0 : Fin 3) 1 2) ![omega, graph] x
      have hUnion : IsInternalSequenceUnion M omega x graph u := fun y ↦
        (hU y).trans (and_congr Iff.rfl
          (zfGeneratedSigmaUnionMemberFormula_realizes M (Fin.snoc ![omega, graph] y) 0 1 2))
      refine ⟨u, (hMem u).mpr ⟨fun y hy ↦ ((hUnion y).mp hy).1, ?_⟩, hUnion⟩
      intro candidate hCandidate
      have hGraphCandidate : IsInternalSequenceIn M omega candidate graph :=
        ⟨hGraph.1, fun i a hValue ↦ ((hMem a).mp (hGraph.2 i a hValue)).2 candidate hCandidate⟩
      obtain ⟨u', hU', hUnion'⟩ := hCandidate.1.2.2.2 graph hGraphCandidate
      have hEq := hZF.extensionality u u' fun y ↦ (hUnion y).trans (hUnion' y).symm
      exact hEq.symm ▸ hU'
  · intro a ha
    exact (hMem a).mpr ⟨hGenerators a ha, fun _ h ↦ h.2 a ha⟩
  · intro candidate hSigma hSup a ha
    exact ((hMem a).mp ha).2 candidate ⟨hSigma, hSup⟩

end Papers.DixmierSpectra260926319v2.Certificate
