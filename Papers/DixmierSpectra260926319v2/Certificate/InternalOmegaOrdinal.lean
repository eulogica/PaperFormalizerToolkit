module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaInduction
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceSuccessor
import Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameCarrier
import Mathlib.Tactic.FinCases

/-!
# Ordinal facts for a model's internal natural numbers

Definable induction shows that every member of the least inductive set is
an ordinal included in that set. Foundation and Separation yield comparison
of represented ordinals and hence the ordinal property of the least
inductive set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics

/-- Every member of internal omega is an ordinal included in internal omega. -/
theorem zfcModel_internalOmega_member_ordinal_subset (Z : ZFCModel)
    {omega n : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega) (hn : Z.1.mem n omega) :
    IsMembershipOrdinal Z.1 n ∧ InternalSubset Z.1 n omega := by
  let formula : MembershipLanguage.Formula (Fin 2) :=
    (NameRankFormula.membershipOrdinal.relabel ![1]) ⊓ internalSubsetFormula 1 0
  let params : Fin 1 → Z.1.Carrier := ![omega]
  have hAt (k : Z.1.Carrier) :
      formula.Realize (Fin.snoc params k) ↔ IsMembershipOrdinal Z.1 k ∧
        InternalSubset Z.1 k omega := by
    have hOrdinal :
        (NameRankFormula.membershipOrdinal.relabel ![(1 : Fin 2)]).Realize
          (Fin.snoc params k) ↔ IsMembershipOrdinal Z.1 k := by
      rw [Formula.realize_relabel]
      have hAssignment : Fin.snoc params k ∘ ![(1 : Fin 2)] = ![k] := by
        funext i
        fin_cases i <;> rfl
      rw [hAssignment]
      exact NameRankFormula.membershipOrdinal_realizes Z.1 k
    unfold formula
    rw [Formula.realize_inf]
    exact and_congr hOrdinal (internalSubsetFormula_realizes Z.1 (Fin.snoc params k) 1 0)
  have hBase (e : Z.1.Carrier) (hEmpty : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact (hEmpty x hx).elim
    · intro x hx
      exact (hEmpty x hx).elim
    · intro x hx
      exact (hEmpty x hx).elim
    · intro x hx
      exact (hEmpty x hx).elim
  have hStep (k s : Z.1.Carrier) (hk : Z.1.mem k omega) (hs : Z.1.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    obtain ⟨hOrd, hSubset⟩ := (hAt k).mp hPrev
    apply (hAt s).mpr
    refine ⟨Helpers.ConventionalBooleanNameCarrier.membershipOrdinal_successor Z k s hOrd hs, ?_⟩
    intro x hx
    rcases (hs x).mp hx with hxK | hEq
    · exact hSubset x hxK
    · exact hEq.symm ▸ hk
  exact (hAt n).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep n hn)

/-- Membership in the model's omega is downward closed. -/
theorem zfcModel_internalOmega_mem_downward (Z : ZFCModel)
    {omega n j : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hn : Z.1.mem n omega) (hj : Z.1.mem j n) : Z.1.mem j omega :=
  (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).2 j hj

private theorem transitive_subset_ordinal_eq_or_mem (Z : ZFCModel) {a b : Z.1.Carrier}
    (ha : IsTransitiveMembershipSet Z.1 a) (hb : IsMembershipOrdinal Z.1 b)
    (hSubset : InternalSubset Z.1 a b) : a = b ∨ Z.1.mem a b := by
  classical
  by_cases hEq : a = b
  · exact Or.inl hEq
  · let formula : MembershipLanguage.Formula (Fin 2) := (memAt 1 0).not
    obtain ⟨difference, hDifference⟩ := zfcModel_separateMembershipFormula Z formula ![a] b
    have hDiff (x : Z.1.Carrier) : Z.1.mem x difference ↔ Z.1.mem x b ∧ ¬ Z.1.mem x a := by
      refine (hDifference x).trans (and_congr Iff.rfl ?_)
      have hLast : (1 : Fin 2) = Fin.last 1 := rfl
      simpa only [formula, Formula.realize_not, hLast, Fin.snoc_last,
        Fin.snoc_apply_zero, Matrix.cons_val_zero] using
        (not_congr (realize_memAt Z.1 (Fin.snoc ![a] x) 1 0))
    have hNonempty : ∃ x, Z.1.mem x difference := by
      by_contra hEmpty
      apply hEq
      apply Z.2.extensionality
      intro x
      refine ⟨hSubset x, ?_⟩
      intro hx
      by_contra hxA
      exact hEmpty ⟨x, (hDiff x).mpr ⟨hx, hxA⟩⟩
    obtain ⟨m, hm, hMin⟩ := Z.2.foundation difference hNonempty
    obtain ⟨hmB, hmNotA⟩ := (hDiff m).mp hm
    have hAM : a = m := by
      apply Z.2.extensionality
      intro x
      constructor
      · intro hx
        rcases hb.2.2 x (hSubset x hx) m hmB with hXM | hxM | hmX
        · exact (hmNotA (hXM ▸ hx)).elim
        · exact hxM
        · exact (hmNotA (ha x hx m hmX)).elim
      · intro hx
        by_contra hxA
        exact hMin x hx ((hDiff x).mpr ⟨hb.1 m hmB x hx, hxA⟩)
    exact Or.inr (hAM.symm ▸ hmB)

/-- Two represented ordinals are equal or comparable by internal membership. -/
theorem zfcModel_membershipOrdinal_compare (Z : ZFCModel) {a b : Z.1.Carrier}
    (ha : IsMembershipOrdinal Z.1 a) (hb : IsMembershipOrdinal Z.1 b) :
    a = b ∨ Z.1.mem a b ∨ Z.1.mem b a := by
  obtain ⟨common, hIntersection⟩ :=
    zfcModel_separateMembershipFormula Z (memAt 1 0) ![b] a
  have hCommon (x : Z.1.Carrier) : Z.1.mem x common ↔ Z.1.mem x a ∧ Z.1.mem x b :=
    (hIntersection x).trans (and_congr Iff.rfl (realize_memAt Z.1 (Fin.snoc ![b] x) 1 0))
  have hTrans : IsTransitiveMembershipSet Z.1 common := by
    intro x hx y hy
    obtain ⟨hxA, hxB⟩ := (hCommon x).mp hx
    exact (hCommon y).mpr ⟨ha.1 x hxA y hy, hb.1 x hxB y hy⟩
  have hA := transitive_subset_ordinal_eq_or_mem Z hTrans ha (fun x hx => ((hCommon x).mp hx).1)
  have hB := transitive_subset_ordinal_eq_or_mem Z hTrans hb (fun x hx => ((hCommon x).mp hx).2)
  rcases hA with hEqA | hMemA
  · rcases hB with hEqB | hMemB
    · exact Or.inl (hEqA.symm.trans hEqB)
    · exact Or.inr (Or.inl (hEqA ▸ hMemB))
  · rcases hB with hEqB | hMemB
    · exact Or.inr (Or.inr (hEqB ▸ hMemA))
    · exact (zfcModel_internalMem_irrefl Z common
        ((hCommon common).mpr ⟨hMemA, hMemB⟩)).elim

/-- The least inductive set is a represented von Neumann ordinal. -/
theorem zfcModel_internalOmega_isMembershipOrdinal (Z : ZFCModel)
    {omega : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega) :
    IsMembershipOrdinal Z.1 omega := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn j hj
    exact zfcModel_internalOmega_mem_downward Z hOmega hn hj
  · intro n hn
    exact (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).1.1
  · intro n hn k hk
    exact zfcModel_membershipOrdinal_compare Z
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hn).1
      (zfcModel_internalOmega_member_ordinal_subset Z hOmega hk).1

end Papers.DixmierSpectra260926319v2.Certificate
