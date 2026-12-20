module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax
public import Toolkit.Foundations.SetTheory.InternalOmega
public import Toolkit.Foundations.SetTheory.ModelZFCollection
import Mathlib.Tactic.FinCases

/-!
# The internal omega is an ordinal in ZF

Definable induction shows that the members of the least inductive set are
ordinals included in that set. Separation and Foundation give comparison
of represented ordinals and hence the ordinal property of internal omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula)

/-- Formula induction on the least inductive set uses Separation in semantic ZF. -/
theorem zfModel_internalOmega_induction {n : ℕ} (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega : M.Carrier} (hOmega : IsInternalOmega M omega)
    (formula : MembershipLanguage.Formula (Fin (n + 1))) (params : Fin n → M.Carrier)
    (hBase : ∀ e : M.Carrier, M.IsEmptySet e → formula.Realize (Fin.snoc params e))
    (hStep : ∀ x s : M.Carrier, M.mem x omega → M.IsSuccessor x s →
      formula.Realize (Fin.snoc params x) → formula.Realize (Fin.snoc params s)) :
    ∀ x : M.Carrier, M.mem x omega → formula.Realize (Fin.snoc params x) :=
  Toolkit.Foundations.SetTheory.InternalOmega.induction_of_leastInductive
    M.mem M.IsEmptySet M.IsSuccessor omega
    (P := fun x => formula.Realize (Fin.snoc params x)) hOmega.1 hOmega.2
    (separateMembershipFormula M hZF formula params omega) hBase hStep

/-- A represented successor of a represented ordinal is an ordinal. -/
theorem internalMembershipOrdinal_successor (M : MembershipModel)
    {index successor : M.Carrier} (hOrdinal : IsMembershipOrdinal M index)
    (hSuccessor : M.IsSuccessor index successor) : IsMembershipOrdinal M successor := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    rcases (hSuccessor x).mp hx with hx | rfl
    · exact (hSuccessor y).mpr (Or.inl (hOrdinal.1 x hx y hy))
    · exact (hSuccessor y).mpr (Or.inl hy)
  · intro x hx
    rcases (hSuccessor x).mp hx with hx | rfl
    · exact hOrdinal.2.1 x hx
    · exact hOrdinal.1
  · intro x hx y hy
    rcases (hSuccessor x).mp hx with hx | rfl
    · rcases (hSuccessor y).mp hy with hy | rfl
      · exact hOrdinal.2.2 x hx y hy
      · exact Or.inr (Or.inl hx)
    · rcases (hSuccessor y).mp hy with hy | rfl
      · exact Or.inr (Or.inr hy)
      · exact Or.inl rfl

/-- Foundation applied to a represented singleton rules out self-membership. -/
theorem zfModel_internalMem_irrefl (M : MembershipModel) (hZF : SatisfiesZF M)
    (n : M.Carrier) : ¬ M.mem n n := by
  intro hSelf
  obtain ⟨one, hOne⟩ := hZF.pairing n n
  have hMember : M.mem n one := (hOne n).mpr (Or.inl rfl)
  obtain ⟨least, hLeast, hMin⟩ := hZF.foundation one ⟨n, hMember⟩
  have hEq : least = n := ((hOne least).mp hLeast).elim id id
  subst least
  exact hMin n hSelf hMember

/-- Every member of internal omega is an ordinal included in internal omega. -/
theorem zfModel_internalOmega_member_ordinal_subset (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega n : M.Carrier} (hOmega : IsInternalOmega M omega) (hn : M.mem n omega) :
    IsMembershipOrdinal M n ∧ InternalSubset M n omega := by
  let formula : MembershipLanguage.Formula (Fin 2) :=
    (NameRankFormula.membershipOrdinal.relabel ![1]) ⊓ internalSubsetFormula 1 0
  let params : Fin 1 → M.Carrier := ![omega]
  have hAt (k : M.Carrier) :
      formula.Realize (Fin.snoc params k) ↔ IsMembershipOrdinal M k ∧
        InternalSubset M k omega := by
    have hOrdinal :
        (NameRankFormula.membershipOrdinal.relabel ![(1 : Fin 2)]).Realize
          (Fin.snoc params k) ↔ IsMembershipOrdinal M k := by
      rw [Formula.realize_relabel]
      have hAssignment : Fin.snoc params k ∘ ![(1 : Fin 2)] = ![k] := by
        funext i
        fin_cases i <;> rfl
      rw [hAssignment]
      exact NameRankFormula.membershipOrdinal_realizes M k
    unfold formula
    rw [Formula.realize_inf]
    exact and_congr hOrdinal (internalSubsetFormula_realizes M (Fin.snoc params k) 1 0)
  have hBase (e : M.Carrier) (hEmpty : M.IsEmptySet e) :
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
  have hStep (k s : M.Carrier) (hk : M.mem k omega) (hs : M.IsSuccessor k s)
      (hPrev : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params s) := by
    obtain ⟨hOrd, hSubset⟩ := (hAt k).mp hPrev
    apply (hAt s).mpr
    refine ⟨internalMembershipOrdinal_successor M hOrd hs, ?_⟩
    intro x hx
    rcases (hs x).mp hx with hxK | hEq
    · exact hSubset x hxK
    · exact hEq.symm ▸ hk
  exact (hAt n).mp (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep n hn)

/-- Membership in the model's omega is downward closed. -/
theorem zfModel_internalOmega_mem_downward (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega n j : M.Carrier} (hOmega : IsInternalOmega M omega)
    (hn : M.mem n omega) (hj : M.mem j n) : M.mem j omega :=
  (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hn).2 j hj

private theorem transitive_subset_ordinal_eq_or_mem (M : MembershipModel) (hZF : SatisfiesZF M) {a b : M.Carrier}
    (ha : IsTransitiveMembershipSet M a) (hb : IsMembershipOrdinal M b)
    (hSubset : InternalSubset M a b) : a = b ∨ M.mem a b := by
  classical
  by_cases hEq : a = b
  · exact Or.inl hEq
  · let formula : MembershipLanguage.Formula (Fin 2) := (memAt 1 0).not
    obtain ⟨difference, hDifference⟩ := separateMembershipFormula M hZF formula ![a] b
    have hDiff (x : M.Carrier) : M.mem x difference ↔ M.mem x b ∧ ¬ M.mem x a := by
      refine (hDifference x).trans (and_congr Iff.rfl ?_)
      have hLast : (1 : Fin 2) = Fin.last 1 := rfl
      simpa only [formula, Formula.realize_not, hLast, Fin.snoc_last,
        Fin.snoc_apply_zero, Matrix.cons_val_zero] using
        (not_congr (realize_memAt M (Fin.snoc ![a] x) 1 0))
    have hNonempty : ∃ x, M.mem x difference := by
      by_contra hEmpty
      apply hEq
      apply hZF.extensionality
      intro x
      refine ⟨hSubset x, ?_⟩
      intro hx
      by_contra hxA
      exact hEmpty ⟨x, (hDiff x).mpr ⟨hx, hxA⟩⟩
    obtain ⟨m, hm, hMin⟩ := hZF.foundation difference hNonempty
    obtain ⟨hmB, hmNotA⟩ := (hDiff m).mp hm
    have hAM : a = m := by
      apply hZF.extensionality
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
theorem zfModel_membershipOrdinal_compare (M : MembershipModel) (hZF : SatisfiesZF M) {a b : M.Carrier}
    (ha : IsMembershipOrdinal M a) (hb : IsMembershipOrdinal M b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  obtain ⟨common, hIntersection⟩ :=
    separateMembershipFormula M hZF (memAt 1 0) ![b] a
  have hCommon (x : M.Carrier) : M.mem x common ↔ M.mem x a ∧ M.mem x b :=
    (hIntersection x).trans (and_congr Iff.rfl (realize_memAt M (Fin.snoc ![b] x) 1 0))
  have hTrans : IsTransitiveMembershipSet M common := by
    intro x hx y hy
    obtain ⟨hxA, hxB⟩ := (hCommon x).mp hx
    exact (hCommon y).mpr ⟨ha.1 x hxA y hy, hb.1 x hxB y hy⟩
  have hA := transitive_subset_ordinal_eq_or_mem M hZF hTrans ha (fun x hx => ((hCommon x).mp hx).1)
  have hB := transitive_subset_ordinal_eq_or_mem M hZF hTrans hb (fun x hx => ((hCommon x).mp hx).2)
  rcases hA with hEqA | hMemA
  · rcases hB with hEqB | hMemB
    · exact Or.inl (hEqA.symm.trans hEqB)
    · exact Or.inr (Or.inl (hEqA ▸ hMemB))
  · rcases hB with hEqB | hMemB
    · exact Or.inr (Or.inr (hEqB ▸ hMemA))
    · exact (zfModel_internalMem_irrefl M hZF common
        ((hCommon common).mpr ⟨hMemA, hMemB⟩)).elim

/-- The least inductive set is a represented von Neumann ordinal. -/
theorem zfModel_internalOmega_isMembershipOrdinal (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega : M.Carrier} (hOmega : IsInternalOmega M omega) :
    IsMembershipOrdinal M omega := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn j hj
    exact zfModel_internalOmega_mem_downward M hZF hOmega hn hj
  · intro n hn
    exact (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hn).1.1
  · intro n hn k hk
    exact zfModel_membershipOrdinal_compare M hZF
      (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hn).1
      (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hk).1

end Papers.DixmierSpectra260926319v2.Certificate
