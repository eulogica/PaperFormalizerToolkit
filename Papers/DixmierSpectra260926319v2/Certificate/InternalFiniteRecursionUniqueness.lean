module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteRecursionExistence
public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaOrdinal

/-!
# Agreement of finite recursion prefixes in a semantic ZFC model

The induction predicate compares the two graph values when both are defined.
At a successor, each graph value puts that index in its prefix domain, and
transitivity of the prefix length puts the preceding index in its step range.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics Helpers.JechModelRelativeRecursion
open ForcingSemantics.NameRankFormula (zfcModel_kuratowskiPair_injective)

private noncomputable def recursionPrefixAgreementAt {α : Type*} (left right index : α) :
    MembershipLanguage.Formula α :=
  allOne fun liftLeft a => allOne fun liftRight b =>
    (valueAt (liftRight (liftLeft left)) (liftRight (liftLeft index)) (liftRight a)).imp
      ((valueAt (liftRight (liftLeft right)) (liftRight (liftLeft index)) b).imp
        ((Term.var (liftRight a)).equal (Term.var b)))

private theorem recursionPrefixAgreementAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (left right index : α) :
    (recursionPrefixAgreementAt left right index).Realize v ↔
      ∀ a b : M.Carrier, InternalFunctionValue M (v left) (v index) a →
        InternalFunctionValue M (v right) (v index) b → a = b := by
  simp only [recursionPrefixAgreementAt, realize_allOne M, Formula.realize_imp, realize_valueAt M,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

/-- Two prefixes of the same recursion agree at each index where both graphs have a value. -/
theorem zfcModel_internalFiniteRecursion_prefix_agree {p : ℕ} (Z : ZFCModel)
    {omega target zero initial n s m t left right : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → Z.1.Carrier)
    (hUnique : ∀ i a b c : Z.1.Carrier, Z.1.mem i omega → Z.1.mem a target →
      Z.1.mem b target → Z.1.mem c target →
      step.Realize (Sum.elim stepParams ![i, a, b]) →
      step.Realize (Sum.elim stepParams ![i, a, c]) → b = c)
    (hn : Z.1.mem n omega) (hm : Z.1.mem m omega)
    (hLeft : IsInternalFiniteRecursionPrefix Z.1 step stepParams target zero initial n s left)
    (hRight : IsInternalFiniteRecursionPrefix Z.1 step stepParams target zero initial m t right) :
    ∀ i a b : Z.1.Carrier, InternalFunctionValue Z.1 left i a →
      InternalFunctionValue Z.1 right i b → a = b := by
  obtain ⟨hSuccLeft, hGraphLeft, hInitialLeft, hStepsLeft⟩ := hLeft
  obtain ⟨hSuccRight, hGraphRight, hInitialRight, hStepsRight⟩ := hRight
  obtain ⟨hOrdLeft, hSubsetLeft⟩ := zfcModel_internalOmega_member_ordinal_subset Z hOmega hn
  have hOrdRight := (zfcModel_internalOmega_member_ordinal_subset Z hOmega hm).1
  have valueUnique {d graph i a b : Z.1.Carrier}
      (hGraph : IsInternalSequenceIn Z.1 d target graph)
      (ha : InternalFunctionValue Z.1 graph i a)
      (hb : InternalFunctionValue Z.1 graph i b) : a = b := by
    obtain ⟨entryA, hEntryA, hPairA⟩ := ha
    obtain ⟨entryB, hEntryB, hPairB⟩ := hb
    exact hGraph.1.2.2 i a b entryA entryB hEntryA hEntryB hPairA hPairB
  have valueInDomain {d graph i a : Z.1.Carrier}
      (hGraph : IsInternalSequenceIn Z.1 d target graph)
      (ha : InternalFunctionValue Z.1 graph i a) : Z.1.mem i d := by
    obtain ⟨entry, hEntry, hPair⟩ := ha
    obtain ⟨j, _, hj, hPair'⟩ := hGraph.1.1 entry hEntry
    have hEq : j = i := (zfcModel_kuratowskiPair_injective Z hPair' hPair).1
    exact hEq ▸ hj
  have predecessorInLength {k j length domain graph a : Z.1.Carrier}
      (hTrans : IsTransitiveMembershipSet Z.1 length)
      (hDomain : Z.1.IsSuccessor length domain)
      (hGraph : IsInternalSequenceIn Z.1 domain target graph)
      (hNext : Z.1.IsSuccessor k j)
      (ha : InternalFunctionValue Z.1 graph j a) : Z.1.mem k length := by
    have hk : Z.1.mem k j := (hNext k).mpr (Or.inr rfl)
    rcases (hDomain j).mp (valueInDomain hGraph ha) with hj | hEq
    · exact hTrans j hj k hk
    · exact hEq ▸ hk
  have successorEq {k u v : Z.1.Carrier}
      (hu : Z.1.IsSuccessor k u) (hv : Z.1.IsSuccessor k v) : u = v :=
    Z.2.extensionality u v fun x => (hu x).trans (hv x).symm
  let formula : MembershipLanguage.Formula (Fin 3) := recursionPrefixAgreementAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![left, right]
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ a b : Z.1.Carrier, InternalFunctionValue Z.1 left k a →
        InternalFunctionValue Z.1 right k b → a = b :=
    recursionPrefixAgreementAt_realizes Z.1 (Fin.snoc params k) 0 1 2
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    have heq : e = zero := Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    intro a b ha hb
    exact (valueUnique hGraphLeft ha hInitialLeft).trans (valueUnique hGraphRight hInitialRight hb)
  have hStep (k j : Z.1.Carrier) (hk : Z.1.mem k omega) (hj : Z.1.IsSuccessor k j)
      (hPrevious : formula.Realize (Fin.snoc params k)) : formula.Realize (Fin.snoc params j) := by
    apply (hAt j).mpr
    intro a b ha hb
    have hkLeft := predecessorInLength hOrdLeft.1 hSuccLeft hGraphLeft hj ha
    have hkRight := predecessorInLength hOrdRight.1 hSuccRight hGraphRight hj hb
    obtain ⟨jLeft, cLeft, dLeft, hNextLeft, hOldLeft, hNewLeft, hRelLeft⟩ := hStepsLeft k hkLeft
    obtain ⟨jRight, cRight, dRight, hNextRight, hOldRight, hNewRight, hRelRight⟩ :=
      hStepsRight k hkRight
    have hjLeft : jLeft = j := successorEq hNextLeft hj
    have hjRight : jRight = j := successorEq hNextRight hj
    subst jLeft
    subst jRight
    have hOldEq : cRight = cLeft := ((hAt k).mp hPrevious cLeft cRight hOldLeft hOldRight).symm
    subst cRight
    have hNewEq : dLeft = dRight := hUnique k cLeft dLeft dRight hk
      (hGraphLeft.2 k cLeft hOldLeft) (hGraphLeft.2 j dLeft hNewLeft) (hGraphRight.2 j dRight hNewRight)
      hRelLeft hRelRight
    exact (valueUnique hGraphLeft ha hNewLeft).trans
      (hNewEq.trans (valueUnique hGraphRight hNewRight hb))
  intro i a b ha hb
  have hi : Z.1.mem i omega := by
    rcases (hSuccLeft i).mp (valueInDomain hGraphLeft ha) with hi | hEq
    · exact hSubsetLeft i hi
    · exact hEq.symm ▸ hn
  exact (hAt i).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep i hi)
    a b ha hb

end Papers.DixmierSpectra260926319v2.Certificate
