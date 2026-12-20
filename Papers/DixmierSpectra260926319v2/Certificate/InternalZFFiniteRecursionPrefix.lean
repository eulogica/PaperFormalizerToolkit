module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteRecursionExistence
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFFiniteSequenceSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFOmegaOrdinal

/-! Existence and agreement of represented finite recursion prefixes in semantic ZF. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory ForcingSemantics Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_injective)

private noncomputable def zfRecursionPrefixExistsAt {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n : α) : MembershipLanguage.Formula α :=
  exOne fun liftDomain s => exOne fun liftGraph graph =>
    let liftOld := liftGraph ∘ liftDomain
    internalFiniteRecursionPrefixFormula step (liftOld ∘ params)
      (liftOld target) (liftOld zero) (liftOld initial) (liftOld n) (liftGraph s) graph

private theorem zfRecursionPrefixExistsAt_realizes {p : ℕ} {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n : α) :
    (zfRecursionPrefixExistsAt step params target zero initial n).Realize v ↔
      ∃ s graph : M.Carrier,
        IsInternalFiniteRecursionPrefix M step (v ∘ params)
          (v target) (v zero) (v initial) (v n) s graph := by
  simp only [zfRecursionPrefixExistsAt, realize_exOne M,
    internalFiniteRecursionPrefixFormula_realizes M, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A step formula total into the represented target yields a represented
recursion prefix for each member of the model's omega. -/
theorem zfModel_internalFiniteRecursion_prefixExists {p : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target zero initial : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hInitial : M.mem initial target)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → M.Carrier)
    (hTotal : ∀ i a : M.Carrier, M.mem i omega → M.mem a target →
      ∃ b : M.Carrier, M.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b]))
    {n s : M.Carrier} (hn : M.mem n omega) (hs : M.IsSuccessor n s) :
    ∃ graph : M.Carrier,
      IsInternalFiniteRecursionPrefix M step stepParams target zero initial n s graph := by
  let params : Fin (p + 3) → M.Carrier :=
    Fin.snoc (Fin.snoc (Fin.snoc stepParams target) zero) initial
  let positions (j : Fin p) : Fin (p + 4) := j.castSucc.castSucc.castSucc.castSucc
  let formula : MembershipLanguage.Formula (Fin (p + 4)) :=
    zfRecursionPrefixExistsAt step positions (Fin.last p).castSucc.castSucc.castSucc
      (Fin.last (p + 1)).castSucc.castSucc (Fin.last (p + 2)).castSucc (Fin.last (p + 3))
  have hAt (k : M.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∃ t graph : M.Carrier,
        IsInternalFiniteRecursionPrefix M step stepParams target zero initial k t graph := by
    simpa only [formula, params, positions, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
      using (zfRecursionPrefixExistsAt_realizes M (Fin.snoc params k) step positions
        (Fin.last p).castSucc.castSucc.castSucc (Fin.last (p + 1)).castSucc.castSucc
        (Fin.last (p + 2)).castSucc (Fin.last (p + 3)))
  have hEmptyEq (e : M.Carrier) (he : M.IsEmptySet e) : e = zero :=
    hZF.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hSuccEq {k t u : M.Carrier}
      (ht : M.IsSuccessor k t) (hu : M.IsSuccessor k u) : t = u :=
    hZF.extensionality t u fun x => (ht x).trans (hu x).symm
  have hBase (e : M.Carrier) (he : M.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    have heq := hEmptyEq e he
    subst e
    obtain ⟨empty, hEmpty, hEmptyOmega⟩ := hOmega.1.1
    obtain ⟨one, hOne, _⟩ := hOmega.1.2 zero ((hEmptyEq empty hEmpty) ▸ hEmptyOmega)
    have hEmptySequence : IsInternalSequenceIn M zero target zero := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro entry hEntry
        exact (hZero entry hEntry).elim
      · intro i hi
        exact (hZero i hi).elim
      · intro _ _ _ entry _ hEntry _ _ _
        exact (hZero entry hEntry).elim
      · rintro _ _ ⟨entry, hEntry, _⟩
        exact (hZero entry hEntry).elim
    obtain ⟨graph, hGraph, hValue⟩ := zfModel_internalSequence_appendSuccessor M hZF
      hOne (hZero zero) hEmptySequence hInitial
    refine ⟨one, graph, hOne, hGraph, (hValue zero initial).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    intro i hi
    exact (hZero i hi).elim
  have hStep (k t : M.Carrier) (hk : M.mem k omega) (ht : M.IsSuccessor k t)
      (hPrevious : formula.Realize (Fin.snoc params k)) :
      formula.Realize (Fin.snoc params t) := by
    apply (hAt t).mpr
    obtain ⟨t', graph, ht', hGraph, hZeroValue, hEquations⟩ := (hAt k).mp hPrevious
    have hSame := hSuccEq ht' ht
    subst t'
    obtain ⟨a, entry, hEntry, hPair⟩ := hGraph.1.2.1 k ((ht k).mpr (Or.inr rfl))
    have ha : InternalFunctionValue M graph k a := ⟨entry, hEntry, hPair⟩
    obtain ⟨b, hb, hRelation⟩ := hTotal k a hk (hGraph.2 k a ha)
    obtain ⟨other, hOther, hOtherOmega⟩ := hOmega.1.2 k hk
    have htOmega : M.mem t omega := (hSuccEq hOther ht) ▸ hOtherOmega
    obtain ⟨u, hu, _⟩ := hOmega.1.2 t htOmega
    obtain ⟨grown, hGrown, hValue⟩ := zfModel_internalSequence_appendSuccessor M hZF
      hu (zfModel_internalMem_irrefl M hZF t) hGraph hb
    have keep {i c : M.Carrier} (hc : InternalFunctionValue M graph i c) :
        InternalFunctionValue M grown i c := (hValue i c).mpr (Or.inl hc)
    refine ⟨u, grown, hu, hGrown, keep hZeroValue, ?_⟩
    intro i hi
    rcases (ht i).mp hi with hi | rfl
    · obtain ⟨j, c, d, hj, hc, hd, hOldRelation⟩ := hEquations i hi
      exact ⟨j, c, d, hj, keep hc, keep hd, hOldRelation⟩
    · exact ⟨t, a, b, ht, keep ha, (hValue t b).mpr (Or.inr ⟨rfl, rfl⟩), hRelation⟩
  obtain ⟨t, graph, hPrefix⟩ :=
    (hAt n).mp (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep n hn)
  have ht : M.IsSuccessor n t := hPrefix.1
  have hEq := hSuccEq ht hs
  exact ⟨graph, hEq ▸ hPrefix⟩

private noncomputable def zfRecursionPrefixAgreementAt {α : Type*} (left right index : α) :
    MembershipLanguage.Formula α :=
  allOne fun liftLeft a => allOne fun liftRight b =>
    (valueAt (liftRight (liftLeft left)) (liftRight (liftLeft index)) (liftRight a)).imp
      ((valueAt (liftRight (liftLeft right)) (liftRight (liftLeft index)) b).imp
        ((Term.var (liftRight a)).equal (Term.var b)))

private theorem zfRecursionPrefixAgreementAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (left right index : α) :
    (zfRecursionPrefixAgreementAt left right index).Realize v ↔
      ∀ a b : M.Carrier, InternalFunctionValue M (v left) (v index) a →
        InternalFunctionValue M (v right) (v index) b → a = b := by
  simp only [zfRecursionPrefixAgreementAt, realize_allOne M, Formula.realize_imp, realize_valueAt M,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

/-- Two prefixes of the same recursion agree at each index where both graphs have a value. -/
theorem zfModel_internalFiniteRecursion_prefix_agree {p : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target zero initial n s m t left right : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → M.Carrier)
    (hUnique : ∀ i a b c : M.Carrier, M.mem i omega → M.mem a target →
      M.mem b target → M.mem c target →
      step.Realize (Sum.elim stepParams ![i, a, b]) →
      step.Realize (Sum.elim stepParams ![i, a, c]) → b = c)
    (hn : M.mem n omega) (hm : M.mem m omega)
    (hLeft : IsInternalFiniteRecursionPrefix M step stepParams target zero initial n s left)
    (hRight : IsInternalFiniteRecursionPrefix M step stepParams target zero initial m t right) :
    ∀ i a b : M.Carrier, InternalFunctionValue M left i a →
      InternalFunctionValue M right i b → a = b := by
  obtain ⟨hSuccLeft, hGraphLeft, hInitialLeft, hStepsLeft⟩ := hLeft
  obtain ⟨hSuccRight, hGraphRight, hInitialRight, hStepsRight⟩ := hRight
  obtain ⟨hOrdLeft, hSubsetLeft⟩ := zfModel_internalOmega_member_ordinal_subset M hZF hOmega hn
  have hOrdRight := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega hm).1
  have valueUnique {d graph i a b : M.Carrier}
      (hGraph : IsInternalSequenceIn M d target graph)
      (ha : InternalFunctionValue M graph i a)
      (hb : InternalFunctionValue M graph i b) : a = b := by
    obtain ⟨entryA, hEntryA, hPairA⟩ := ha
    obtain ⟨entryB, hEntryB, hPairB⟩ := hb
    exact hGraph.1.2.2 i a b entryA entryB hEntryA hEntryB hPairA hPairB
  have valueInDomain {d graph i a : M.Carrier}
      (hGraph : IsInternalSequenceIn M d target graph)
      (ha : InternalFunctionValue M graph i a) : M.mem i d := by
    obtain ⟨entry, hEntry, hPair⟩ := ha
    obtain ⟨j, _, hj, hPair'⟩ := hGraph.1.1 entry hEntry
    have hEq : j = i := (kuratowskiPair_injective M hZF hPair' hPair).1
    exact hEq ▸ hj
  have predecessorInLength {k j length domain graph a : M.Carrier}
      (hTrans : IsTransitiveMembershipSet M length)
      (hDomain : M.IsSuccessor length domain)
      (hGraph : IsInternalSequenceIn M domain target graph)
      (hNext : M.IsSuccessor k j)
      (ha : InternalFunctionValue M graph j a) : M.mem k length := by
    have hk : M.mem k j := (hNext k).mpr (Or.inr rfl)
    rcases (hDomain j).mp (valueInDomain hGraph ha) with hj | hEq
    · exact hTrans j hj k hk
    · exact hEq ▸ hk
  have successorEq {k u v : M.Carrier}
      (hu : M.IsSuccessor k u) (hv : M.IsSuccessor k v) : u = v :=
    hZF.extensionality u v fun x => (hu x).trans (hv x).symm
  let formula : MembershipLanguage.Formula (Fin 3) := zfRecursionPrefixAgreementAt 0 1 2
  let params : Fin 2 → M.Carrier := ![left, right]
  have hAt (k : M.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∀ a b : M.Carrier, InternalFunctionValue M left k a →
        InternalFunctionValue M right k b → a = b :=
    zfRecursionPrefixAgreementAt_realizes M (Fin.snoc params k) 0 1 2
  have hBase (e : M.Carrier) (he : M.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    have heq : e = zero := hZF.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
    subst e
    intro a b ha hb
    exact (valueUnique hGraphLeft ha hInitialLeft).trans (valueUnique hGraphRight hInitialRight hb)
  have hStep (k j : M.Carrier) (hk : M.mem k omega) (hj : M.IsSuccessor k j)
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
      (hGraphLeft.2 k cLeft hOldLeft) (hGraphLeft.2 j dLeft hNewLeft)
      (hGraphRight.2 j dRight hNewRight) hRelLeft hRelRight
    exact (valueUnique hGraphLeft ha hNewLeft).trans
      (hNewEq.trans (valueUnique hGraphRight hNewRight hb))
  intro i a b ha hb
  have hi : M.mem i omega := by
    rcases (hSuccLeft i).mp (valueInDomain hGraphLeft ha) with hi | hEq
    · exact hSubsetLeft i hi
    · exact hEq.symm ▸ hn
  exact (hAt i).mp (zfModel_internalOmega_induction M hZF hOmega formula params hBase hStep i hi)
    a b ha hb

end Papers.DixmierSpectra260926319v2.Certificate
