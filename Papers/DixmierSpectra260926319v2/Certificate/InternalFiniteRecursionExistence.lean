module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaInduction
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
import Mathlib.Tactic.FinCases

/-!
# Finite recursion prefixes in a semantic ZFC model

The induction predicate expresses existence of a graph on the successor of
its length parameter. A step formula has the given parameters and three
distinguished variables for the index, current value, and next value.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- A graph on the successor of the prefix length, with initial value and
consecutive values satisfying the step formula. -/
def IsInternalFiniteRecursionPrefix {p : ℕ} (M : MembershipModel)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → M.Carrier)
    (target zero initial n s graph : M.Carrier) : Prop :=
  M.IsSuccessor n s ∧ IsInternalSequenceIn M s target graph ∧
    InternalFunctionValue M graph zero initial ∧
    ∀ i : M.Carrier, M.mem i n →
      ∃ j a b : M.Carrier, M.IsSuccessor i j ∧ InternalFunctionValue M graph i a ∧
        InternalFunctionValue M graph j b ∧ step.Realize (Sum.elim params ![i, a, b])

@[no_expose] noncomputable def recursionPrefixSuccessorAt {α : Type*} (n s : α) :
    MembershipLanguage.Formula α :=
  allOne fun lift x => (memAt x (lift s)).iff
    (memAt x (lift n) ⊔ (Term.var x).equal (Term.var (lift n)))

theorem recursionPrefixSuccessorAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (n s : α) :
    (recursionPrefixSuccessorAt n s).Realize v ↔ M.IsSuccessor (v n) (v s) := by
  simp only [recursionPrefixSuccessorAt, realize_allOne M, Formula.realize_iff,
    Formula.realize_sup, realize_memAt M, Formula.realize_equal, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, MembershipModel.IsSuccessor]

private noncomputable def recursionPrefixStepAt {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (i a b : α) : MembershipLanguage.Formula α :=
  step.relabel (Sum.elim params ![i, a, b])

private theorem recursionPrefixStepAt_realizes {p : ℕ} {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3))
    (params : Fin p → α) (i a b : α) :
    (recursionPrefixStepAt step params i a b).Realize v ↔
      step.Realize (Sum.elim (v ∘ params) ![v i, v a, v b]) := by
  have hValuation : v ∘ Sum.elim params ![i, a, b] =
      Sum.elim (v ∘ params) ![v i, v a, v b] := by
    funext j
    cases j with
    | inl k => rfl
    | inr k => fin_cases k <;> rfl
  rw [recursionPrefixStepAt, Formula.realize_relabel, hValuation]

private noncomputable def recursionPrefixEquationsAt {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (n graph : α) : MembershipLanguage.Formula α :=
  allOne fun liftIndex i => (memAt i (liftIndex n)).imp
    (exOne fun liftSuccessor j =>
      exOne fun liftCurrent a =>
        exOne fun liftNext b =>
          let liftOld := liftNext ∘ liftCurrent ∘ liftSuccessor ∘ liftIndex
          let i' := liftNext (liftCurrent (liftSuccessor i))
          let j' := liftNext (liftCurrent j)
          let a' := liftNext a
          recursionPrefixSuccessorAt i' j' ⊓
            (valueAt (liftOld graph) i' a' ⊓
              (valueAt (liftOld graph) j' b ⊓
                recursionPrefixStepAt step (liftOld ∘ params) i' a' b)))

private theorem recursionPrefixEquationsAt_realizes {p : ℕ} {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (n graph : α) :
    (recursionPrefixEquationsAt step params n graph).Realize v ↔
      ∀ i : M.Carrier, M.mem i (v n) →
        ∃ j a b : M.Carrier, M.IsSuccessor i j ∧
          InternalFunctionValue M (v graph) i a ∧ InternalFunctionValue M (v graph) j b ∧
          step.Realize (Sum.elim (v ∘ params) ![i, a, b]) := by
  simp only [recursionPrefixEquationsAt, realize_allOne M, realize_exOne M,
    Formula.realize_imp, Formula.realize_inf, realize_memAt M,
    recursionPrefixSuccessorAt_realizes M, realize_valueAt M, recursionPrefixStepAt_realizes M,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A first-order formula for one exact recursion prefix with its domain and graph supplied. -/
@[no_expose] noncomputable def internalFiniteRecursionPrefixFormula {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n s graph : α) : MembershipLanguage.Formula α :=
  recursionPrefixSuccessorAt n s ⊓
    (internalFunctionGraphIntoFormula s target graph ⊓
      (valueAt graph zero initial ⊓ recursionPrefixEquationsAt step params n graph))

theorem internalFiniteRecursionPrefixFormula_realizes {p : ℕ} {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n s graph : α) :
    (internalFiniteRecursionPrefixFormula step params target zero initial n s graph).Realize v ↔
      IsInternalFiniteRecursionPrefix M step (v ∘ params)
        (v target) (v zero) (v initial) (v n) (v s) (v graph) := by
  simp only [internalFiniteRecursionPrefixFormula, Formula.realize_inf,
    recursionPrefixSuccessorAt_realizes M, internalFunctionGraphIntoFormula_realizes M,
    realize_valueAt M, recursionPrefixEquationsAt_realizes M, IsInternalFiniteRecursionPrefix,
    IsInternalFunctionGraphInto, IsInternalSequenceIn]

private noncomputable def recursionPrefixExistsAt {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n : α) : MembershipLanguage.Formula α :=
  exOne fun liftDomain s => exOne fun liftGraph graph =>
    let liftOld := liftGraph ∘ liftDomain
    internalFiniteRecursionPrefixFormula step (liftOld ∘ params)
      (liftOld target) (liftOld zero) (liftOld initial) (liftOld n) (liftGraph s) graph

private theorem recursionPrefixExistsAt_realizes {p : ℕ} {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial n : α) :
    (recursionPrefixExistsAt step params target zero initial n).Realize v ↔
      ∃ s graph : M.Carrier,
        IsInternalFiniteRecursionPrefix M step (v ∘ params)
          (v target) (v zero) (v initial) (v n) s graph := by
  simp only [recursionPrefixExistsAt, realize_exOne M, internalFiniteRecursionPrefixFormula_realizes M,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A step formula total into the represented target yields a represented
recursion prefix for each member of the model's omega. -/
theorem zfcModel_internalFiniteRecursion_prefixExists {p : ℕ} (Z : ZFCModel)
    {omega target zero initial : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hInitial : Z.1.mem initial target)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → Z.1.Carrier)
    (hTotal : ∀ i a : Z.1.Carrier, Z.1.mem i omega → Z.1.mem a target →
      ∃ b : Z.1.Carrier, Z.1.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b]))
    {n s : Z.1.Carrier} (hn : Z.1.mem n omega) (hs : Z.1.IsSuccessor n s) :
    ∃ graph : Z.1.Carrier,
      IsInternalFiniteRecursionPrefix Z.1 step stepParams target zero initial n s graph := by
  let params : Fin (p + 3) → Z.1.Carrier :=
    Fin.snoc (Fin.snoc (Fin.snoc stepParams target) zero) initial
  let positions (j : Fin p) : Fin (p + 4) := j.castSucc.castSucc.castSucc.castSucc
  let formula : MembershipLanguage.Formula (Fin (p + 4)) :=
    recursionPrefixExistsAt step positions (Fin.last p).castSucc.castSucc.castSucc
      (Fin.last (p + 1)).castSucc.castSucc (Fin.last (p + 2)).castSucc (Fin.last (p + 3))
  have hAt (k : Z.1.Carrier) : formula.Realize (Fin.snoc params k) ↔
      ∃ t graph : Z.1.Carrier,
        IsInternalFiniteRecursionPrefix Z.1 step stepParams target zero initial k t graph := by
    simpa only [formula, params, positions, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
      using (recursionPrefixExistsAt_realizes Z.1 (Fin.snoc params k) step positions
        (Fin.last p).castSucc.castSucc.castSucc (Fin.last (p + 1)).castSucc.castSucc
        (Fin.last (p + 2)).castSucc (Fin.last (p + 3)))
  have hEmptyEq (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) : e = zero :=
    Z.2.extensionality e zero fun x =>
      ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hSuccEq {k t u : Z.1.Carrier}
      (ht : Z.1.IsSuccessor k t) (hu : Z.1.IsSuccessor k u) : t = u :=
    Z.2.extensionality t u fun x => (ht x).trans (hu x).symm
  have hBase (e : Z.1.Carrier) (he : Z.1.IsEmptySet e) :
      formula.Realize (Fin.snoc params e) := by
    apply (hAt e).mpr
    have heq := hEmptyEq e he
    subst e
    obtain ⟨empty, hEmpty, hEmptyOmega⟩ := hOmega.1.1
    obtain ⟨one, hOne, _⟩ := hOmega.1.2 zero ((hEmptyEq empty hEmpty) ▸ hEmptyOmega)
    have hEmptySequence : IsInternalSequenceIn Z.1 zero target zero := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro entry hEntry
        exact (hZero entry hEntry).elim
      · intro i hi
        exact (hZero i hi).elim
      · intro _ _ _ entry _ hEntry _ _ _
        exact (hZero entry hEntry).elim
      · rintro _ _ ⟨entry, hEntry, _⟩
        exact (hZero entry hEntry).elim
    obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalSequence_appendSuccessor Z
      hOne (hZero zero) hEmptySequence hInitial
    refine ⟨one, graph, hOne, hGraph, (hValue zero initial).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    intro i hi
    exact (hZero i hi).elim
  have hStep (k t : Z.1.Carrier) (hk : Z.1.mem k omega) (ht : Z.1.IsSuccessor k t)
      (hPrevious : formula.Realize (Fin.snoc params k)) :
      formula.Realize (Fin.snoc params t) := by
    apply (hAt t).mpr
    obtain ⟨t', graph, ht', hGraph, hZeroValue, hEquations⟩ := (hAt k).mp hPrevious
    have hSame := hSuccEq ht' ht
    subst t'
    obtain ⟨a, entry, hEntry, hPair⟩ := hGraph.1.2.1 k ((ht k).mpr (Or.inr rfl))
    have ha : InternalFunctionValue Z.1 graph k a := ⟨entry, hEntry, hPair⟩
    obtain ⟨b, hb, hRelation⟩ := hTotal k a hk (hGraph.2 k a ha)
    obtain ⟨other, hOther, hOtherOmega⟩ := hOmega.1.2 k hk
    have htOmega : Z.1.mem t omega := (hSuccEq hOther ht) ▸ hOtherOmega
    obtain ⟨u, hu, _⟩ := hOmega.1.2 t htOmega
    obtain ⟨grown, hGrown, hValue⟩ := zfcModel_internalSequence_appendSuccessor Z
      hu (zfcModel_internalMem_irrefl Z t) hGraph hb
    have keep {i c : Z.1.Carrier} (hc : InternalFunctionValue Z.1 graph i c) :
        InternalFunctionValue Z.1 grown i c := (hValue i c).mpr (Or.inl hc)
    refine ⟨u, grown, hu, hGrown, keep hZeroValue, ?_⟩
    intro i hi
    rcases (ht i).mp hi with hi | rfl
    · obtain ⟨j, c, d, hj, hc, hd, hOldRelation⟩ := hEquations i hi
      exact ⟨j, c, d, hj, keep hc, keep hd, hOldRelation⟩
    · exact ⟨t, a, b, ht, keep ha, (hValue t b).mpr (Or.inr ⟨rfl, rfl⟩), hRelation⟩
  obtain ⟨t, graph, hPrefix⟩ :=
    (hAt n).mp (zfcModel_internalOmega_induction Z hOmega formula params hBase hStep n hn)
  have ht : Z.1.IsSuccessor n t := hPrefix.1
  have hEq := hSuccEq ht hs
  exact ⟨graph, hEq ▸ hPrefix⟩

end Papers.DixmierSpectra260926319v2.Certificate
