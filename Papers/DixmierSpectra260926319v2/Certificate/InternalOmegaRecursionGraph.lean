module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteRecursionUniqueness
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# A represented recursion graph on internal omega

A value at an index is the last value of a prefix ending at that index.
Prefix existence and agreement make this relation total and single-valued
on the model's omega, so Replacement collects its graph.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- The value at the last index of an exact recursion prefix. -/
def IsInternalFiniteRecursionPrefixValue {p : ℕ} (M : MembershipModel)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → M.Carrier)
    (target zero initial i a : M.Carrier) : Prop :=
  ∃ s prefixGraph : M.Carrier,
    IsInternalFiniteRecursionPrefix M step params target zero initial i s prefixGraph ∧
      InternalFunctionValue M prefixGraph i a

/-- The graph of a target-valued recursion with initial and successor equations. -/
def IsInternalOmegaRecursionGraph {p : ℕ} (M : MembershipModel)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → M.Carrier)
    (omega target zero initial graph : M.Carrier) : Prop :=
  IsInternalSequenceIn M omega target graph ∧
    InternalFunctionValue M graph zero initial ∧
    ∀ i j a b : M.Carrier, M.mem i omega → M.IsSuccessor i j →
      InternalFunctionValue M graph i a → InternalFunctionValue M graph j b →
      step.Realize (Sum.elim params ![i, a, b])

@[no_expose] noncomputable def recursionPrefixValueAt {p : ℕ} {α : Type*}
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial i a : α) : MembershipLanguage.Formula α :=
  exOne fun liftDomain s => exOne fun liftGraph graph =>
    let liftOld := liftGraph ∘ liftDomain
    internalFiniteRecursionPrefixFormula step (liftOld ∘ params)
      (liftOld target) (liftOld zero) (liftOld initial) (liftOld i) (liftGraph s) graph ⊓
      valueAt graph (liftOld i) (liftOld a)

theorem recursionPrefixValueAt_realizes {p : ℕ} {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (params : Fin p → α)
    (target zero initial i a : α) :
    (recursionPrefixValueAt step params target zero initial i a).Realize v ↔
      IsInternalFiniteRecursionPrefixValue M step (v ∘ params)
        (v target) (v zero) (v initial) (v i) (v a) := by
  simp only [recursionPrefixValueAt, IsInternalFiniteRecursionPrefixValue, realize_exOne M,
    Formula.realize_inf, internalFiniteRecursionPrefixFormula_realizes M, realize_valueAt M,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- Replacement collects the full graph of a formula-defined recursion on internal omega. -/
theorem zfcModel_internalOmegaRecursion_graphExists {p : ℕ} (Z : ZFCModel)
    {omega target zero initial : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hInitial : Z.1.mem initial target)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → Z.1.Carrier)
    (hStep : ∀ i a : Z.1.Carrier, Z.1.mem i omega → Z.1.mem a target →
      ∃! b : Z.1.Carrier, Z.1.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b])) :
    ∃ graph : Z.1.Carrier,
      IsInternalOmegaRecursionGraph Z.1 step stepParams omega target zero initial graph ∧
        ∀ i a : Z.1.Carrier, InternalFunctionValue Z.1 graph i a ↔ Z.1.mem i omega ∧
          IsInternalFiniteRecursionPrefixValue Z.1 step stepParams target zero initial i a := by
  have hTotal (i a : Z.1.Carrier) (hi : Z.1.mem i omega) (ha : Z.1.mem a target) :
      ∃ b : Z.1.Carrier, Z.1.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b]) := by
    obtain ⟨b, hb, _⟩ := hStep i a hi ha
    exact ⟨b, hb⟩
  have hUnique (i a b c : Z.1.Carrier) (hi : Z.1.mem i omega) (ha : Z.1.mem a target)
      (hb : Z.1.mem b target) (hc : Z.1.mem c target)
      (hB : step.Realize (Sum.elim stepParams ![i, a, b]))
      (hC : step.Realize (Sum.elim stepParams ![i, a, c])) : b = c := by
    obtain ⟨w, _, hW⟩ := hStep i a hi ha
    exact (hW b ⟨hb, hB⟩).trans (hW c ⟨hc, hC⟩).symm
  have hFunction (i : Z.1.Carrier) (hi : Z.1.mem i omega) :
      ∃! a, IsInternalFiniteRecursionPrefixValue Z.1 step stepParams target zero initial i a := by
    obtain ⟨s, hs, _⟩ := hOmega.1.2 i hi
    obtain ⟨prefixGraph, hPrefix⟩ :=
      zfcModel_internalFiniteRecursion_prefixExists Z hOmega hZero hInitial step stepParams hTotal hi hs
    have hSeq := hPrefix.2.1
    obtain ⟨a, entry, hEntry, hPair⟩ := hSeq.1.2.1 i ((hs i).mpr (Or.inr rfl))
    have ha : InternalFunctionValue Z.1 prefixGraph i a := ⟨entry, hEntry, hPair⟩
    refine ⟨a, ⟨s, prefixGraph, hPrefix, ha⟩, ?_⟩
    rintro b ⟨t, other, hOther, hb⟩
    exact zfcModel_internalFiniteRecursion_prefix_agree Z hOmega hZero step stepParams
      hUnique hi hi hOther hPrefix i b a hb ha
  let params : Fin (p + 3) → Z.1.Carrier :=
    Fin.snoc (Fin.snoc (Fin.snoc stepParams target) zero) initial
  let positions (j : Fin p) : Fin (p + 5) := j.castSucc.castSucc.castSucc.castSucc.castSucc
  let formula : MembershipLanguage.Formula (Fin (p + 5)) :=
    recursionPrefixValueAt step positions (Fin.last p).castSucc.castSucc.castSucc.castSucc
      (Fin.last (p + 1)).castSucc.castSucc.castSucc (Fin.last (p + 2)).castSucc.castSucc
      (Fin.last (p + 3)).castSucc (Fin.last (p + 4))
  have hRealizes (i a : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔
        IsInternalFiniteRecursionPrefixValue Z.1 step stepParams target zero initial i a := by
    simpa only [formula, params, positions, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
      using (recursionPrefixValueAt_realizes Z.1 (Fin.snoc (Fin.snoc params i) a) step positions
        (Fin.last p).castSucc.castSucc.castSucc.castSucc
        (Fin.last (p + 1)).castSucc.castSucc.castSucc (Fin.last (p + 2)).castSucc.castSucc
        (Fin.last (p + 3)).castSucc (Fin.last (p + 4)))
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z omega formula params
    (IsInternalFiniteRecursionPrefixValue Z.1 step stepParams target zero initial) hRealizes hFunction
  refine ⟨graph, ⟨⟨hGraph, ?_⟩, ?_, ?_⟩, hValue⟩
  · intro i a ha
    obtain ⟨_, _, _, hPrefix, hPrefixValue⟩ := (hValue i a).mp ha
    exact hPrefix.2.1.2 i a hPrefixValue
  · obtain ⟨empty, hEmpty, hEmptyOmega⟩ := hOmega.1.1
    have hEq : empty = zero := Z.2.extensionality empty zero fun x =>
      ⟨fun hx => (hEmpty x hx).elim, fun hx => (hZero x hx).elim⟩
    have hZeroOmega : Z.1.mem zero omega := hEq ▸ hEmptyOmega
    obtain ⟨_, ⟨s, prefixGraph, hPrefix, _⟩, _⟩ := hFunction zero hZeroOmega
    exact (hValue zero initial).mpr ⟨hZeroOmega, s, prefixGraph, hPrefix, hPrefix.2.2.1⟩
  · intro i j a b hi hj ha hb
    obtain ⟨_, s, left, hLeft, hLeftValue⟩ := (hValue i a).mp ha
    obtain ⟨hjOmega, t, right, hRight, hRightValue⟩ := (hValue j b).mp hb
    obtain ⟨j', c, d, hj', hOld, hNext, hRelation⟩ :=
      hRight.2.2.2 i ((hj i).mpr (Or.inr rfl))
    have hjEq : j' = j := Z.2.extensionality j' j fun x => (hj' x).trans (hj x).symm
    subst j'
    have haEq : c = a := zfcModel_internalFiniteRecursion_prefix_agree Z hOmega hZero
      step stepParams hUnique hjOmega hi hRight hLeft i c a hOld hLeftValue
    have hbEq : d = b := graphValue_unique Z.1 hRight.2.1.1 hNext hRightValue
    subst c
    subst d
    exact hRelation

end Papers.DixmierSpectra260926319v2.Certificate
