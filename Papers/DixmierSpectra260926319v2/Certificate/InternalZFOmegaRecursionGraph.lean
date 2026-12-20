module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaRecursionGraph
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFFiniteRecursionPrefix
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFGraphOfRealizedFunction

/-!
Replacement represents the full graph of a formula-defined recursion on internal omega
in semantic ZF.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF)

/-- Replacement collects the full graph of a formula-defined recursion on internal omega. -/
theorem zfModel_internalOmegaRecursion_graphExists {p : ℕ}
    (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega target zero initial : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hInitial : M.mem initial target)
    (step : MembershipLanguage.Formula (Fin p ⊕ Fin 3)) (stepParams : Fin p → M.Carrier)
    (hStep : ∀ i a : M.Carrier, M.mem i omega → M.mem a target →
      ∃! b : M.Carrier, M.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b])) :
    ∃ graph : M.Carrier,
      IsInternalOmegaRecursionGraph M step stepParams omega target zero initial graph ∧
        ∀ i a : M.Carrier, InternalFunctionValue M graph i a ↔ M.mem i omega ∧
          IsInternalFiniteRecursionPrefixValue M step stepParams target zero initial i a := by
  have hTotal (i a : M.Carrier) (hi : M.mem i omega) (ha : M.mem a target) :
      ∃ b : M.Carrier, M.mem b target ∧ step.Realize (Sum.elim stepParams ![i, a, b]) := by
    obtain ⟨b, hb, _⟩ := hStep i a hi ha
    exact ⟨b, hb⟩
  have hUnique (i a b c : M.Carrier) (hi : M.mem i omega) (ha : M.mem a target)
      (hb : M.mem b target) (hc : M.mem c target)
      (hB : step.Realize (Sum.elim stepParams ![i, a, b]))
      (hC : step.Realize (Sum.elim stepParams ![i, a, c])) : b = c := by
    obtain ⟨w, _, hW⟩ := hStep i a hi ha
    exact (hW b ⟨hb, hB⟩).trans (hW c ⟨hc, hC⟩).symm
  have hFunction (i : M.Carrier) (hi : M.mem i omega) :
      ∃! a, IsInternalFiniteRecursionPrefixValue M step stepParams target zero initial i a := by
    obtain ⟨s, hs, _⟩ := hOmega.1.2 i hi
    obtain ⟨prefixGraph, hPrefix⟩ :=
      zfModel_internalFiniteRecursion_prefixExists M hZF hOmega hZero hInitial
        step stepParams hTotal hi hs
    have hSeq := hPrefix.2.1
    obtain ⟨a, entry, hEntry, hPair⟩ := hSeq.1.2.1 i ((hs i).mpr (Or.inr rfl))
    have ha : InternalFunctionValue M prefixGraph i a := ⟨entry, hEntry, hPair⟩
    refine ⟨a, ⟨s, prefixGraph, hPrefix, ha⟩, ?_⟩
    rintro b ⟨t, other, hOther, hb⟩
    exact zfModel_internalFiniteRecursion_prefix_agree M hZF hOmega hZero step stepParams
      hUnique hi hi hOther hPrefix i b a hb ha
  let params : Fin (p + 3) → M.Carrier :=
    Fin.snoc (Fin.snoc (Fin.snoc stepParams target) zero) initial
  let positions (j : Fin p) : Fin (p + 5) := j.castSucc.castSucc.castSucc.castSucc.castSucc
  let formula : MembershipLanguage.Formula (Fin (p + 5)) :=
    recursionPrefixValueAt step positions (Fin.last p).castSucc.castSucc.castSucc.castSucc
      (Fin.last (p + 1)).castSucc.castSucc.castSucc (Fin.last (p + 2)).castSucc.castSucc
      (Fin.last (p + 3)).castSucc (Fin.last (p + 4))
  have hRealizes (i a : M.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) a) ↔
        IsInternalFiniteRecursionPrefixValue M step stepParams target zero initial i a := by
    simpa only [formula, params, positions, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
      using (recursionPrefixValueAt_realizes M (Fin.snoc (Fin.snoc params i) a) step positions
        (Fin.last p).castSucc.castSucc.castSucc.castSucc
        (Fin.last (p + 1)).castSucc.castSucc.castSucc (Fin.last (p + 2)).castSucc.castSucc
        (Fin.last (p + 3)).castSucc (Fin.last (p + 4)))
  obtain ⟨graph, hGraph, hValue⟩ := zfModel_graphOfRealizedFunction M hZF omega formula params
    (IsInternalFiniteRecursionPrefixValue M step stepParams target zero initial) hRealizes hFunction
  refine ⟨graph, ⟨⟨hGraph, ?_⟩, ?_, ?_⟩, hValue⟩
  · intro i a ha
    obtain ⟨_, _, _, hPrefix, hPrefixValue⟩ := (hValue i a).mp ha
    exact hPrefix.2.1.2 i a hPrefixValue
  · obtain ⟨empty, hEmpty, hEmptyOmega⟩ := hOmega.1.1
    have hEq : empty = zero := hZF.extensionality empty zero fun x =>
      ⟨fun hx => (hEmpty x hx).elim, fun hx => (hZero x hx).elim⟩
    have hZeroOmega : M.mem zero omega := hEq ▸ hEmptyOmega
    obtain ⟨_, ⟨s, prefixGraph, hPrefix, _⟩, _⟩ := hFunction zero hZeroOmega
    exact (hValue zero initial).mpr ⟨hZeroOmega, s, prefixGraph, hPrefix, hPrefix.2.2.1⟩
  · intro i j a b hi hj ha hb
    obtain ⟨_, s, left, hLeft, hLeftValue⟩ := (hValue i a).mp ha
    obtain ⟨hjOmega, t, right, hRight, hRightValue⟩ := (hValue j b).mp hb
    obtain ⟨j', c, d, hj', hOld, hNext, hRelation⟩ :=
      hRight.2.2.2 i ((hj i).mpr (Or.inr rfl))
    have hjEq : j' = j := hZF.extensionality j' j fun x => (hj' x).trans (hj x).symm
    subst j'
    have haEq : c = a := zfModel_internalFiniteRecursion_prefix_agree M hZF hOmega hZero
      step stepParams hUnique hjOmega hi hRight hLeft i c a hOld hLeftValue
    have hbEq : d = b := graphValue_unique M hRight.2.1.1 hNext hRightValue
    subst c
    subst d
    exact hRelation

end Papers.DixmierSpectra260926319v2.Certificate
