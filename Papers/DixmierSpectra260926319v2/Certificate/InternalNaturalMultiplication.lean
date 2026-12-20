module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAddition
import Mathlib.Tactic.FinCases

/-!
# Multiplication on a model's internal natural numbers

For a fixed left factor, start at the represented zero and add the left
factor at each step. The product is the value at the right factor.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- The multiplication step adds the fixed left factor to the current value. -/
@[no_expose] noncomputable def internalNaturalMultiplicationStepFormula :
    MembershipLanguage.Formula (Fin 3 ⊕ Fin 3) :=
  internalNaturalAdditionFormula (Sum.inl 0) (Sum.inl 1)
    (Sum.inr 1) (Sum.inl 2) (Sum.inr 2)

theorem internalNaturalMultiplicationStepFormula_realizes (M : MembershipModel)
    (omega zero left i a b : M.Carrier) :
    internalNaturalMultiplicationStepFormula.Realize (Sum.elim ![omega, zero, left] ![i, a, b]) ↔
      IsInternalNaturalAddition M omega zero a left b := by
  simp only [internalNaturalMultiplicationStepFormula, internalNaturalAdditionFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr] <;> rfl

/-- The bounded multiplication relation on the model's omega. -/
def IsInternalNaturalMultiplication (M : MembershipModel)
    (omega zero left right result : M.Carrier) : Prop :=
  M.mem left omega ∧ M.mem right omega ∧ M.mem result omega ∧
    IsInternalFiniteRecursionPrefixValue M internalNaturalMultiplicationStepFormula
      ![omega, zero, left] omega zero zero right result

/-- The membership-language formula for the product with designated omega and zero. -/
@[no_expose] noncomputable def internalNaturalMultiplicationFormula {α : Type*}
    (omega zero left right result : α) : MembershipLanguage.Formula α :=
  memAt left omega ⊓ (memAt right omega ⊓ (memAt result omega ⊓
    recursionPrefixValueAt internalNaturalMultiplicationStepFormula ![omega, zero, left]
      omega zero zero right result))

theorem internalNaturalMultiplicationFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left right result : α) :
    (internalNaturalMultiplicationFormula omega zero left right result).Realize v ↔
      IsInternalNaturalMultiplication M (v omega) (v zero) (v left) (v right) (v result) := by
  have hParams : v ∘ (![omega, zero, left] : Fin 3 → α) = ![v omega, v zero, v left] := by
    funext k
    fin_cases k <;> rfl
  simp only [internalNaturalMultiplicationFormula, IsInternalNaturalMultiplication,
    Formula.realize_inf, realize_memAt M, recursionPrefixValueAt_realizes M, hParams]

/-- The model contains the exact multiplication graph for a fixed left factor. -/
theorem zfcModel_internalNaturalMultiplication_graphExists (Z : ZFCModel)
    {omega zero left : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeft : Z.1.mem left omega) :
    ∃ graph : Z.1.Carrier,
      IsInternalOmegaRecursionGraph Z.1 internalNaturalMultiplicationStepFormula
        ![omega, zero, left] omega omega zero zero graph ∧
      ∀ right result : Z.1.Carrier, InternalFunctionValue Z.1 graph right result ↔
        IsInternalNaturalMultiplication Z.1 omega zero left right result := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hZeroOmega : Z.1.mem zero omega := heq ▸ heOmega
  have hStep (i a : Z.1.Carrier) (_hi : Z.1.mem i omega) (ha : Z.1.mem a omega) :
      ∃! b : Z.1.Carrier, Z.1.mem b omega ∧ internalNaturalMultiplicationStepFormula.Realize
        (Sum.elim ![omega, zero, left] ![i, a, b]) := by
    obtain ⟨b, hb, hUnique⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero ha hLeft
    refine ⟨b, ⟨hb.2.2.1,
      (internalNaturalMultiplicationStepFormula_realizes Z.1 omega zero left i a b).mpr hb⟩, ?_⟩
    intro c hc
    exact hUnique c
      ((internalNaturalMultiplicationStepFormula_realizes Z.1 omega zero left i a c).mp hc.2)
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalOmegaRecursion_graphExists Z hOmega hZero
    hZeroOmega internalNaturalMultiplicationStepFormula ![omega, zero, left] hStep
  refine ⟨graph, hGraph, fun right result => ⟨?_, ?_⟩⟩
  · intro hLookup
    obtain ⟨hRight, hLast⟩ := (hValue right result).mp hLookup
    exact ⟨hLeft, hRight, hGraph.1.2 right result hLookup, hLast⟩
  · intro hMul
    exact (hValue right result).mpr ⟨hMul.2.1, hMul.2.2.2⟩

/-- Each pair of model naturals has a unique product. -/
theorem zfcModel_internalNaturalMultiplication_existsUnique (Z : ZFCModel)
    {omega zero left right : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeft : Z.1.mem left omega) (hRight : Z.1.mem right omega) :
    ∃! result, IsInternalNaturalMultiplication Z.1 omega zero left right result := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfcModel_internalNaturalMultiplication_graphExists Z hOmega hZero hLeft
  obtain ⟨a, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 right hRight
  have ha : InternalFunctionValue Z.1 graph right a := ⟨entry, hEntry, hPair⟩
  refine ⟨a, (hValue right a).mp ha, ?_⟩
  intro b hb
  exact graphValue_unique Z.1 hGraph.1.1 ((hValue right b).mpr hb) ha

/-- Multiplication by the represented zero on the right has value zero. -/
theorem zfcModel_internalNaturalMultiplication_zero_iff (Z : ZFCModel)
    {omega zero left result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeft : Z.1.mem left omega) :
    IsInternalNaturalMultiplication Z.1 omega zero left zero result ↔ result = zero := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfcModel_internalNaturalMultiplication_graphExists Z hOmega hZero hLeft
  constructor
  · intro hMul
    exact graphValue_unique Z.1 hGraph.1.1 ((hValue zero result).mpr hMul) hGraph.2.1
  · intro hEq
    subst result
    exact (hValue zero zero).mp hGraph.2.1

/-- At a successor right factor the product increases by the left factor. -/
theorem zfcModel_internalNaturalMultiplication_successor_iff (Z : ZFCModel)
    {omega zero left right rightSucc result next : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hMul : IsInternalNaturalMultiplication Z.1 omega zero left right result)
    (hRightSucc : Z.1.IsSuccessor right rightSucc) :
    IsInternalNaturalMultiplication Z.1 omega zero left rightSucc next ↔
      IsInternalNaturalAddition Z.1 omega zero result left next := by
  obtain ⟨graph, hGraph, hValue⟩ :=
    zfcModel_internalNaturalMultiplication_graphExists Z hOmega hZero hMul.1
  have hStep (b : Z.1.Carrier)
      (hb : IsInternalNaturalMultiplication Z.1 omega zero left rightSucc b) :
      IsInternalNaturalAddition Z.1 omega zero result left b :=
    (internalNaturalMultiplicationStepFormula_realizes Z.1 omega zero left right result b).mp
      (hGraph.2.2 right rightSucc result b hMul.2.1 hRightSucc
        ((hValue right result).mpr hMul) ((hValue rightSucc b).mpr hb))
  refine ⟨hStep next, ?_⟩
  intro hNext
  obtain ⟨s, hs, hsOmega⟩ := hOmega.1.2 right hMul.2.1
  have hEq : s = rightSucc := Z.2.extensionality s rightSucc fun x =>
    (hs x).trans (hRightSucc x).symm
  have hRightSuccOmega : Z.1.mem rightSucc omega := hEq ▸ hsOmega
  obtain ⟨b, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 rightSucc hRightSuccOmega
  have hb := (hValue rightSucc b).mp ⟨entry, hEntry, hPair⟩
  obtain ⟨c, _, hUnique⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hMul.2.2.1 hMul.1
  have hbEq : b = next := (hUnique b (hStep b hb)).trans (hUnique next hNext).symm
  exact hbEq ▸ hb

end Papers.DixmierSpectra260926319v2.Certificate
