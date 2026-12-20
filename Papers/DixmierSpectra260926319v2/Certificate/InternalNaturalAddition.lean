module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalOmegaRecursionGraph

/-!
# Addition on a model's internal natural numbers

The left summand is the initial value. Each recursion step takes the
successor of its previous value. A prefix ending at the right summand
therefore determines the sum.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- The addition step ignores the index and takes the successor of the current value. -/
@[no_expose] noncomputable def internalNaturalAdditionStepFormula :
    MembershipLanguage.Formula (Fin 0 ⊕ Fin 3) :=
  recursionPrefixSuccessorAt (Sum.inr 1) (Sum.inr 2)

theorem internalNaturalAdditionStepFormula_realizes (M : MembershipModel)
    (i a b : M.Carrier) :
    internalNaturalAdditionStepFormula.Realize (Sum.elim Fin.elim0 ![i, a, b]) ↔
      M.IsSuccessor a b :=
  recursionPrefixSuccessorAt_realizes M (Sum.elim Fin.elim0 ![i, a, b]) (Sum.inr 1) (Sum.inr 2)

/-- The bounded addition relation on the model's omega. -/
def IsInternalNaturalAddition (M : MembershipModel) (omega zero left right result : M.Carrier) :
    Prop :=
  M.mem left omega ∧ M.mem right omega ∧ M.mem result omega ∧
    IsInternalFiniteRecursionPrefixValue M internalNaturalAdditionStepFormula Fin.elim0
      omega zero left right result

/-- The membership-language formula for addition with designated omega and zero. -/
@[no_expose] noncomputable def internalNaturalAdditionFormula {α : Type*}
    (omega zero left right result : α) : MembershipLanguage.Formula α :=
  memAt left omega ⊓ (memAt right omega ⊓ (memAt result omega ⊓
    recursionPrefixValueAt internalNaturalAdditionStepFormula Fin.elim0
      omega zero left right result))

theorem internalNaturalAdditionFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero left right result : α) :
    (internalNaturalAdditionFormula omega zero left right result).Realize v ↔
      IsInternalNaturalAddition M (v omega) (v zero) (v left) (v right) (v result) := by
  have hParams : v ∘ (Fin.elim0 : Fin 0 → α) = (Fin.elim0 : Fin 0 → M.Carrier) := by
    funext i
    exact Fin.elim0 i
  simp only [internalNaturalAdditionFormula, IsInternalNaturalAddition, Formula.realize_inf,
    realize_memAt M, recursionPrefixValueAt_realizes M, hParams]

private theorem naturalAddition_successor_unique (Z : ZFCModel) {a b c : Z.1.Carrier}
    (hb : Z.1.IsSuccessor a b) (hc : Z.1.IsSuccessor a c) : b = c :=
  Z.2.extensionality b c fun x => (hb x).trans (hc x).symm

private theorem naturalAddition_stepTotal (Z : ZFCModel) {omega : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega)
    (i a : Z.1.Carrier) (_hi : Z.1.mem i omega) (ha : Z.1.mem a omega) :
    ∃ b : Z.1.Carrier, Z.1.mem b omega ∧
      internalNaturalAdditionStepFormula.Realize (Sum.elim Fin.elim0 ![i, a, b]) := by
  obtain ⟨b, hb, hbOmega⟩ := hOmega.1.2 a ha
  exact ⟨b, hbOmega, (internalNaturalAdditionStepFormula_realizes Z.1 i a b).mpr hb⟩

private theorem naturalAddition_stepUnique (Z : ZFCModel) {omega : Z.1.Carrier}
    (i a b c : Z.1.Carrier) (_hi : Z.1.mem i omega) (_ha : Z.1.mem a omega)
    (_hb : Z.1.mem b omega) (_hc : Z.1.mem c omega)
    (hB : internalNaturalAdditionStepFormula.Realize (Sum.elim Fin.elim0 ![i, a, b]))
    (hC : internalNaturalAdditionStepFormula.Realize (Sum.elim Fin.elim0 ![i, a, c])) : b = c :=
  naturalAddition_successor_unique Z
    ((internalNaturalAdditionStepFormula_realizes Z.1 i a b).mp hB)
    ((internalNaturalAdditionStepFormula_realizes Z.1 i a c).mp hC)

/-- Addition is total and single-valued on the represented model naturals. -/
theorem zfcModel_internalNaturalAddition_existsUnique (Z : ZFCModel)
    {omega zero left right : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeft : Z.1.mem left omega) (hRight : Z.1.mem right omega) :
    ∃! result, IsInternalNaturalAddition Z.1 omega zero left right result := by
  obtain ⟨s, hs, _⟩ := hOmega.1.2 right hRight
  obtain ⟨g, hPrefix⟩ := zfcModel_internalFiniteRecursion_prefixExists Z hOmega hZero hLeft
    internalNaturalAdditionStepFormula Fin.elim0 (naturalAddition_stepTotal Z hOmega) hRight hs
  have hGraph := hPrefix.2.1
  obtain ⟨result, entry, hEntry, hPair⟩ := hGraph.1.2.1 right ((hs right).mpr (Or.inr rfl))
  have hResult : InternalFunctionValue Z.1 g right result := ⟨entry, hEntry, hPair⟩
  refine ⟨result, ⟨hLeft, hRight, hGraph.2 right result hResult, s, g, hPrefix, hResult⟩, ?_⟩
  rintro other ⟨_, _, _, t, g', hOther, hOtherValue⟩
  exact zfcModel_internalFiniteRecursion_prefix_agree Z hOmega hZero
    internalNaturalAdditionStepFormula Fin.elim0 (naturalAddition_stepUnique Z)
    hRight hRight hOther hPrefix right other result hOtherValue hResult

/-- Adding the represented zero on the right returns the left summand. -/
theorem zfcModel_internalNaturalAddition_zero_iff (Z : ZFCModel)
    {omega zero left result : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hLeft : Z.1.mem left omega) :
    IsInternalNaturalAddition Z.1 omega zero left zero result ↔ result = left := by
  have hForward (r : Z.1.Carrier) (hAdd : IsInternalNaturalAddition Z.1 omega zero left zero r) :
      r = left := by
    obtain ⟨_, _, _, s, g, hPrefix, hValue⟩ := hAdd
    exact graphValue_unique Z.1 hPrefix.2.1.1 hValue hPrefix.2.2.1
  refine ⟨hForward result, ?_⟩
  intro hEq
  subst result
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hZeroOmega : Z.1.mem zero omega := heq ▸ heOmega
  obtain ⟨r, hr, _⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hLeft hZeroOmega
  exact (hForward r hr) ▸ hr

/-- Advancing the right summand by one advances the result by one. -/
theorem zfcModel_internalNaturalAddition_successor_iff (Z : ZFCModel)
    {omega zero left right rightSucc result next : Z.1.Carrier}
    (hOmega : IsInternalOmega Z.1 omega) (hZero : Z.1.IsEmptySet zero)
    (hAdd : IsInternalNaturalAddition Z.1 omega zero left right result)
    (hRightSucc : Z.1.IsSuccessor right rightSucc) :
    IsInternalNaturalAddition Z.1 omega zero left rightSucc next ↔ Z.1.IsSuccessor result next := by
  have hForward (r : Z.1.Carrier)
      (hNext : IsInternalNaturalAddition Z.1 omega zero left rightSucc r) :
      Z.1.IsSuccessor result r := by
    obtain ⟨_, hRight, _, s, g, hPrefix, hValue⟩ := hAdd
    obtain ⟨_, hRightSuccOmega, _, t, g', hNextPrefix, hNextValue⟩ := hNext
    obtain ⟨j, a, b, hj, ha, hb, hStep⟩ :=
      hNextPrefix.2.2.2 right ((hRightSucc right).mpr (Or.inr rfl))
    have hjEq : j = rightSucc := naturalAddition_successor_unique Z hj hRightSucc
    subst j
    have haEq : a = result := zfcModel_internalFiniteRecursion_prefix_agree Z hOmega hZero
      internalNaturalAdditionStepFormula Fin.elim0 (naturalAddition_stepUnique Z)
      hRightSuccOmega hRight hNextPrefix hPrefix right a result ha hValue
    have hbEq : b = r := graphValue_unique Z.1 hNextPrefix.2.1.1 hb hNextValue
    subst a
    subst b
    exact (internalNaturalAdditionStepFormula_realizes Z.1 right result r).mp hStep
  refine ⟨hForward next, ?_⟩
  intro hNext
  obtain ⟨s, hs, hsOmega⟩ := hOmega.1.2 right hAdd.2.1
  have hRightSuccOmega : Z.1.mem rightSucc omega :=
    (naturalAddition_successor_unique Z hs hRightSucc) ▸ hsOmega
  obtain ⟨r, hr, _⟩ :=
    zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero hAdd.1 hRightSuccOmega
  have hrEq : r = next := naturalAddition_successor_unique Z (hForward r hr) hNext
  exact hrEq ▸ hr

end Papers.DixmierSpectra260926319v2.Certificate
