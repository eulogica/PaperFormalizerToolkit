module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalNaturalAddition
import Mathlib.Tactic.FinCases

/-!
# Triangular numbers on a model's internal omega

The initial value is zero. At an index the step adds its successor to the
current value, using the represented addition relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion

/-- The triangular step adds the successor of its index to the current value. -/
@[no_expose] noncomputable def internalNaturalTriangularStepFormula :
    MembershipLanguage.Formula (Fin 2 ⊕ Fin 3) :=
  exOne fun liftIndex j =>
    recursionPrefixSuccessorAt (liftIndex (Sum.inr 0)) j ⊓
      internalNaturalAdditionFormula (liftIndex (Sum.inl 0)) (liftIndex (Sum.inl 1))
        (liftIndex (Sum.inr 1)) j (liftIndex (Sum.inr 2))

theorem internalNaturalTriangularStepFormula_realizes (M : MembershipModel)
    (omega zero i a b : M.Carrier) :
    internalNaturalTriangularStepFormula.Realize (Sum.elim ![omega, zero] ![i, a, b]) ↔
      ∃ j : M.Carrier, M.IsSuccessor i j ∧ IsInternalNaturalAddition M omega zero a j b := by
  simp only [internalNaturalTriangularStepFormula, realize_exOne M, Formula.realize_inf,
    recursionPrefixSuccessorAt_realizes M, internalNaturalAdditionFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr] <;> rfl

/-- The last value of the triangular recursion prefix at a model natural. -/
def IsInternalNaturalTriangular (M : MembershipModel) (omega zero i result : M.Carrier) : Prop :=
  M.mem i omega ∧ M.mem result omega ∧
    IsInternalFiniteRecursionPrefixValue M internalNaturalTriangularStepFormula ![omega, zero]
      omega zero zero i result

/-- The membership-language formula for the bounded triangular value relation. -/
@[no_expose] noncomputable def internalNaturalTriangularFormula {α : Type*}
    (omega zero i result : α) : MembershipLanguage.Formula α :=
  memAt i omega ⊓ (memAt result omega ⊓
    recursionPrefixValueAt internalNaturalTriangularStepFormula ![omega, zero]
      omega zero zero i result)

theorem internalNaturalTriangularFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega zero i result : α) :
    (internalNaturalTriangularFormula omega zero i result).Realize v ↔
      IsInternalNaturalTriangular M (v omega) (v zero) (v i) (v result) := by
  have hParams : v ∘ (![omega, zero] : Fin 2 → α) = ![v omega, v zero] := by
    funext k
    fin_cases k <;> rfl
  simp only [internalNaturalTriangularFormula, IsInternalNaturalTriangular, Formula.realize_inf,
    realize_memAt M, recursionPrefixValueAt_realizes M, hParams]

/-- The model contains the graph of the triangular recursion with the exact value relation. -/
theorem zfcModel_internalNaturalTriangular_graphExists (Z : ZFCModel)
    {omega zero : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    ∃ graph : Z.1.Carrier,
      IsInternalOmegaRecursionGraph Z.1 internalNaturalTriangularStepFormula ![omega, zero]
        omega omega zero zero graph ∧
      ∀ i result : Z.1.Carrier, InternalFunctionValue Z.1 graph i result ↔
        IsInternalNaturalTriangular Z.1 omega zero i result := by
  obtain ⟨e, he, heOmega⟩ := hOmega.1.1
  have heq : e = zero := Z.2.extensionality e zero fun x =>
    ⟨fun hx => (he x hx).elim, fun hx => (hZero x hx).elim⟩
  have hZeroOmega : Z.1.mem zero omega := heq ▸ heOmega
  have hStep (i a : Z.1.Carrier) (hi : Z.1.mem i omega) (ha : Z.1.mem a omega) :
      ∃! b : Z.1.Carrier, Z.1.mem b omega ∧ internalNaturalTriangularStepFormula.Realize
        (Sum.elim ![omega, zero] ![i, a, b]) := by
    obtain ⟨j, hj, hjOmega⟩ := hOmega.1.2 i hi
    obtain ⟨b, hb, hUnique⟩ := zfcModel_internalNaturalAddition_existsUnique Z hOmega hZero ha hjOmega
    refine ⟨b, ⟨hb.2.2.1,
      (internalNaturalTriangularStepFormula_realizes Z.1 omega zero i a b).mpr ⟨j, hj, hb⟩⟩, ?_⟩
    intro c hc
    obtain ⟨j', hj', hAdd⟩ :=
      (internalNaturalTriangularStepFormula_realizes Z.1 omega zero i a c).mp hc.2
    have hjEq : j' = j := Z.2.extensionality j' j fun x => (hj' x).trans (hj x).symm
    subst j'
    exact hUnique c hAdd
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalOmegaRecursion_graphExists Z
    hOmega hZero hZeroOmega internalNaturalTriangularStepFormula ![omega, zero] hStep
  refine ⟨graph, hGraph, fun i result => ⟨?_, ?_⟩⟩
  · intro hLookup
    obtain ⟨hi, hLast⟩ := (hValue i result).mp hLookup
    exact ⟨hi, hGraph.1.2 i result hLookup, hLast⟩
  · intro hTri
    exact (hValue i result).mpr ⟨hTri.1, hTri.2.2⟩

/-- Each model natural has a unique represented triangular value. -/
theorem zfcModel_internalNaturalTriangular_existsUnique (Z : ZFCModel)
    {omega zero i : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hi : Z.1.mem i omega) :
    ∃! result, IsInternalNaturalTriangular Z.1 omega zero i result := by
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalNaturalTriangular_graphExists Z hOmega hZero
  obtain ⟨a, entry, hEntry, hPair⟩ := hGraph.1.1.2.1 i hi
  have ha : InternalFunctionValue Z.1 graph i a := ⟨entry, hEntry, hPair⟩
  refine ⟨a, (hValue i a).mp ha, ?_⟩
  intro b hb
  exact graphValue_unique Z.1 hGraph.1.1 ((hValue i b).mpr hb) ha

/-- The triangular value at the represented zero is zero. -/
theorem zfcModel_internalNaturalTriangular_zero_iff (Z : ZFCModel)
    {omega zero result : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) :
    IsInternalNaturalTriangular Z.1 omega zero zero result ↔ result = zero := by
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalNaturalTriangular_graphExists Z hOmega hZero
  constructor
  · intro hTri
    exact graphValue_unique Z.1 hGraph.1.1 ((hValue zero result).mpr hTri) hGraph.2.1
  · intro hEq
    subst result
    exact (hValue zero zero).mp hGraph.2.1

/-- At a successor index, the triangular value adds that index to the previous value. -/
theorem zfcModel_internalNaturalTriangular_step (Z : ZFCModel)
    {omega zero i j a b : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hIndex : Z.1.IsSuccessor i j)
    (ha : IsInternalNaturalTriangular Z.1 omega zero i a)
    (hb : IsInternalNaturalTriangular Z.1 omega zero j b) :
    IsInternalNaturalAddition Z.1 omega zero a j b := by
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_internalNaturalTriangular_graphExists Z hOmega hZero
  have hStep := hGraph.2.2 i j a b ha.1 hIndex ((hValue i a).mpr ha) ((hValue j b).mpr hb)
  obtain ⟨j', hj', hAdd⟩ :=
    (internalNaturalTriangularStepFormula_realizes Z.1 omega zero i a b).mp hStep
  have hEq : j' = j := Z.2.extensionality j' j fun x => (hj' x).trans (hIndex x).symm
  exact hEq ▸ hAdd

/-- If c is the current triangular value plus its index, the next triangular
value is the successor of c. -/
theorem zfcModel_internalNaturalTriangular_successor (Z : ZFCModel)
    {omega zero i j a b c : Z.1.Carrier} (hOmega : IsInternalOmega Z.1 omega)
    (hZero : Z.1.IsEmptySet zero) (hIndex : Z.1.IsSuccessor i j)
    (ha : IsInternalNaturalTriangular Z.1 omega zero i a)
    (hb : IsInternalNaturalTriangular Z.1 omega zero j b)
    (hc : IsInternalNaturalAddition Z.1 omega zero a i c) : Z.1.IsSuccessor c b :=
  (zfcModel_internalNaturalAddition_successor_iff Z hOmega hZero hc hIndex).mp
    (zfcModel_internalNaturalTriangular_step Z hOmega hZero hIndex ha hb)

end Papers.DixmierSpectra260926319v2.Certificate
