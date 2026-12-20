module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEvaluationCylinders
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# Indexing evaluation cylinders inside the model

An enumeration of pairs of model naturals combines an enumeration of
the evaluation coordinates with an enumeration of the scalar opens.
Replacement collects the corresponding cylinders as the range of
one represented sequence on the model's omega.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_injective)

/-- A represented function on omega with range the model's ordered pairs of naturals. -/
def IsInternalNaturalPairEnumeration (M : MembershipModel) (omega graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M omega graph ∧ ∀ p : M.Carrier,
    (∃ k : M.Carrier, M.mem k omega ∧ InternalFunctionValue M graph k p) ↔
      ∃ i j : M.Carrier, M.mem i omega ∧ M.mem j omega ∧ M.IsKuratowskiPair i j p

/-- The value of the combined enumeration at one represented natural index. -/
def IsInternalIndexedEvaluationCylinder (M : MembershipModel)
    (states pairs coordinates scalarOpens index cylinder : M.Carrier) : Prop :=
  ∃ p i j : M.Carrier, InternalFunctionValue M pairs index p ∧ M.IsKuratowskiPair i j p ∧
    ∃ coordinate scalarOpen : M.Carrier,
      InternalFunctionValue M coordinates i coordinate ∧
      InternalFunctionValue M scalarOpens j scalarOpen ∧
      IsInternalEvaluationCylinder M states coordinate scalarOpen cylinder

private noncomputable def cylinderAtIndicesFormula {α : Type*}
    (states coordinates scalarOpens i j cylinder : α) : MembershipLanguage.Formula α :=
  exOne fun u coordinate => exOne fun v scalarOpen =>
    valueAt (v (u coordinates)) (v (u i)) (v coordinate) ⊓
    (valueAt (v (u scalarOpens)) (v (u j)) scalarOpen ⊓
      internalEvaluationCylinderFormula (v (u states)) (v coordinate) scalarOpen (v (u cylinder)))

private theorem cylinderAtIndicesFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states coordinates scalarOpens i j cylinder : α) :
    (cylinderAtIndicesFormula states coordinates scalarOpens i j cylinder).Realize v ↔
      ∃ coordinate scalarOpen : M.Carrier,
        InternalFunctionValue M (v coordinates) (v i) coordinate ∧
        InternalFunctionValue M (v scalarOpens) (v j) scalarOpen ∧
        IsInternalEvaluationCylinder M (v states) coordinate scalarOpen (v cylinder) := by
  simp only [cylinderAtIndicesFormula, realize_exOne M, Formula.realize_inf, realize_valueAt M,
    internalEvaluationCylinderFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

private noncomputable def indexedCylinderFormula {α : Type*}
    (states pairs coordinates scalarOpens index cylinder : α) : MembershipLanguage.Formula α :=
  exOne fun u p => exOne fun v i => exOne fun w j =>
    valueAt (w (v (u pairs))) (w (v (u index))) (w (v p)) ⊓
    (pairAt (w i) j (w (v p)) ⊓
      cylinderAtIndicesFormula (w (v (u states))) (w (v (u coordinates))) (w (v (u scalarOpens)))
        (w i) j (w (v (u cylinder))))

private theorem indexedCylinderFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states pairs coordinates scalarOpens index cylinder : α) :
    (indexedCylinderFormula states pairs coordinates scalarOpens index cylinder).Realize v ↔
      IsInternalIndexedEvaluationCylinder M (v states) (v pairs) (v coordinates) (v scalarOpens)
        (v index) (v cylinder) := by
  simp only [indexedCylinderFormula, IsInternalIndexedEvaluationCylinder, realize_exOne M,
    Formula.realize_inf, realize_valueAt M, realize_pairAt M, cylinderAtIndicesFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- From represented pair, coordinate and scalar-open enumerations, construct an internal
enumeration onto the represented evaluation cylinder family. -/
theorem zfcModel_internalEvaluationCylinderEnumeration (Z : ZFCModel)
    {omega states coordinates scalarOpens cylinders pairs coordEnum openEnum : Z.1.Carrier}
    (hPairs : IsInternalNaturalPairEnumeration Z.1 omega pairs)
    (hCoords : IsInternalBasisEnumeration Z.1 omega coordinates coordEnum)
    (hScalar : IsInternalBasisEnumeration Z.1 omega scalarOpens openEnum)
    (hFamily : IsInternalEvaluationCylinderFamily Z.1 states coordinates scalarOpens cylinders) :
    ∃ enumeration, IsInternalBasisEnumeration Z.1 omega cylinders enumeration ∧
      ∀ i c, InternalFunctionValue Z.1 enumeration i c ↔ Z.1.mem i omega ∧
        IsInternalIndexedEvaluationCylinder Z.1 states pairs coordEnum openEnum i c := by
  let formula : MembershipLanguage.Formula (Fin 6) := indexedCylinderFormula 0 1 2 3 4 5
  let params : Fin 4 → Z.1.Carrier := ![states, pairs, coordEnum, openEnum]
  have hRealizes (i c : Z.1.Carrier) :
      formula.Realize (Fin.snoc (Fin.snoc params i) c) ↔
        IsInternalIndexedEvaluationCylinder Z.1 states pairs coordEnum openEnum i c :=
    indexedCylinderFormula_realizes Z.1 (Fin.snoc (Fin.snoc params i) c) 0 1 2 3 4 5
  have hTotal (k : Z.1.Carrier) (hk : Z.1.mem k omega) :
      ∃! c, IsInternalIndexedEvaluationCylinder Z.1 states pairs coordEnum openEnum k c := by
    obtain ⟨p, entry, hpEntry, hpPair⟩ := hPairs.1.2.1 k hk
    have hp : InternalFunctionValue Z.1 pairs k p := ⟨entry, hpEntry, hpPair⟩
    obtain ⟨i, j, hi, hj, hTag⟩ := (hPairs.2 p).mp ⟨k, hk, hp⟩
    obtain ⟨coordinate, pCoord, hpCoord, hCoordPair⟩ := hCoords.1.2.1 i hi
    obtain ⟨scalarOpen, pScalar, hpScalar, hScalarPair⟩ := hScalar.1.2.1 j hj
    have hCoordinate : InternalFunctionValue Z.1 coordEnum i coordinate :=
      ⟨pCoord, hpCoord, hCoordPair⟩
    have hScalarOpen : InternalFunctionValue Z.1 openEnum j scalarOpen :=
      ⟨pScalar, hpScalar, hScalarPair⟩
    obtain ⟨c, hc⟩ := zfcModel_internalEvaluationCylinder Z states coordinate scalarOpen
    refine ⟨c, ⟨p, i, j, hp, hTag, coordinate, scalarOpen, hCoordinate, hScalarOpen, hc⟩, ?_⟩
    rintro d ⟨p', i', j', hp', hTag', coordinate', scalarOpen', hCoordinate', hScalarOpen', hd⟩
    have hP : p' = p := graphValue_unique Z.1 hPairs.1 hp' hp
    subst p'
    obtain ⟨hI, hJ⟩ := zfcModel_kuratowskiPair_injective Z hTag' hTag
    subst i'
    subst j'
    have hC : coordinate' = coordinate := graphValue_unique Z.1 hCoords.1 hCoordinate' hCoordinate
    have hU : scalarOpen' = scalarOpen := graphValue_unique Z.1 hScalar.1 hScalarOpen' hScalarOpen
    subst coordinate'
    subst scalarOpen'
    exact Z.2.extensionality d c fun y => (hd y).trans (hc y).symm
  obtain ⟨graph, hGraph, hValue⟩ := zfcModel_graphOfRealizedFunction Z omega formula params
    (IsInternalIndexedEvaluationCylinder Z.1 states pairs coordEnum openEnum) hRealizes hTotal
  refine ⟨graph, ⟨hGraph, fun c => ?_⟩, hValue⟩
  constructor
  · intro hc
    obtain ⟨coordinate, hCoord, scalarOpen, hOpen, hCylinder⟩ := (hFamily c).mp hc
    obtain ⟨i, hi, hCoordinate⟩ := (hCoords.2 coordinate).mp hCoord
    obtain ⟨j, hj, hScalarOpen⟩ := (hScalar.2 scalarOpen).mp hOpen
    obtain ⟨p, hTag⟩ := zfcModel_kuratowskiPair_exists Z i j
    obtain ⟨k, hk, hp⟩ := (hPairs.2 p).mpr ⟨i, j, hi, hj, hTag⟩
    exact ⟨k, hk, (hValue k c).mpr ⟨hk, p, i, j, hp, hTag,
      coordinate, scalarOpen, hCoordinate, hScalarOpen, hCylinder⟩⟩
  · rintro ⟨k, hk, hkc⟩
    obtain ⟨_, p, i, j, hp, hTag, coordinate, scalarOpen, hCoordinate, hScalarOpen, hCylinder⟩ :=
      (hValue k c).mp hkc
    obtain ⟨i', j', hi', hj', hTag'⟩ := (hPairs.2 p).mp ⟨k, hk, hp⟩
    obtain ⟨hI, hJ⟩ := zfcModel_kuratowskiPair_injective Z hTag' hTag
    have hi : Z.1.mem i omega := hI ▸ hi'
    have hj : Z.1.mem j omega := hJ ▸ hj'
    exact (hFamily c).mpr ⟨coordinate, (hCoords.2 coordinate).mpr ⟨i, hi, hCoordinate⟩,
      scalarOpen, (hScalar.2 scalarOpen).mpr ⟨j, hj, hScalarOpen⟩, hCylinder⟩

end Papers.DixmierSpectra260926319v2.Certificate
