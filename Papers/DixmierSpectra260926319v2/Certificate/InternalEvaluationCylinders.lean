module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientPresentationSyntax

/-!
# Evaluation cylinders in a semantic ZFC model

A represented set of state graphs carries evaluation cylinders indexed by
represented coordinates and scalar open sets. Separation forms each cylinder
and collects the entire represented family inside the power set of the
state carrier. This gives the generators for the internal pointwise
topology construction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The inverse image of a scalar set under evaluation at one coordinate. -/
def IsInternalEvaluationCylinder (M : MembershipModel)
    (states coordinate scalarOpen cylinder : M.Carrier) : Prop :=
  ∀ state : M.Carrier, M.mem state cylinder ↔ M.mem state states ∧
    ∃ z : M.Carrier, M.mem z scalarOpen ∧ InternalFunctionValue M state coordinate z

/-- The family of all cylinders determined by the supplied coordinates and opens. -/
def IsInternalEvaluationCylinderFamily (M : MembershipModel)
    (states coordinates scalarOpens cylinders : M.Carrier) : Prop :=
  ∀ cylinder : M.Carrier, M.mem cylinder cylinders ↔
    ∃ coordinate : M.Carrier, M.mem coordinate coordinates ∧
      ∃ scalarOpen : M.Carrier, M.mem scalarOpen scalarOpens ∧
        IsInternalEvaluationCylinder M states coordinate scalarOpen cylinder

private noncomputable def valueInFormula {α : Type*}
    (state coordinate scalarOpen : α) : MembershipLanguage.Formula α :=
  exOne fun i z => memAt z (i scalarOpen) ⊓ valueAt (i state) (i coordinate) z

private theorem valueInFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (state coordinate scalarOpen : α) :
    (valueInFormula state coordinate scalarOpen).Realize v ↔
      ∃ z : M.Carrier, M.mem z (v scalarOpen) ∧ InternalFunctionValue M (v state) (v coordinate) z := by
  simp only [valueInFormula, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalEvaluationCylinderFormula {α : Type*}
    (states coordinate scalarOpen cylinder : α) : MembershipLanguage.Formula α :=
  allOne fun i state => (memAt state (i cylinder)).iff
    (memAt state (i states) ⊓ valueInFormula state (i coordinate) (i scalarOpen))

theorem internalEvaluationCylinderFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states coordinate scalarOpen cylinder : α) :
    (internalEvaluationCylinderFormula states coordinate scalarOpen cylinder).Realize v ↔
      IsInternalEvaluationCylinder M (v states) (v coordinate) (v scalarOpen) (v cylinder) := by
  simp only [internalEvaluationCylinderFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, valueInFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalEvaluationCylinder]

private noncomputable def cylinderMemberFormula {α : Type*}
    (states coordinates scalarOpens cylinder : α) : MembershipLanguage.Formula α :=
  exOne fun i coordinate => memAt coordinate (i coordinates) ⊓
    exOne fun j scalarOpen => memAt scalarOpen (j (i scalarOpens)) ⊓
      internalEvaluationCylinderFormula (j (i states)) (j coordinate) scalarOpen (j (i cylinder))

private theorem cylinderMemberFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states coordinates scalarOpens cylinder : α) :
    (cylinderMemberFormula states coordinates scalarOpens cylinder).Realize v ↔
      ∃ coordinate : M.Carrier, M.mem coordinate (v coordinates) ∧
        ∃ scalarOpen : M.Carrier, M.mem scalarOpen (v scalarOpens) ∧
          IsInternalEvaluationCylinder M (v states) coordinate scalarOpen (v cylinder) := by
  simp only [cylinderMemberFormula, realize_exOne M, Formula.realize_inf, realize_memAt M,
    internalEvaluationCylinderFormula_realizes M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalEvaluationCylinderFamilyFormula {α : Type*}
    (states coordinates scalarOpens cylinders : α) : MembershipLanguage.Formula α :=
  allOne fun i cylinder => (memAt cylinder (i cylinders)).iff
    (cylinderMemberFormula (i states) (i coordinates) (i scalarOpens) cylinder)

theorem internalEvaluationCylinderFamilyFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (states coordinates scalarOpens cylinders : α) :
    (internalEvaluationCylinderFamilyFormula states coordinates scalarOpens cylinders).Realize v ↔
      IsInternalEvaluationCylinderFamily M (v states) (v coordinates) (v scalarOpens)
        (v cylinders) := by
  simp only [internalEvaluationCylinderFamilyFormula, realize_allOne M, Formula.realize_iff,
    realize_memAt M, cylinderMemberFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalEvaluationCylinderFamily]

theorem zfcModel_internalEvaluationCylinder (Z : ZFCModel)
    (states coordinate scalarOpen : Z.1.Carrier) :
    ∃ cylinder, IsInternalEvaluationCylinder Z.1 states coordinate scalarOpen cylinder := by
  let formula : MembershipLanguage.Formula (Fin 3) := valueInFormula 2 0 1
  obtain ⟨cylinder, hCylinder⟩ :=
    zfcModel_separateMembershipFormula Z formula ![coordinate, scalarOpen] states
  refine ⟨cylinder, fun state => ?_⟩
  have hValue : formula.Realize (Fin.snoc ![coordinate, scalarOpen] state) ↔
      ∃ z : Z.1.Carrier, Z.1.mem z scalarOpen ∧ InternalFunctionValue Z.1 state coordinate z :=
    valueInFormula_realizes Z.1 (Fin.snoc ![coordinate, scalarOpen] state) 2 0 1
  exact (hCylinder state).trans (and_congr Iff.rfl hValue)

theorem zfcModel_internalEvaluationCylinderFamily (Z : ZFCModel)
    (states coordinates scalarOpens : Z.1.Carrier) :
    ∃ cylinders, IsInternalEvaluationCylinderFamily Z.1 states coordinates scalarOpens cylinders := by
  let formula : MembershipLanguage.Formula (Fin 4) := cylinderMemberFormula 0 1 2 3
  obtain ⟨p, hp⟩ := Z.2.power_set states
  obtain ⟨cylinders, hCylinders⟩ :=
    zfcModel_separateMembershipFormula Z formula ![states, coordinates, scalarOpens] p
  refine ⟨cylinders, fun cylinder => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![states, coordinates, scalarOpens] cylinder) ↔
      ∃ coordinate : Z.1.Carrier, Z.1.mem coordinate coordinates ∧
        ∃ scalarOpen : Z.1.Carrier, Z.1.mem scalarOpen scalarOpens ∧
          IsInternalEvaluationCylinder Z.1 states coordinate scalarOpen cylinder :=
    cylinderMemberFormula_realizes Z.1 (Fin.snoc ![states, coordinates, scalarOpens] cylinder) 0 1 2 3
  constructor
  · intro h
    exact hTruth.mp ((hCylinders cylinder).mp h).2
  · rintro ⟨coordinate, hCoordinate, scalarOpen, hOpen, hCylinder⟩
    exact (hCylinders cylinder).mpr
      ⟨(hp cylinder).mpr (fun state h => ((hCylinder state).mp h).1),
        hTruth.mpr ⟨coordinate, hCoordinate, scalarOpen, hOpen, hCylinder⟩⟩

end Papers.DixmierSpectra260926319v2.Certificate
