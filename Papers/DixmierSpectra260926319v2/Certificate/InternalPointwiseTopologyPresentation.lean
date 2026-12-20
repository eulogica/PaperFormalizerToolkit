module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalEvaluationCylinders
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteCylinderTopology
public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelQuotientPresentationSyntax

/-!
# The represented pointwise topology and its quotient presentation

The membership-language formula binds the cylinder family and its
finite-intersection basis. Its free inputs are the represented state
carrier, the evaluation coordinates, the scalar open sets, and the
model's natural-number set.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

/-- The opens obtained from represented finite intersections of evaluation cylinders. -/
def IsInternalPointwiseTopologyPresentation (M : MembershipModel)
    (omega states coordinates scalarOpens opens : M.Carrier) : Prop :=
  ∃ cylinders basis : M.Carrier,
    IsInternalEvaluationCylinderFamily M states coordinates scalarOpens cylinders ∧
    IsInternalFiniteCylinderBasis M omega states cylinders basis ∧
    IsInternalOpensFromBasis M states basis opens

private noncomputable def finiteBasisAt {α : Type*} (omega x cylinders basis : α) :
    MembershipLanguage.Formula α :=
  allOne fun i b => (memAt b (i basis)).iff
    (internalFiniteCylinderBasisMemberFormula (i omega) (i x) (i cylinders) b)

private theorem realize_finiteBasisAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (omega x cylinders basis : α) :
    (finiteBasisAt omega x cylinders basis).Realize v ↔
      IsInternalFiniteCylinderBasis M (v omega) (v x) (v cylinders) (v basis) := by
  simp only [finiteBasisAt, realize_allOne M, Formula.realize_iff, realize_memAt M,
    internalFiniteCylinderBasisMemberFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalFiniteCylinderBasis]

private noncomputable def opensFromBasisAt {α : Type*} (x basis opens : α) :
    MembershipLanguage.Formula α :=
  allOne fun i u => (memAt u (i opens)).iff (internalOpenFromBasisFormula (i x) (i basis) u)

private theorem realize_opensFromBasisAt {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (x basis opens : α) :
    (opensFromBasisAt x basis opens).Realize v ↔ IsInternalOpensFromBasis M (v x) (v basis) (v opens) := by
  simp only [opensFromBasisAt, realize_allOne M, Formula.realize_iff, realize_memAt M,
    internalOpenFromBasisFormula_realizes M, Sum.elim_inl, Sum.elim_inr, IsInternalOpensFromBasis]

/-- A membership formula that quantifies over the internal cylinder family and basis. -/
@[no_expose] noncomputable def internalPointwiseTopologyPresentationFormula {α : Type*}
    (omega states coordinates scalarOpens opens : α) : MembershipLanguage.Formula α :=
  exOne fun i cylinders => exOne fun j basis =>
    internalEvaluationCylinderFamilyFormula (j (i states)) (j (i coordinates)) (j (i scalarOpens))
      (j cylinders) ⊓
    (finiteBasisAt (j (i omega)) (j (i states)) (j cylinders) basis ⊓
      opensFromBasisAt (j (i states)) basis (j (i opens)))

theorem internalPointwiseTopologyPresentationFormula_realizes {α : Type*}
    (M : MembershipModel) (v : α → M.Carrier) (omega states coordinates scalarOpens opens : α) :
    (internalPointwiseTopologyPresentationFormula omega states coordinates scalarOpens opens).Realize v ↔
      IsInternalPointwiseTopologyPresentation M (v omega) (v states) (v coordinates)
        (v scalarOpens) (v opens) := by
  simp only [internalPointwiseTopologyPresentationFormula, realize_exOne M, Formula.realize_inf,
    internalEvaluationCylinderFamilyFormula_realizes M, realize_finiteBasisAt M,
    realize_opensFromBasisAt M, Sum.elim_inl, Sum.elim_inr, IsInternalPointwiseTopologyPresentation]

/-- Extensionality makes the represented opens independent of the witness choices. -/
theorem zfcModel_internalPointwiseTopologyPresentation_unique (Z : ZFCModel)
    {omega states coordinates scalarOpens opens other : Z.1.Carrier}
    (h : IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens)
    (hOther : IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens other) :
    opens = other := by
  obtain ⟨cylinders, basis, hC, hB, hU⟩ := h
  obtain ⟨otherCylinders, otherBasis, hC', hB', hU'⟩ := hOther
  have hCylinderEq : otherCylinders = cylinders :=
    Z.2.extensionality otherCylinders cylinders fun c => (hC' c).trans (hC c).symm
  subst otherCylinders
  have hBasisEq : otherBasis = basis :=
    Z.2.extensionality otherBasis basis fun b => (hB' b).trans (hB b).symm
  subst otherBasis
  exact Z.2.extensionality opens other fun u => (hU u).trans (hU' u).symm

/-- The represented pointwise topology exists and satisfies the internal topology axioms. -/
theorem zfcModel_internalPointwiseTopology (Z : ZFCModel)
    (omega states coordinates scalarOpens : Z.1.Carrier) (hOmega : IsInternalOmega Z.1 omega) :
    ∃ opens : Z.1.Carrier,
      IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens ∧
        IsInternalTopology Z.1 states opens := by
  obtain ⟨cylinders, hC⟩ := zfcModel_internalEvaluationCylinderFamily Z states coordinates scalarOpens
  obtain ⟨basis, opens, hB, hU, _, hTop⟩ :=
    zfcModel_internalFiniteCylinderTopology_of_internalOmega Z omega states cylinders hOmega
  exact ⟨opens, ⟨cylinders, basis, hC, hB, hU⟩, hTop⟩

/-- Use the constructed topology to generate the modeled quotient Borel structure. -/
theorem zfcModel_internalPointwiseBorelQuotient (Z : ZFCModel)
    (omega states coordinates scalarOpens relation : Z.1.Carrier) (hOmega : IsInternalOmega Z.1 omega) :
    ∃ opens family quotient projection quotientFamily : Z.1.Carrier,
      IsInternalPointwiseTopologyPresentation Z.1 omega states coordinates scalarOpens opens ∧
        IsInternalTopology Z.1 states opens ∧
        IsInternalBorelQuotientPresentation Z.1 omega states relation opens family quotient
          projection quotientFamily := by
  obtain ⟨opens, hPresentation, hTopology⟩ :=
    zfcModel_internalPointwiseTopology Z omega states coordinates scalarOpens hOmega
  obtain ⟨family, quotient, projection, quotientFamily, hQuot⟩ :=
    zfcModel_internalBorelQuotientPresentation Z omega states relation opens hTopology.1
  exact ⟨opens, family, quotient, projection, quotientFamily, hPresentation, hTopology, hQuot⟩

end Papers.DixmierSpectra260926319v2.Certificate
