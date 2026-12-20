module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalBorelFamilySyntax

/-!
# Quotient presentations from represented generators

The witnesses are the generated measurable family on the representative
space, the quotient carrier, the quotient projection, and the induced
measurable family on the quotient. With the model's omega and a represented
topology as inputs, the two families are the Borel and quotient Borel families.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory

def IsInternalBorelQuotientPresentation (M : MembershipModel)
    (omega a relation generators family q graph quotientFamily : M.Carrier) : Prop :=
  IsInternalGeneratedSigmaFamily M omega a generators family ∧
    IsInternalQuotientCarrier M a relation q ∧
    IsInternalQuotientProjection M a relation graph ∧
    IsInternalQuotientMeasurableFamily M a q graph family quotientFamily

theorem zfcModel_internalBorelQuotientPresentation (Z : ZFCModel)
    (omega a relation generators : Z.1.Carrier)
    (hGenerators : ∀ u : Z.1.Carrier, Z.1.mem u generators → InternalSubset Z.1 u a) :
    ∃ family q graph quotientFamily : Z.1.Carrier,
      IsInternalBorelQuotientPresentation Z.1 omega a relation generators
        family q graph quotientFamily := by
  obtain ⟨family, hFamily⟩ :=
    zfcModel_internalGeneratedSigmaFamily Z omega a generators hGenerators
  obtain ⟨q, graph, hCarrier, hGraph⟩ := zfcModel_internalQuotientPresentation Z a relation
  obtain ⟨quotientFamily, hQuotientFamily⟩ :=
    zfcModel_internalQuotientMeasurableFamily Z a q graph family
  exact ⟨family, q, graph, quotientFamily, hFamily, hCarrier, hGraph, hQuotientFamily⟩

@[no_expose] noncomputable def internalGeneratedSigmaFamilyFormula {α : Type*}
    (omega a generators family : α) : MembershipLanguage.Formula α :=
  internalSigmaFamilyFormula omega a family ⊓
    (internalSubsetFormula generators family ⊓
      allOne fun i candidate =>
        (internalSigmaFamilyFormula (i omega) (i a) candidate).imp
          ((internalSubsetFormula (i generators) candidate).imp
            (internalSubsetFormula (i family) candidate)))

theorem internalGeneratedSigmaFamilyFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega a generators family : α) :
    (internalGeneratedSigmaFamilyFormula omega a generators family).Realize valuation ↔
      IsInternalGeneratedSigmaFamily M (valuation omega) (valuation a)
        (valuation generators) (valuation family) := by
  simp only [internalGeneratedSigmaFamilyFormula, Formula.realize_inf,
    internalSigmaFamilyFormula_realizes M, internalSubsetFormula_realizes M,
    realize_allOne M, Formula.realize_imp, Sum.elim_inl, Sum.elim_inr,
    IsInternalGeneratedSigmaFamily]

@[no_expose] noncomputable def internalQuotientCarrierFormula {α : Type*}
    (a relation q : α) : MembershipLanguage.Formula α :=
  allOne fun i c => (memAt c (i q)).iff (internalQuotientMemberFormula (i a) (i relation) c)

theorem internalQuotientCarrierFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a relation q : α) :
    (internalQuotientCarrierFormula a relation q).Realize valuation ↔
      IsInternalQuotientCarrier M (valuation a) (valuation relation) (valuation q) := by
  simp only [internalQuotientCarrierFormula, realize_allOne M, Formula.realize_iff,
    realize_memAt M, internalQuotientMemberFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalQuotientCarrier]

@[no_expose] noncomputable def internalQuotientProjectionFormula {α : Type*}
    (a relation graph : α) : MembershipLanguage.Formula α :=
  functionAt a graph ⊓
    allOne fun i x => allOne fun j c =>
      (valueAt (j (i graph)) (j x) c).iff
        (memAt (j x) (j (i a)) ⊓ internalRelationFiberFormula (j (i a)) (j (i relation)) (j x) c)

theorem internalQuotientProjectionFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a relation graph : α) :
    (internalQuotientProjectionFormula a relation graph).Realize valuation ↔
      IsInternalQuotientProjection M (valuation a) (valuation relation) (valuation graph) := by
  simp only [internalQuotientProjectionFormula, Formula.realize_inf, realize_functionAt M,
    realize_allOne M, Formula.realize_iff, realize_valueAt M, realize_memAt M,
    internalRelationFiberFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalQuotientProjection]

@[no_expose] noncomputable def internalQuotientMeasurableFamilyFormula {α : Type*}
    (a q graph family quotientFamily : α) : MembershipLanguage.Formula α :=
  allOne fun i v => (memAt v (i quotientFamily)).iff
    (internalSubsetFormula v (i q) ⊓
      internalQuotientMeasurableMemberFormula (i a) (i graph) (i family) v)

theorem internalQuotientMeasurableFamilyFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (a q graph family quotientFamily : α) :
    (internalQuotientMeasurableFamilyFormula a q graph family quotientFamily).Realize valuation ↔
      IsInternalQuotientMeasurableFamily M (valuation a) (valuation q) (valuation graph)
        (valuation family) (valuation quotientFamily) := by
  simp only [internalQuotientMeasurableFamilyFormula, realize_allOne M, Formula.realize_iff,
    Formula.realize_inf, realize_memAt M, internalSubsetFormula_realizes M,
    internalQuotientMeasurableMemberFormula_realizes M, Sum.elim_inl, Sum.elim_inr,
    IsInternalQuotientMeasurableFamily, InternalSubset]

/-- A single membership-language formula specifying the four witnesses. -/
@[no_expose] noncomputable def internalBorelQuotientPresentationFormula {α : Type*}
    (omega a relation generators family q graph quotientFamily : α) :
    MembershipLanguage.Formula α :=
  internalGeneratedSigmaFamilyFormula omega a generators family ⊓
    (internalQuotientCarrierFormula a relation q ⊓
      (internalQuotientProjectionFormula a relation graph ⊓
        internalQuotientMeasurableFamilyFormula a q graph family quotientFamily))

theorem internalBorelQuotientPresentationFormula_realizes {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (omega a relation generators family q graph quotientFamily : α) :
    (internalBorelQuotientPresentationFormula omega a relation generators
      family q graph quotientFamily).Realize valuation ↔
    IsInternalBorelQuotientPresentation M (valuation omega) (valuation a) (valuation relation)
      (valuation generators) (valuation family) (valuation q) (valuation graph)
      (valuation quotientFamily) := by
  simp only [internalBorelQuotientPresentationFormula, Formula.realize_inf,
    internalGeneratedSigmaFamilyFormula_realizes M, internalQuotientCarrierFormula_realizes M,
    internalQuotientProjectionFormula_realizes M,
    internalQuotientMeasurableFamilyFormula_realizes M, IsInternalBorelQuotientPresentation]

end Papers.DixmierSpectra260926319v2.Certificate
