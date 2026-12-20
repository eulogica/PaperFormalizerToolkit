module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientPresentationSyntax

/-!
# The represented function space in a semantic ZFC model

An internal state is a graph with the algebra as its domain and values
in the model's scalar field. The model contains the set of all such
function graphs. The state conditions can be imposed by Separation in
this represented function space.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (zfcModel_kuratowskiProduct)

def IsInternalFunctionGraphInto (M : MembershipModel) (a b graph : M.Carrier) : Prop :=
  IsFunctionGraphOn M a graph ∧
    ∀ x y : M.Carrier, InternalFunctionValue M graph x y → M.mem y b

def IsInternalFunctionSpace (M : MembershipModel) (a b space : M.Carrier) : Prop :=
  ∀ graph : M.Carrier, M.mem graph space ↔ IsInternalFunctionGraphInto M a b graph

@[no_expose] noncomputable def internalFunctionGraphIntoFormula {α : Type*}
    (a b graph : α) : MembershipLanguage.Formula α :=
  functionAt a graph ⊓
    allOne fun i x => allOne fun j y =>
      (valueAt (j (i graph)) (j x) y).imp (memAt y (j (i b)))

theorem internalFunctionGraphIntoFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (a b graph : α) :
    (internalFunctionGraphIntoFormula a b graph).Realize v ↔
      IsInternalFunctionGraphInto M (v a) (v b) (v graph) := by
  simp only [internalFunctionGraphIntoFormula, Formula.realize_inf, realize_functionAt M,
    realize_allOne M, Formula.realize_imp, realize_valueAt M, realize_memAt M,
    Sum.elim_inl, Sum.elim_inr, IsInternalFunctionGraphInto]

@[no_expose] noncomputable def internalFunctionSpaceFormula {α : Type*}
    (a b space : α) : MembershipLanguage.Formula α :=
  allOne fun i graph => (memAt graph (i space)).iff
    (internalFunctionGraphIntoFormula (i a) (i b) graph)

theorem internalFunctionSpaceFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (a b space : α) :
    (internalFunctionSpaceFormula a b space).Realize v ↔
      IsInternalFunctionSpace M (v a) (v b) (v space) := by
  simp only [internalFunctionSpaceFormula, realize_allOne M, Formula.realize_iff,
    realize_memAt M, internalFunctionGraphIntoFormula_realizes M,
    Sum.elim_inl, Sum.elim_inr, IsInternalFunctionSpace]

/-- Filter the power set of the square of the union of domain and codomain. -/
theorem zfcModel_internalFunctionSpace (Z : ZFCModel) (a b : Z.1.Carrier) :
    ∃ space, IsInternalFunctionSpace Z.1 a b space := by
  obtain ⟨pair, hPair⟩ := Z.2.pairing a b
  obtain ⟨domain, hDomain⟩ := Z.2.union pair
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z domain
  obtain ⟨p, hp⟩ := Z.2.power_set square
  let formula : MembershipLanguage.Formula (Fin 3) := internalFunctionGraphIntoFormula 0 1 2
  obtain ⟨space, hSpace⟩ := zfcModel_separateMembershipFormula Z formula ![a, b] p
  refine ⟨space, fun graph => ?_⟩
  have hTruth : formula.Realize (Fin.snoc ![a, b] graph) ↔
      IsInternalFunctionGraphInto Z.1 a b graph :=
    internalFunctionGraphIntoFormula_realizes Z.1 (Fin.snoc ![a, b] graph) 0 1 2
  constructor
  · intro h
    exact hTruth.mp ((hSpace graph).mp h).2
  · intro h
    refine (hSpace graph).mpr ⟨(hp graph).mpr ?_, hTruth.mpr h⟩
    intro entry hEntry
    obtain ⟨x, y, hx, hPairEntry⟩ := h.1.1 entry hEntry
    have hy := h.2 x y ⟨entry, hEntry, hPairEntry⟩
    have hxDomain := (hDomain x).mpr ⟨a, (hPair a).mpr (Or.inl rfl), hx⟩
    have hyDomain := (hDomain y).mpr ⟨b, (hPair b).mpr (Or.inr rfl), hy⟩
    exact (hSquare entry).mpr ⟨x, y, hxDomain, hyDomain, hPairEntry⟩

/-- Evaluation of a binary graph whose input is a Kuratowski pair. -/
def InternalBinaryOperationValue (M : MembershipModel) (graph x y z : M.Carrier) : Prop :=
  ∃ p, M.IsKuratowskiPair x y p ∧ InternalFunctionValue M graph p z

@[no_expose] noncomputable def binaryValueAt {α : Type*} (graph x y z : α) :
    MembershipLanguage.Formula α :=
  exOne fun i p => pairAt (i x) (i y) p ⊓ valueAt (i graph) p (i z)

theorem realize_binaryValueAt {α : Type*} (M : MembershipModel) (v : α → M.Carrier)
    (graph x y z : α) : (binaryValueAt graph x y z).Realize v ↔
      InternalBinaryOperationValue M (v graph) (v x) (v y) (v z) := by
  simp only [binaryValueAt, realize_exOne M, Formula.realize_inf, realize_pairAt M,
    realize_valueAt M, Sum.elim_inl, Sum.elim_inr, InternalBinaryOperationValue]

end Papers.DixmierSpectra260926319v2.Certificate
