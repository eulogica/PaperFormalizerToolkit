module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSequenceSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFSurjectionFibers
public import Toolkit.Foundations.SetTheory.ModelZFKuratowskiPair

/-!
# Equivalence relations from represented surjections

Equality of graph values is represented by a subset of the domain square.
The fibers over range values are precisely the classes of this relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF
  (SatisfiesZF separateMembershipFormula kuratowskiPair_injective kuratowskiPair_exists)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

def IsInternalGraphKernel (M : MembershipModel) (graph x y : M.Carrier) : Prop :=
  ∃ value, InternalFunctionValue M graph x value ∧ InternalFunctionValue M graph y value

private noncomputable def kernelPairAt {α : Type*}
    (graph entry : α) : MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y => pairAt (j x) y (j (i entry)) ⊓
    (exOne fun k value => valueAt (k (j (i graph))) (k (j x)) value ⊓
      valueAt (k (j (i graph))) (k y) value)

private theorem realize_kernelPairAt {α : Type*} (M : MembershipModel)
    (valuation : α → M.Carrier) (graph entry : α) :
    (kernelPairAt graph entry).Realize valuation ↔
      ∃ x y, M.IsKuratowskiPair x y (valuation entry) ∧
        IsInternalGraphKernel M (valuation graph) x y := by
  simp only [kernelPairAt, IsInternalGraphKernel, realize_exOne M, Formula.realize_inf,
    realize_pairAt M, realize_valueAt M, Sum.elim_inl, Sum.elim_inr]

/-- Separation on the domain square represents equality of graph values. -/
theorem zfModel_internalGraphKernel_exists (M : MembershipModel) (hZF : SatisfiesZF M)
    (domain graph : M.Carrier) :
    ∃ relation, ∀ x y, InternalRelation M relation x y ↔
      M.mem x domain ∧ M.mem y domain ∧ IsInternalGraphKernel M graph x y := by
  obtain ⟨square, hSquare⟩ := zfModel_internalCartesianProduct M hZF domain domain
  let formula : MembershipLanguage.Formula (Fin 2) := kernelPairAt 0 1
  let params : Fin 1 → M.Carrier := ![graph]
  obtain ⟨relation, hRelation⟩ := separateMembershipFormula M hZF formula params square
  have hAt (entry : M.Carrier) : formula.Realize (Fin.snoc params entry) ↔
      ∃ x y, M.IsKuratowskiPair x y entry ∧ IsInternalGraphKernel M graph x y :=
    realize_kernelPairAt M (Fin.snoc params entry) 0 1
  refine ⟨relation, fun x y => ?_⟩
  constructor
  · rintro ⟨entry, hEntry, hPair⟩
    obtain ⟨hEntrySquare, hFormula⟩ := (hRelation entry).mp hEntry
    obtain ⟨a, b, ha, hb, hPair'⟩ := (hSquare entry).mp hEntrySquare
    obtain ⟨c, d, hPair'', hKernel⟩ := (hAt entry).mp hFormula
    obtain ⟨hax, hby⟩ := kuratowskiPair_injective M hZF hPair' hPair
    obtain ⟨hcx, hdy⟩ := kuratowskiPair_injective M hZF hPair'' hPair
    subst a
    subst b
    subst c
    subst d
    exact ⟨ha, hb, hKernel⟩
  · rintro ⟨hx, hy, hKernel⟩
    obtain ⟨entry, hPair⟩ := kuratowskiPair_exists M hZF x y
    have hEntrySquare := (hSquare entry).mpr ⟨x, y, hx, hy, hPair⟩
    exact ⟨entry, (hRelation entry).mpr ⟨hEntrySquare, (hAt entry).mpr ⟨x, y, hPair, hKernel⟩⟩,
      hPair⟩

/-- Literal fibers over range values are exactly the classes of the represented kernel. -/
theorem internalSurjectionFiberSet_isKernelQuotient (M : MembershipModel)
    {domain range graph relation quotient : M.Carrier}
    (hGraph : IsInternalSurjection M domain range graph)
    (hRelation : ∀ x y, InternalRelation M relation x y ↔
      M.mem x domain ∧ M.mem y domain ∧ IsInternalGraphKernel M graph x y)
    (hQuotient : ∀ fiber, M.mem fiber quotient ↔
      ∃ value, M.mem value range ∧ IsInternalRelationFiber M domain graph value fiber) :
    IsInternalQuotientCarrier M domain relation quotient := by
  have hFiberEquiv {representative value fiber : M.Carrier}
      (hRep : M.mem representative domain) (hValue : InternalFunctionValue M graph representative value) :
      IsInternalRelationFiber M domain graph value fiber ↔
        IsInternalRelationFiber M domain relation representative fiber := by
    constructor
    · intro hFiber member
      refine (hFiber member).trans ⟨?_, ?_⟩
      · rintro ⟨hMember, hMemberValue⟩
        exact ⟨hMember, (hRelation member representative).mpr
          ⟨hMember, hRep, value, hMemberValue, hValue⟩⟩
      · rintro ⟨hMember, hRelated⟩
        obtain ⟨_, _, common, hCommonMember, hCommonRep⟩ :=
          (hRelation member representative).mp hRelated
        have hEq := graphValue_unique M hGraph.1 hCommonRep hValue
        exact ⟨hMember, hEq ▸ hCommonMember⟩
    · intro hFiber member
      refine (hFiber member).trans ⟨?_, ?_⟩
      · rintro ⟨hMember, hRelated⟩
        obtain ⟨_, _, common, hCommonMember, hCommonRep⟩ :=
          (hRelation member representative).mp hRelated
        have hEq := graphValue_unique M hGraph.1 hCommonRep hValue
        exact ⟨hMember, hEq ▸ hCommonMember⟩
      · rintro ⟨hMember, hMemberValue⟩
        exact ⟨hMember, (hRelation member representative).mpr
          ⟨hMember, hRep, value, hMemberValue, hValue⟩⟩
  intro fiber
  refine (hQuotient fiber).trans ⟨?_, ?_⟩
  · rintro ⟨value, hValue, hFiber⟩
    obtain ⟨representative, hRep, hGraphValue⟩ := hGraph.2.2 value hValue
    exact ⟨representative, hRep, (hFiberEquiv hRep hGraphValue).mp hFiber⟩
  · rintro ⟨representative, hRep, hFiber⟩
    obtain ⟨value, hValue⟩ : ∃ value, InternalFunctionValue M graph representative value :=
      hGraph.1.2.1 representative hRep
    exact ⟨value, hGraph.2.1 representative value hValue, (hFiberEquiv hRep hValue).mpr hFiber⟩

end Papers.DixmierSpectra260926319v2.Certificate
