module

public import Papers.DixmierSpectra260926319v2.Certificate.ZFCountableCoverQuotientObstruction
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing
public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientPresentationSyntax
public import Toolkit.Foundations.SetTheory.ModelZFCollection

/-!
# The represented set of fibers of a surjection in ZF

Separation forms each fiber over a represented output. Replacement on the
range collects these fibers into a set. Surjectivity ensures that a fiber
contains an input and function uniqueness determines the output from it.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF separateMembershipFormula replacementImageWithParams)
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

private theorem relation_iff_functionValue (M : MembershipModel) (graph x y : M.Carrier) :
    InternalRelation M graph x y ↔ InternalFunctionValue M graph x y := by
  simp only [InternalRelation, InternalFunctionValue,
    ForcingSemantics.IsKuratowskiPair, ForcingSemantics.IsSingleton, ForcingSemantics.IsUnorderedPair,
    MembershipModel.IsKuratowskiPair, MembershipModel.IsUnorderedPair]

/-- The fiber over a specified element is uniquely represented in ZF. -/
theorem zfModel_internalFunctionFiber_existsUnique (M : MembershipModel) (hZF : SatisfiesZF M)
    (domain graph output : M.Carrier) :
    ∃! fiber, IsInternalRelationFiber M domain graph output fiber := by
  let formula : MembershipLanguage.Formula (Fin 3) := valueAt 0 2 1
  let params : Fin 2 → M.Carrier := ![graph, output]
  obtain ⟨fiber, hFiber⟩ := separateMembershipFormula M hZF formula params domain
  have hAt (x : M.Carrier) : formula.Realize (Fin.snoc params x) ↔
      InternalRelation M graph x output :=
    (realize_valueAt M (Fin.snoc params x) 0 2 1).trans
      (relation_iff_functionValue M graph x output).symm
  have hMembership : IsInternalRelationFiber M domain graph output fiber :=
    fun x ↦ (hFiber x).trans (and_congr Iff.rfl (hAt x))
  exact ⟨fiber, hMembership, fun other hOther =>
    hZF.extensionality other fiber fun x ↦ (hOther x).trans (hMembership x).symm⟩

/-- The family of represented fibers is a set, with exactly one output label per fiber. -/
theorem zfModel_internalSurjectionFiberQuotient (M : MembershipModel) (hZF : SatisfiesZF M)
    {domain range graph : M.Carrier} (hGraph : IsInternalSurjection M domain range graph) :
    ∃ quotient,
      (∀ fiber, M.mem fiber quotient ↔
        ∃ output, M.mem output range ∧ IsInternalRelationFiber M domain graph output fiber) ∧
      (∀ output, M.mem output range → ∃! fiber,
        M.mem fiber quotient ∧ IsInternalRelationFiber M domain graph output fiber) ∧
      ∀ y z fiber, M.mem y range → IsInternalRelationFiber M domain graph y fiber →
        IsInternalRelationFiber M domain graph z fiber → y = z := by
  let formula : MembershipLanguage.Formula (Fin 4) := internalRelationFiberFormula 0 1 2 3
  let params : Fin 2 → M.Carrier := ![domain, graph]
  have hAt (output fiber : M.Carrier) : formula.Realize (Fin.snoc (Fin.snoc params output) fiber) ↔
      IsInternalRelationFiber M domain graph output fiber :=
    internalRelationFiberFormula_realizes M (Fin.snoc (Fin.snoc params output) fiber) 0 1 2 3
  obtain ⟨quotient, hQuotient⟩ := replacementImageWithParams M hZF formula params range (by
    intro output _
    obtain ⟨fiber, hFiber, hUnique⟩ := zfModel_internalFunctionFiber_existsUnique M hZF domain graph output
    exact ⟨fiber, (hAt output fiber).mpr hFiber,
      fun other hOther ↦ hUnique other ((hAt output other).mp hOther)⟩)
  have hCarrier (fiber : M.Carrier) : M.mem fiber quotient ↔
      ∃ output, M.mem output range ∧ IsInternalRelationFiber M domain graph output fiber := by
    simpa only [hAt] using hQuotient fiber
  refine ⟨quotient, hCarrier, ?_, ?_⟩
  · intro output hOutput
    obtain ⟨fiber, hFiber, hUnique⟩ := zfModel_internalFunctionFiber_existsUnique M hZF domain graph output
    exact ⟨fiber, ⟨(hCarrier fiber).mpr ⟨output, hOutput, hFiber⟩, hFiber⟩,
      fun other hOther ↦ hUnique other hOther.2⟩
  · intro y z fiber hy hY hZ
    obtain ⟨x, hx, hValue⟩ := hGraph.2.2 y hy
    have hxFiber := (hY x).mpr ⟨hx, (relation_iff_functionValue M graph x y).mpr hValue⟩
    have hOther := (relation_iff_functionValue M graph x z).mp ((hZ x).mp hxFiber).2
    exact graphValue_unique M hGraph.1 hValue hOther

end Papers.DixmierSpectra260926319v2.Certificate
