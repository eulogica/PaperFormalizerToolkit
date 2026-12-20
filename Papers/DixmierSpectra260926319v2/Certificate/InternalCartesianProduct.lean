module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalFunctionSpace
public import Papers.DixmierSpectra260926319v2.Certificate.InternalFiniteSequenceIndexing

/-!
# Represented products with different factor carriers

An internal product of two supplied carriers is the corresponding
subfamily of the square of their union. A represented function graph
on this product gives exact mixed-sort binary evaluation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open FirstOrder.Language ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion
  (zfcModel_binaryUnion zfcModel_kuratowskiProduct)
open ForcingSemantics.NameRankFormula
  (zfcModel_kuratowskiPair_exists zfcModel_kuratowskiPair_unique)

def IsInternalCartesianProduct (M : MembershipModel) (a b product : M.Carrier) : Prop :=
  ∀ entry : M.Carrier, M.mem entry product ↔
    ∃ x y : M.Carrier, M.mem x a ∧ M.mem y b ∧ M.IsKuratowskiPair x y entry

private noncomputable def cartesianProductMemberAt {α : Type*} (a b entry : α) :
    MembershipLanguage.Formula α :=
  exOne fun i x => exOne fun j y =>
    memAt (j x) (j (i a)) ⊓ (memAt y (j (i b)) ⊓ pairAt (j x) y (j (i entry)))

private theorem cartesianProductMemberAt_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (a b entry : α) :
    (cartesianProductMemberAt a b entry).Realize v ↔
      ∃ x y : M.Carrier, M.mem x (v a) ∧ M.mem y (v b) ∧ M.IsKuratowskiPair x y (v entry) := by
  simp only [cartesianProductMemberAt, realize_exOne M, Formula.realize_inf, realize_memAt M,
    realize_pairAt M, Sum.elim_inl, Sum.elim_inr]

@[no_expose] noncomputable def internalCartesianProductFormula {α : Type*}
    (a b product : α) : MembershipLanguage.Formula α :=
  allOne fun i entry => (memAt entry (i product)).iff (cartesianProductMemberAt (i a) (i b) entry)

theorem internalCartesianProductFormula_realizes {α : Type*} (M : MembershipModel)
    (v : α → M.Carrier) (a b product : α) :
    (internalCartesianProductFormula a b product).Realize v ↔
      IsInternalCartesianProduct M (v a) (v b) (v product) := by
  simp only [internalCartesianProductFormula, IsInternalCartesianProduct, realize_allOne M,
    Formula.realize_iff, realize_memAt M, cartesianProductMemberAt_realizes M,
    Sum.elim_inl, Sum.elim_inr]

/-- Separate the represented Cartesian product from the square of the union. -/
theorem zfcModel_internalCartesianProduct (Z : ZFCModel) (a b : Z.1.Carrier) :
    ∃ product, IsInternalCartesianProduct Z.1 a b product := by
  obtain ⟨union, hUnion⟩ := zfcModel_binaryUnion Z a b
  obtain ⟨square, hSquare⟩ := zfcModel_kuratowskiProduct Z union
  let formula : MembershipLanguage.Formula (Fin 3) := cartesianProductMemberAt 0 1 2
  let params : Fin 2 → Z.1.Carrier := ![a, b]
  obtain ⟨product, hProduct⟩ := zfcModel_separateMembershipFormula Z formula params square
  refine ⟨product, fun entry => ?_⟩
  have hAt : formula.Realize (Fin.snoc params entry) ↔
      ∃ x y : Z.1.Carrier, Z.1.mem x a ∧ Z.1.mem y b ∧ Z.1.IsKuratowskiPair x y entry :=
    cartesianProductMemberAt_realizes Z.1 (Fin.snoc params entry) 0 1 2
  refine ⟨fun h => hAt.mp ((hProduct entry).mp h).2, ?_⟩
  rintro ⟨x, y, hx, hy, hPair⟩
  refine (hProduct entry).mpr ⟨?_, hAt.mpr ⟨x, y, hx, hy, hPair⟩⟩
  exact (hSquare entry).mpr ⟨x, y, (hUnion x).mpr (Or.inl hx), (hUnion y).mpr (Or.inr hy), hPair⟩

/-- A represented graph on a product gives a unique output with the specified value carrier. -/
theorem zfcModel_internalBinaryGraphInto_value (Z : ZFCModel)
    {a b target product graph x y : Z.1.Carrier}
    (hProduct : IsInternalCartesianProduct Z.1 a b product)
    (hGraph : IsInternalFunctionGraphInto Z.1 product target graph)
    (hx : Z.1.mem x a) (hy : Z.1.mem y b) :
    ∃ z, Z.1.mem z target ∧ InternalBinaryOperationValue Z.1 graph x y z ∧
      ∀ w, InternalBinaryOperationValue Z.1 graph x y w → w = z := by
  obtain ⟨p, hPair⟩ := zfcModel_kuratowskiPair_exists Z x y
  have hp : Z.1.mem p product := (hProduct p).mpr ⟨x, y, hx, hy, hPair⟩
  obtain ⟨z, entry, hEntry, hTag⟩ := hGraph.1.2.1 p hp
  have hz : InternalFunctionValue Z.1 graph p z := ⟨entry, hEntry, hTag⟩
  refine ⟨z, hGraph.2 p z hz, ⟨p, hPair, hz⟩, ?_⟩
  rintro w ⟨p', hPair', hw⟩
  have hEq : p' = p := zfcModel_kuratowskiPair_unique Z hPair' hPair
  subst p'
  exact graphValue_unique Z.1 hGraph.1 hw hz

end Papers.DixmierSpectra260926319v2.Certificate
