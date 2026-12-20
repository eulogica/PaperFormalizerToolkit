module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalQuotientPresentationSyntax

/-!
# Equality of internally represented equivalence classes

For an equivalence relation decoded from a model's graph, the represented
projection identifies exactly the related representatives. The proof uses
extensionality in the model and the three equivalence-relation laws.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelInternalRecursion (InternalRelation)

/-- The model's quotient projection identifies exactly the pairs in its
represented equivalence relation. -/
theorem internalQuotientProjection_value_eq_iff (Z : ZFCModel)
    (a r graph : Z.1.Carrier) (hGraph : IsInternalQuotientProjection Z.1 a r graph)
    (hEquiv : Equivalence (fun x y : {z : Z.1.Carrier // Z.1.mem z a} =>
      InternalRelation Z.1 r x.val y.val))
    (x y : {z : Z.1.Carrier // Z.1.mem z a}) {c d : Z.1.Carrier}
    (hc : InternalFunctionValue Z.1 graph x.val c)
    (hd : InternalFunctionValue Z.1 graph y.val d) :
    c = d ↔ InternalRelation Z.1 r x.val y.val := by
  have hClassC := ((hGraph.2 x.val c).mp hc).2
  have hClassD := ((hGraph.2 y.val d).mp hd).2
  constructor
  · intro hEq
    have hxC : Z.1.mem x.val c :=
      (hClassC x.val).mpr ⟨x.property, hEquiv.refl x⟩
    exact ((hClassD x.val).mp (hEq ▸ hxC)).2
  · intro hxy
    apply Z.2.extensionality
    intro z
    constructor
    · intro hz
      obtain ⟨hzA, hzx⟩ := (hClassC z).mp hz
      exact (hClassD z).mpr
        ⟨hzA, hEquiv.trans (x := ⟨z, hzA⟩) (y := x) (z := y) hzx hxy⟩
    · intro hz
      obtain ⟨hzA, hzy⟩ := (hClassD z).mp hz
      exact (hClassC z).mpr
        ⟨hzA, hEquiv.trans (x := ⟨z, hzA⟩) (y := y) (z := x) hzy
          (hEquiv.symm (x := x) (y := y) hxy)⟩

end Papers.DixmierSpectra260926319v2.Certificate
