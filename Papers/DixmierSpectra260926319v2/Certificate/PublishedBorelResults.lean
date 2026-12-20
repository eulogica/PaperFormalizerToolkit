module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Published Borel and category results

These are named source assumptions for the paper certificate. The Borel parameter,
fusion, and retraction arguments that use them are separate proofs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

/-- Kuratowski–Ulam, as used at TeX 3644.
Kechris, *Classical Descriptive Set Theory*, Springer (1995), Theorem 8.41(ii),
pp. 53–54. The direction used in the paper has all vertical sections meager. -/
axiom kechris1995_theorem_8_41_kuratowski_ulam
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (A : Set (X × Y)) (hA : BaireMeasurableSet A)
    (hSections : ∀ x : X, IsMeagre {y : Y | (x, y) ∈ A}) :
    IsMeagre A

/-- Classical Lusin–Novikov for Borel relations with countable vertical sections.
Kechris, *Classical Descriptive Set Theory*, Springer (1995), Theorem 18.10,
p. 123. The projection is Borel, the relation has a Borel uniformization on that
projection, and the relation is a countable union of Borel graphs. -/
axiom kechris1995_theorem_18_10_lusin_novikov
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (A : Set (X × Y)) (hA : MeasurableSet A)
    (hSections : ∀ x : X, ({y : Y | (x, y) ∈ A} : Set Y).Countable) :
    let projection : Set X := {x | ∃ y : Y, (x, y) ∈ A}
    MeasurableSet projection ∧
      (∃ f : projection → Y, Measurable f ∧ ∀ x : projection, (x.val, f x) ∈ A) ∧
      ∃ R : ℕ → Set (X × Y), (∀ n, MeasurableSet (R n)) ∧
        (∀ n x y z, (x, y) ∈ R n → (x, z) ∈ R n → y = z) ∧
        A = ⋃ n, R n

end Papers.DixmierSpectra260926319v2.Certificate

end
