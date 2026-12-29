module

public import Papers.DixmierSpectra260926319v2.PaperCantorBernsteinLifts

/-!
# The Cantor–Bernstein theorem for classwise Borel embeddings
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/--
Motto Ros, Proposition 2.3, restricted to Borel equivalence relations on
standard Borel spaces. Mutual classwise Borel embeddings give a classwise
Borel isomorphism. The construction is in `PaperCantorBernsteinLifts`.

Source: Luca Motto Ros, *On the complexity of the relations of isomorphism
and bi-embeddability*, Proc. Amer. Math. Soc. 140 (2012), 309–323,
Proposition 2.3, p. 313, DOI 10.1090/S0002-9939-2011-10896-7.

In Definition 2.2, the target is a saturated Borel subset with lifts in both
directions. Here it is the preimage of the range of the quotient embedding.
Definition 2.1 gives two Borel lifts of inverse quotient bijections. Their
quotient maps are measurable for the quotient sigma-algebras.
-/
theorem mottoRos2012_proposition_2_3
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (f : ClasswiseBorelEmbedding P R) (g : ClasswiseBorelEmbedding R P) :
    Nonempty (MeasurableCantorBernstein.ClasswiseBorelEquivalence P R) :=
  ⟨MeasurableCantorBernstein.classwiseBorelEquivalence f g⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
