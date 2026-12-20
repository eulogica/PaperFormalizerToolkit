module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARCompletion
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateGNSUnitization
public import Papers.DixmierSpectra260926319v2.Certificate.StrictBorelComparison

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open TopologicalSpace
open scoped CStarAlgebra

/--
Ilijas Farah, *A dichotomy for the Mackey Borel structure*, Proceedings of the
11th Asian Logic Conference, World Scientific (2011), pp. 86–93,
DOI 10.1142/9789814360548_0005. Proposition 3 in the author's arXiv v2
states the smooth/CAR dichotomy. This is the implication used at TeX
lines 1789–1798, with the concrete matrix-limit CAR algebra.
-/
axiom farah2011_proposition_3_car_reduction_of_nonsmooth
    {D : Type*} [CStarAlgebra D] [SeparableSpace D]
    [MeasurableSpace (WeakDual ℂ D)] [BorelSpace (WeakDual ℂ D)]
    [MeasurableSpace (WeakDual ℂ CARAlgebra)] [BorelSpace (WeakDual ℂ CARAlgebra)]
    (hNonsmooth : ¬ BorelReduces (pureStateGNSEquivalent (A := D))
      (fun x y : ℕ → Bool => x = y)) :
    BorelReduces (pureStateGNSEquivalent (A := CARAlgebra))
      (pureStateGNSEquivalent (A := D))

end Papers.DixmierSpectra260926319v2.Certificate
