module
public import Toolkit.Foundations.Algebra.SimpleRings
public import Toolkit.Foundations.BorelDeterminacy.Proof.BorelDeterminacy
public import Toolkit.Foundations.Operator.CStarAlgebraBasics
public import Toolkit.Foundations.Operator.CStarFiniteColumn
public import Toolkit.Foundations.Operator.CStarModuleCompletedInner
public import Toolkit.Foundations.Operator.CStarStandardColumn
public import Toolkit.Foundations.Operator.CStarTensorNormCompletion
public import Toolkit.Foundations.Operator.CompactOperators
public import Toolkit.Foundations.Operator.CompletelyPositiveApproximation
public import Toolkit.Foundations.Operator.DiscreteFullGroupCStar
public import Toolkit.Foundations.Operator.HilbertSumOperators
public import Toolkit.Foundations.Operator.HilbertWordCoefficientNaturality
public import Toolkit.Foundations.Operator.HilbertWordCoefficientRepresentation
public import Toolkit.Foundations.Operator.HilbertWordCreation
public import Toolkit.Foundations.Operator.HilbertWordDecomposition
public import Toolkit.Foundations.Operator.HilbertWordIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordLeadingRepresentation
public import Toolkit.Foundations.Operator.IrreducibleDensity
public import Toolkit.Foundations.Operator.KadisonTransitivity
public import Toolkit.Foundations.Operator.L2Embedding
public import Toolkit.Foundations.Operator.L2Fubini
public import Toolkit.Foundations.Operator.L2ProductIndex
public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Toolkit.Foundations.Operator.PureStateExcision
public import Toolkit.Foundations.Operator.Schatten
public import Toolkit.Foundations.Operator.SchurLemma
public import Toolkit.Foundations.Operator.CStarColumnAdjoint
public import Toolkit.Foundations.Operator.DenseStarGeneratorIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordPointwiseEquivalence
public import Toolkit.Foundations.Operator.HilbertWordRangeLimit
public import Toolkit.Foundations.Operator.OrthogonalIsometryWordVacuum
public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficient
public import Toolkit.Foundations.Operator.OrthogonalIsometryVacuumCoefficientRep
public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficientIntertwiner
public import Toolkit.Foundations.Operator.OrthogonalIsometryVacuumProjection
public import Toolkit.Foundations.Operator.ToeplitzDenseGenerators
public import Toolkit.Foundations.Operator.UniversalToeplitzAlgebra
public import Toolkit.Foundations.Operator.WordToeplitzFaithfulRow
public import Toolkit.Foundations.Operator.WordToeplitzFiniteRow
public import Toolkit.Foundations.Operator.WordToeplitzLeftRange
public import Toolkit.Foundations.Operator.WordToeplitzRightAction
public import Toolkit.Foundations.Operator.WordVectorCreation
public import Toolkit.Foundations.Operator.WordToeplitzLeftAction
public import Toolkit.Foundations.Operator.WordToeplitzVacuumSeparation
public import Toolkit.Foundations.Operator.WordToeplitzRowIntertwiner
public import Toolkit.Foundations.Operator.HilbertWordGauge
public import Toolkit.Foundations.Operator.HilbertWordGaugeCoefficient
public import Toolkit.Foundations.Operator.HilbertWordGaugeAlgebra
public import Toolkit.Foundations.Operator.WordToeplitzInduction
public import Toolkit.Foundations.Operator.WordToeplitzInducedIntertwiner
public import Toolkit.Foundations.Operator.WordToeplitzInducedUnitary
public import Toolkit.Foundations.Operator.WordToeplitzLetterCovariance
public import Toolkit.Foundations.Operator.WordToeplitzLetterGenerators
public import Toolkit.Foundations.Operator.WordToeplitzRepresentationLetters
public import Toolkit.Foundations.SetTheory.BooleanValuedTruth
public import Toolkit.Foundations.SetTheory.CorazzaForcing
public import Toolkit.Foundations.SetTheory.CountableGenericFilter
public import Toolkit.Foundations.SetTheory.InternalOmega
public import Toolkit.Foundations.SetTheory.JechRank
public import Toolkit.Foundations.SetTheory.JechRecursion
public import Toolkit.Foundations.SetTheory.ModelInternalRecursion
public import Toolkit.Foundations.SetTheory.ModelZF
public import Toolkit.Foundations.SetTheory.ModelZFCollection
public import Toolkit.Foundations.SetTheory.ModelZFKuratowskiPair
public import Toolkit.Foundations.Topology.CompactDenseTranslation
public import Toolkit.Foundations.Topology.LocallyCompact

/-!
# Toolkit.Foundations

Standard definitions and named results that the base libraries (Mathlib, Causalean, …) do not
provide: textbook theorems and well-known lemmas the owner's papers rely on, organised by
mathematical topic in submodules (`Toolkit.Foundations.<Topic>.*`). Definitions live next to
the results that use them. Admission test: statable in base + toolkit vocabulary, a standard or
named result (or a general fact a textbook would state), absent from the base; explicit published-source gates are separately named and source-registered.
-/

public section

