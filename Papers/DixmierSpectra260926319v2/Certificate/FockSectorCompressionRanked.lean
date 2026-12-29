module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionCoordinates
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSRankedMatrix
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Consecutively indexed vacuum compression coordinates

The scalar Gram tests select the nonzero residuals. The same countable
selector used for the GNS construction gives measurable matrix entries
on every domain where the two requested ranks exist.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H (wordToeplitzCorrespondence ρ hρ)

variable (v : ℕ → H)

local instance : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
local instance : MeasurableSpace (RepOn D H) := borel _

def fockSectorResidualTest (σ : RepOn D H) (n : ℕ) : ℂ :=
  gramSchmidtRowNormSq (fockSectorProjectionGram ρ hρ v σ) n

set_option synthInstance.maxHeartbeats 200000 in
theorem measurable_fockSectorResidualTest
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (n : ℕ) :
    Measurable (fun σ : RepOn D H => fockSectorResidualTest ρ hρ v σ n) := by
  apply measurable_gramSchmidtRowNormSq
  intro i j
  simpa only [fockSectorProjectionGram, map_one, one_apply_eq_self] using
    measurable_fockSector_projected_coefficient ρ hρ v (1 : D) i j

local notation "q" => fockSectorResidualTest ρ hρ v

theorem measurableSet_fockSectorFiniteVacuumDimension
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (d : ℕ) :
    MeasurableSet (nonzeroGramRowFiniteDomain q d) :=
  measurableSet_nonzeroGramRowFiniteDomain (measurable_fockSectorResidualTest ρ hρ v) d

theorem measurableSet_fockSectorInfiniteVacuumDimension
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] :
    MeasurableSet (nonzeroGramRowInfiniteDomain q) :=
  measurableSet_nonzeroGramRowInfiniteDomain (measurable_fockSectorResidualTest ρ hρ v)

theorem measurable_fockSectorRankedResidualCoefficient
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : D) (m n : ℕ) :
    Measurable (fun σ : (nonzeroGramRowRankDomain q m ∩ nonzeroGramRowRankDomain q n :
        Set (RepOn D H)) =>
      fockSectorResidualCoefficient ρ hρ v σ.val a
        (nonzeroGramRowIndex q m ⟨σ.val, σ.property.1⟩)
        (nonzeroGramRowIndex q n ⟨σ.val, σ.property.2⟩)) :=
  measurable_rankedCoefficient q (fun σ i j => fockSectorResidualCoefficient ρ hρ v σ a i j)
    (measurable_fockSectorResidualTest ρ hρ v)
    (measurable_fockSectorResidualCoefficient ρ hρ v a) m n

#print axioms measurableSet_fockSectorFiniteVacuumDimension
#print axioms measurableSet_fockSectorInfiniteVacuumDimension
#print axioms measurable_fockSectorRankedResidualCoefficient

end Papers.DixmierSpectra260926319v2.Certificate