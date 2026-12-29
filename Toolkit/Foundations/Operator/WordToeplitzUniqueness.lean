module

public import Toolkit.Foundations.Operator.ToeplitzUniqueness
public import Toolkit.Foundations.Operator.WordConcreteGaugeGenerators
public import Toolkit.Foundations.Operator.WordScalarColumn
public import Toolkit.Foundations.Operator.WordToeplitzConcreteMap
public import Toolkit.Foundations.Operator.WordToeplitzVacuumSeparation

/-!
# Faithfulness of the word representation of the Toeplitz algebra

Let ρ be a faithful representation of a unital C*-algebra A on ℓ²(I), and let π be a faithful
representation of A on a Hilbert space H. The representation of the universal Toeplitz algebra of
the correspondence defined by ρ on the Hilbert space of words with vacuum space H is faithful. This
is the case used here of the gauge-invariant uniqueness theorem (T. Katsura, *On C*-algebras
associated with C*-correspondences*, J. Funct. Anal. 217 (2004), Theorem 6.2). It is deduced from
the uniqueness theorem for creation systems, applied to the columns with scalar entries. -/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

universe u i j h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {J : Type j} {H : Type h}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)
  (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
-- The universal algebra of the word correspondence is unfolded here.
/-- [The coefficients and the creations by vectors of ℓ²(I) generate the Toeplitz algebra](goal). -/
lemma scalarVectorsGenerate_wordScalarColumn :
    ScalarVectorsGenerate.{u, max u i, h} (wordToeplitzCorrespondence ρ hρ)
      (wordScalarColumn ρ hρ) :=
  scalarVectorsGenerate_of_dense (dense_adjoin_wordToeplitzLetterGenerators.{u, i, h} ρ hρ)
    fun k ↦ ⟨lp.single 2 k (1 : ℂ), wordScalarColumn_single ρ hρ k⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
-- The universal algebra of the word correspondence is unfolded here.
/-- **Faithfulness of the word representation**: if [ρ](hyp:hρ) and [π](hyp:hπ) are faithful, then
[the representation of the universal Toeplitz algebra on the Hilbert space of words is
faithful](goal). -/
theorem injective_wordToeplitzInduced (hπ : Function.Injective π) :
    Function.Injective (wordToeplitzInduced ρ hρ e π) := by
  let W : H →ₗᵢ[ℂ] WordHilbertSum I H :=
    { (wordEmptyEmbedding (I := I) (H := H)).toLinearMap with
      norm_map' := fun x ↦ lp.norm_single (E := fun _ : List I ↦ H) (by norm_num) [] x }
  exact injective_toeplitzLift (T := concreteWordToeplitzRepresentation ρ hρ e π)
    (wordToeplitzInduced_coefficient ρ hρ e π) (wordToeplitzInduced_creation ρ hρ e π)
    (V := wordScalarColumn ρ hρ) (ρ := ρ) (inner_wordScalarColumn ρ hρ)
    (wordColumnLeftAction_scalarColumn ρ hρ) (scalarVectorsGenerate_wordScalarColumn ρ hρ)
    (fun z ↦ ⟨wordGaugeEquiv (z : ℂ) (Circle.norm_coe z),
      wordGauge_conj_coeff e π ρ (z : ℂ) (Circle.norm_coe z),
      wordGauge_conj_creation e π ρ (z : ℂ) (Circle.norm_coe z)⟩) hπ W
    (wordCoefficientRepresentation_vacuum e π ρ)
    (wordToeplitzCompletedRow_star_apply_empty (wordCoefficientRepresentation e π ρ))

end Toolkit.Foundations.Operator
