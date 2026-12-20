module

public import Toolkit.Foundations.Operator.WordConcreteGaugeAction
public import Toolkit.Foundations.Operator.WordToeplitzInduction

/-!
# Gauge identities for the full word Toeplitz representation

The identities on coefficients and letters extend to arbitrary completed
column creations by continuity. These equations are the gauge hypothesis
for the representation of the completed correspondence.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped CStarAlgebra

variable {I J A H : Type*} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L" => HilbertSumL2 I ℂ
local notation "W" => WordHilbertSum I H
local notation "Operators" => W →L[ℂ] W
local notation "Column" => CStarStandardColumn I A

variable (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L))

theorem wordGauge_conj_creation (z : ℂ) (hz : ‖z‖ = 1) (x : Column) :
    (wordGaugeEquiv z hz).conjStarAlgEquiv (wordToeplitzCreation e π ρ x) =
      z • wordToeplitzCreation e π ρ x := by
  let B : A →⋆ₐ[ℂ] Operators := wordCoefficientRepresentation e π ρ
  let F : Operators →⋆ₐ[ℂ] Operators :=
    (wordGaugeEquiv (I := I) (H := H) z hz).conjStarAlgEquiv.toStarAlgHom
  let M : Column →L[ℂ] Operators := wordToeplitzCompletedRow B
  change F (M x) = z • M x
  refine Completion.induction_on x
    (isClosed_eq ((map_continuous F).comp M.continuous) (continuous_const.smul M.continuous)) ?_
  intro y
  change F (wordToeplitzCompletedRow B (y : Column)) = z • wordToeplitzCompletedRow B (y : Column)
  rw [wordToeplitzCompletedRow_coe, wordToeplitzFiniteRow_apply]
  simp only [Finsupp.sum, map_sum, map_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← smul_mul_assoc]
  change (wordGaugeEquiv (I := I) (H := H) z hz).conjStarAlgEquiv (wordCreation k) *
      (wordGaugeEquiv (I := I) (H := H) z hz).conjStarAlgEquiv
        (wordCoefficientRepresentation e π ρ _) =
    (z • wordCreation k) * wordCoefficientRepresentation e π ρ _
  rw [wordGauge_conj_letter, wordGauge_conj_coeff]

theorem wordConcreteGaugeAction_fixes_coefficient (z : Circle) (a : A)
    (b : wordConcreteToeplitzModel e π ρ)
    (hb : (b : Operators) = wordCoefficientRepresentation e π ρ a) :
    wordConcreteGaugeAction e π ρ z b = b := by
  apply Subtype.ext
  change (wordConcreteGaugeAutomorphism e π ρ z b : Operators) = (b : Operators)
  rw [wordConcreteGaugeAutomorphism_coe_apply, hb]
  exact wordGauge_conj_coeff e π ρ (z : ℂ) (Circle.norm_coe z) a

theorem wordConcreteGaugeAction_scales_creation (z : Circle) (x : Column)
    (b : wordConcreteToeplitzModel e π ρ)
    (hb : (b : Operators) = wordToeplitzCreation e π ρ x) :
    wordConcreteGaugeAction e π ρ z b = (z : ℂ) • b := by
  apply Subtype.ext
  change (wordConcreteGaugeAutomorphism e π ρ z b : Operators) = (z : ℂ) • (b : Operators)
  rw [wordConcreteGaugeAutomorphism_coe_apply, hb]
  exact wordGauge_conj_creation e π ρ (z : ℂ) (Circle.norm_coe z) x

#print axioms wordGauge_conj_creation
#print axioms wordConcreteGaugeAction_fixes_coefficient
#print axioms wordConcreteGaugeAction_scales_creation

end Toolkit.Foundations.Operator
