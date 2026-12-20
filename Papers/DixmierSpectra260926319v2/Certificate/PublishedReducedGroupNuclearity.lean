module

public import Toolkit.Foundations.Operator.CompletelyPositiveApproximation
public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedDiscreteAmenability
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedRegularGroupAlgebra

/-!
# The published nuclearity results used in the crossed-product argument

The Choi–Effros–Kirchberg equivalence and Lance's criterion enter as
distinct source axioms. The transfer along a contractive completely
positive retraction uses the finite-set approximation argument.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

universe u

/-- Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*,
Theorem 3.8.7, restricted to the unital case and the two formulations
used in the manuscript. DOI: 10.1090/gsm/088. -/
axiom brownOzawa2008_theorem_3_8_7_CE_Kirchberg
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CompletelyPositiveApproximationProperty A ↔ HasUniqueCStarTensorNorm.{u, u} A

/-- Lance, *On nuclear C*-algebras*, Theorem 4.2. Both directions use the same result in the paper. The group algebra
is realized by the norm closure of the left regular operators.
DOI: 10.1016/0022-1236(73)90021-9. -/
axiom lance1973_theorem_4_2_reduced_nuclear_iff_amenable
    (Γ : Type u) [Group Γ] :
    HasUniqueCStarTensorNorm.{u, u} (ReducedRegularGroupAlgebra Γ) ↔
      DiscreteGroupAmenable Γ

/-- The nonnuclearity argument after the two completely positive maps
have been constructed. -/
theorem not_hasUniqueCStarTensorNorm_of_reducedGroupCPRetract
    {Γ : Type u} [Group Γ] {B : Type u} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (ReducedRegularGroupAlgebra Γ)] [StarOrderedRing (ReducedRegularGroupAlgebra Γ)]
    (hΓ : ¬ DiscreteGroupAmenable Γ)
    (i : ReducedRegularGroupAlgebra Γ →CP B) (r : B →CP ReducedRegularGroupAlgebra Γ)
    (hi : ∀ a, ‖i a‖ ≤ ‖a‖) (hr : ∀ b, ‖r b‖ ≤ ‖b‖) (hri : ∀ a, r (i a) = a) :
    ¬ HasUniqueCStarTensorNorm.{u, u} B := by
  intro hB
  have hBApprox := (brownOzawa2008_theorem_3_8_7_CE_Kirchberg B).mpr hB
  have hΓApprox := CompletelyPositiveApproximationProperty.of_cp_retract hBApprox i r hi hr hri
  have hΓNuclear :=
    (brownOzawa2008_theorem_3_8_7_CE_Kirchberg (ReducedRegularGroupAlgebra Γ)).mp hΓApprox
  exact hΓ ((lance1973_theorem_4_2_reduced_nuclear_iff_amenable Γ).mp hΓNuclear)

end Papers.DixmierSpectra260926319v2.Certificate
