module

public import Papers.DixmierSpectra260926319v2.Certificate.SpatialTensorExactness
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedRegularGroupAlgebra
public import Papers.DixmierSpectra260926319v2.Certificate.SL3RationalLinearEmbedding
public import Papers.DixmierSpectra260926319v2.Certificate.CARStructuralProperties
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Published inputs to the exactness argument

The spatial exactness predicate is applied to the commutative coefficient
algebra, CAR, and the reduced group algebra of the concrete linear group.
The general reduced crossed-product map is a separate dependency.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

universe u v

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.5.2,
specialized to tensoring by a nuclear C*-algebra. We use the equivalent
left-factor statement under the spatial tensor flip. -/
axiom murphy1990_theorem_6_5_2_exact_of_nuclear
    {A : Type u} [NonUnitalCStarAlgebra A] :
    HasUniqueCStarTensorNorm.{u, v} A → CStarExact.{u, v} A

/-- Takesaki's theorem, Murphy Theorem 6.4.15, in the unital case
needed for the compact coefficient algebra. -/
axiom murphy1990_theorem_6_4_15_commutative_nuclear
    (A : Type u) [CommCStarAlgebra A] : HasUniqueCStarTensorNorm.{u, v} A

/-- Guentner, Higson, and Weinberger, *The Novikov conjecture for linear
groups*, Theorem 6 and the following remark, in their reduced group
C*-algebra formulation for countable groups. -/
axiom guentnerHigsonWeinberger2005_theorem_6_exact_reduced_linear_group
    {Γ : Type u} [Group Γ] [Countable Γ] {F : Type v} [Field F] {n : ℕ}
    (φ : Γ →* Matrix.GeneralLinearGroup (Fin n) F) (hφ : Function.Injective φ) :
    CStarExact.{u, u} (ReducedRegularGroupAlgebra Γ)

theorem compactCoefficients_exact (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    CStarExact.{u, v} C(X, ℂ) :=
  murphy1990_theorem_6_5_2_exact_of_nuclear
    (murphy1990_theorem_6_4_15_commutative_nuclear C(X, ℂ))

theorem carAlgebra_exact : CStarExact.{0, 0} CARAlgebra :=
  murphy1990_theorem_6_5_2_exact_of_nuclear carAlgebra_nuclear

theorem sl3Integer_reducedGroupAlgebra_exact :
    CStarExact.{0, 0} (ReducedRegularGroupAlgebra SL3Integer) := by
  letI : Countable SL3Integer := by
    change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
    letI : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
      inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
    infer_instance
  exact guentnerHigsonWeinberger2005_theorem_6_exact_reduced_linear_group
    sl3Integer_rationalLinearEmbedding sl3Integer_rationalLinearEmbedding_injective

#print axioms compactCoefficients_exact
#print axioms carAlgebra_exact
#print axioms sl3Integer_reducedGroupAlgebra_exact

end Papers.DixmierSpectra260926319v2.Certificate
