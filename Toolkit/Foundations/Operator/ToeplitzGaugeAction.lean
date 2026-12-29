module

public import Mathlib.Analysis.Complex.Circle
public import Toolkit.Foundations.Operator.UniversalToeplitzAlgebra

/-!
# The gauge action on the universal Toeplitz algebra

Multiplication of the creation operators of a Toeplitz representation by a complex number of modulus
one gives a Toeplitz representation. The induced permutation of the coordinates of the universal
product defines, for every element z of the circle, a *-homomorphism of the universal Toeplitz
algebra to itself. It fixes the coefficients and multiplies the creation operators by z.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra ENNReal

universe u v w

variable {A : Type u} {E : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [Module Aᵐᵒᵖ E] [IsScalarTower ℂ Aᵐᵒᵖ E] [SMulCommClass ℂ Aᵐᵒᵖ E]
  [CStarModule Aᵐᵒᵖ E]

/-- The Toeplitz representation with the creation operators multiplied by z. -/
def ToeplitzRepresentation.gauge {X : RightHilbertCorrespondence A E} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ToeplitzRepresentation X H) (z : Circle) : ToeplitzRepresentation X H where
  coefficient := T.coefficient
  creation := (z : ℂ) • T.creation
  creation_inner x y := by
    have hz : star (z : ℂ) * (z : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, star_smul, smul_mul_smul_comm, hz, one_smul,
      T.creation_inner]
  coefficient_creation a x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm, T.coefficient_creation]
  creation_coefficient a x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_mul_assoc, T.creation_coefficient]

variable (X : RightHilbertCorrespondence A E)

/-- The coordinate with the creation operators multiplied by z. -/
def ToeplitzHilbertCoordinate.gauge {X : RightHilbertCorrespondence A E}
    (R : ToeplitzHilbertCoordinate.{u, v, w} X) (z : Circle) :
    ToeplitzHilbertCoordinate.{u, v, w} X :=
  { R with representation := R.representation.gauge z }

/-- The permutation of the coordinates of the universal product by an element of the circle. -/
def toeplitzAmbientGauge (z : Circle) :
    ToeplitzAmbient.{u, v, w} X →⋆ₐ[ℂ] ToeplitzAmbient.{u, v, w} X where
  toFun f := ⟨fun R ↦ (f (R.gauge z) : R.carrier →L[ℂ] R.carrier),
    memℓp_infty ⟨‖f‖, by
      rintro _ ⟨R, rfl⟩
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (R.gauge z)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [StarOrderedRing A] in
lemma toeplitzAmbientGauge_coefficient (z : Circle) (a : A) :
    toeplitzAmbientGauge.{u, v, w} X z (toeplitzCoefficientDiagonal X a) =
      toeplitzCoefficientDiagonal X a := rfl

lemma toeplitzAmbientGauge_creation (z : Circle) (x : E) :
    toeplitzAmbientGauge.{u, v, w} X z (toeplitzCreationDiagonal X x) =
      (z : ℂ) • toeplitzCreationDiagonal X x := rfl

lemma toeplitzAmbientGauge_mem (z : Circle) {f : ToeplitzAmbient.{u, v, w} X}
    (hf : f ∈ toeplitzSubalgebra.{u, v, w} X) :
    toeplitzAmbientGauge.{u, v, w} X z f ∈ toeplitzSubalgebra.{u, v, w} X := by
  let G : Set (ToeplitzAmbient.{u, v, w} X) :=
    Set.range (toeplitzCoefficientDiagonal X) ∪ Set.range (toeplitzCreationDiagonal X)
  let F : ToeplitzAmbient.{u, v, w} X →⋆ₐ[ℂ] ToeplitzAmbient.{u, v, w} X :=
    toeplitzAmbientGauge.{u, v, w} X z
  have h1 : (StarAlgebra.adjoin ℂ G).topologicalClosure ≤
      (toeplitzSubalgebra.{u, v, w} X).comap F := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩)
      · exact (toeplitzCoefficientGenerator.{u, v, w} X a).2
      · exact (toeplitzSubalgebra.{u, v, w} X).smul_mem
          (toeplitzCreationGenerator.{u, v, w} X x).2 (z : ℂ)
    · exact (StarSubalgebra.isClosed_topologicalClosure _).preimage (map_continuous F)
  exact h1 hf

/-- **The gauge action** on the universal Toeplitz algebra. -/
def toeplitzGauge (z : Circle) :
    UniversalToeplitzAlgebra.{u, v, w} X →⋆ₐ[ℂ] UniversalToeplitzAlgebra.{u, v, w} X :=
  ((toeplitzAmbientGauge.{u, v, w} X z).comp (toeplitzSubalgebra.{u, v, w} X).subtype).codRestrict _
    fun f ↦ toeplitzAmbientGauge_mem X z f.2

/-- [The gauge action fixes the coefficients](goal). -/
lemma toeplitzGauge_coefficient (z : Circle) (a : A) :
    toeplitzGauge.{u, v, w} X z (toeplitzCoefficientGenerator X a) =
      toeplitzCoefficientGenerator X a := rfl

/-- [The gauge action multiplies the creation operators by z](goal). -/
lemma toeplitzGauge_creation (z : Circle) (x : E) :
    toeplitzGauge.{u, v, w} X z (toeplitzCreationGenerator X x) =
      (z : ℂ) • toeplitzCreationGenerator X x := rfl

end Toolkit.Foundations.Operator
