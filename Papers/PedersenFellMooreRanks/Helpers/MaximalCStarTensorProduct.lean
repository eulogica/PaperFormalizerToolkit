module
public import Papers.PedersenFellMooreRanks.Helpers.NonUnitalTensorModel
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Maximal tensor products for the Pedersen–Fell–Moore ranks paper

The nonunital maximal tensor product is constructed as the closed tensor span inside the
proved unital maximal product of the two unitizations. Its universal property follows by
unitizing commuting maps and restricting their lift to the zero scalar-coordinate subspace.
The unital construction is the paper-owned Sauers port; exact revision, license, and hashes
are preserved in `Helpers/External/Sauers/PORTING.json`. This replaces the two former
Blackadar literature postulates without changing their public nonunital hypotheses.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

/-- A maximal C*-tensor product package. The value elementary a b represents the elementary
tensor a ⊗ b; the linearity fields encode the algebraic tensor product, and dense_span says its
image is dense in the completed C*-algebra. The universal property is stated separately below. -/
structure MaximalCStarTensorProductData
    (A : Type u) (B : Type v)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] : Type (max u v + 1) where
  Carrier : Type (max u v)
  [instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra Carrier]
  elementary : A →ₗ[ℂ] B →ₗ[ℂ] Carrier
  elementary_mul : ∀ (a₁ a₂ : A) (b₁ b₂ : B),
    elementary (a₁ * a₂) (b₁ * b₂) =
      elementary a₁ b₁ * elementary a₂ b₂
  elementary_star : ∀ (a : A) (b : B),
    elementary (star a) (star b) = star (elementary a b)
  dense_span : Dense
    ((Submodule.span ℂ
      (Set.range (fun p : A × B ↦ elementary p.1 p.2))) : Set Carrier)

attribute [instance] MaximalCStarTensorProductData.instNonUnitalCStarAlgebra

variable {A : Type u} {B : Type v}
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The [canonical maximal tensor product package](goal) consists of the closed span of
elementary tensors, equipped with its elementary tensor map and C*-algebra structure. -/
noncomputable def maximalCStarTensorProductData :
    MaximalCStarTensorProductData.{u, v} A B where
  Carrier := NonUnitalTensorModel.closedSpan (A := A) (B := B)
  instNonUnitalCStarAlgebra := NonUnitalTensorModel.closedSpanCStar
  elementary := NonUnitalTensorModel.elementary
  elementary_mul := NonUnitalTensorModel.elementary_mul
  elementary_star := NonUnitalTensorModel.elementary_star
  dense_span := NonUnitalTensorModel.dense_span_elementary

-- keep: Preserve blackadar_maximalCStarTensorProduct_exists, the proved public interface recorded in the discharged source-registration history; its original type/proof and provenance must remain available after the refined source migration.
/-- [There exists a maximal tensor product package for the two nonunital C*-algebras](goal). -/
theorem blackadar_maximalCStarTensorProduct_exists :
    Nonempty (MaximalCStarTensorProductData.{u, v} A B) :=
  ⟨maximalCStarTensorProductData⟩

/-- The [maximal C*-tensor product](goal) is the underlying space of the canonical maximal
tensor product package. -/
abbrev MaximalCStarTensorProduct : Type (max u v) :=
  (maximalCStarTensorProductData (A := A) (B := B)).Carrier

/-- The C*-structure on the chosen maximal tensor product. -/
noncomputable instance instMaximalCStarTensorProduct :
    NonUnitalCStarAlgebra (MaximalCStarTensorProduct (A := A) (B := B)) :=
  (maximalCStarTensorProductData (A := A) (B := B)).instNonUnitalCStarAlgebra

/-- The [elementary tensor map](goal) sends a pair of elements of the two C*-algebras
to their elementary tensor in the maximal tensor product and is complex-linear in each argument. -/
noncomputable def maximalCStarTensorProductElementary :
    A →ₗ[ℂ] B →ₗ[ℂ] MaximalCStarTensorProduct (A := A) (B := B) :=
  (maximalCStarTensorProductData (A := A) (B := B)).elementary

/-- If [the ranges of the two nonunital *-homomorphisms commute element by element](hyp:hcomm),
[there is a unique nonunital *-homomorphism from the maximal tensor product to their common
target that sends each elementary tensor to the product of the two images](goal).

The target universe is independent of the two factor universes. -/
theorem maximalCStarTensorProduct_universal {D : Type w}
    [NonUnitalCStarAlgebra D]
    (φ : A →⋆ₙₐ[ℂ] D) (ψ : B →⋆ₙₐ[ℂ] D)
    (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a) :
    ∃! Φ : MaximalCStarTensorProduct (A := A) (B := B) →⋆ₙₐ[ℂ] D,
      ∀ a b, Φ (maximalCStarTensorProductElementary (A := A) (B := B) a b) =
        φ a * ψ b :=
  NonUnitalTensorModel.universal φ ψ hcomm

end Papers.PedersenFellMooreRanks
