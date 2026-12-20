/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarTensorProductAlgebra.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarTensorProductConcrete
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarNormBundled
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarCompletionCoe

/-!
# The spatial tensor product `A ⊗_{π,ρ} B`, assembled as a C⋆-algebra

## What this module is

The tensor lane proved, in order: the spatial seminorm of a pair of
⋆-representations is a C⋆-seminorm (`CStarTensorProductSpatial`), it is a
C⋆-*norm* when both representations are faithful (`spatialNorm_isCStarNorm`,
via `spatialHom_injective`), a C⋆-norm retags its algebra into a pre-C⋆-algebra
(`CStarNormBundled.WithCStarNorm`), and the completion of a pre-C⋆-algebra is a
C⋆-algebra (`CStarCompletion.completionCStarAlgebra`, packaged as
`completionCStarAlgebraOfIsCStarNorm`).

What no module did is *say the sentence*: fix the pair `(π, ρ)`, apply the
chain, and name the result.  This module says it.  `SpatialTensorProduct π ρ hπ
hρ` is a C⋆-algebra containing the algebraic tensor product `A ⊙ B` as a dense
⋆-subalgebra via the isometric ⋆-homomorphism `spatialTensorIn`, with the
cross-seminorm value `‖a ⊗ₜ b‖ = ‖π.hom a‖ * ‖ρ.hom b‖` on elementary tensors.
This closes the assembly step of the roadmap in `CStarTensorProduct.lean`:
Stages A and B are now both done *and joined*.

## What this module is not

It is **not** `⊗_min`.  The object is indexed by the chosen pair `(π, ρ)`;
independence of that choice is Takesaki's theorem (Stage C of the roadmap) and
is proved nowhere in this development.  Writing `⊗_min` for this object would
lie about canonicity, so the name keeps the index.

The elementary-tensor norm is stated against `‖π.hom a‖`, not `‖a‖`: at this
level of generality `A` is a complex ⋆-algebra with no norm of its own.  When
`A` is a C⋆-algebra, `π` lands in `B(H)` for complete `H`, and `π` is
injective, the two agree because injective ⋆-homomorphisms of C⋆-algebras are
isometric; that upgrade belongs to the consumer that fixes such a context.

## Manuscript status

Infrastructure; certifies no manuscript step on its own.  `SO.16` (exactness)
and `RE.05` (nuclearity) remain **MISSING**: exactness needs the canonical
`⊗_min` (Takesaki) and the noncommutative C⋆-quotient, nuclearity needs the
maximal norm besides.  What this module changes is that "`A ⊗_{π,ρ} B` as a
genuine C⋆-algebra", promised by the roadmap's honest verdict as the yield of
Stages A + B, now actually exists as a declaration rather than as a corollary
a reader must assemble.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open UniformSpace

open scoped TensorProduct

universe u v w x

variable {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ## The object

The retagging arrow this module introduced, `WithCStarNorm.retagStarAlgHom`,
now lives in `CStarNormBundled` beside the synonym it retags and its inverse
`unretagStarAlgHom`; it moved in one commit so no call site changed. -/

variable (π : StarRep A H) (ρ : StarRep B K)
variable (hπ : Function.Injective π.hom) (hρ : Function.Injective ρ.hom)

/-- Given [a star representation π of A on H](hyp:π) and [a star representation ρ of B
on K](hyp:ρ), with [π injective](hyp:hπ) and [ρ injective](hyp:hρ), [the spatial
pre-tensor product](goal) is the algebraic tensor product of A and B equipped with the
spatial C⋆-norm determined by these representations. -/
abbrev SpatialPreTensor : Type (max u v) :=
  WithCStarNorm (spatialNorm_isCStarNorm π ρ hπ hρ)

/-- Given [a star representation π of A on H](hyp:π) and [a star representation ρ of B
on K](hyp:ρ), with [π injective](hyp:hπ) and [ρ injective](hyp:hρ), [the spatial tensor
product associated with π and ρ](goal) is the completion of the algebraic tensor product
of A and B in the spatial C⋆-norm determined by these representations.

Deliberately indexed by the pair: independence of the choice is Takesaki's
theorem and is not proved in this development, so the notation `⊗_min` is not
available for it. -/
def SpatialTensorProduct : Type (max u v) :=
  Completion (SpatialPreTensor π ρ hπ hρ)

/-- The spatial tensor product is a C⋆-algebra: the completion chain of
`CStarNormBundled` applied to the spatial C⋆-norm. -/
noncomputable instance instCStarAlgebraSpatialTensorProduct :
    CStarAlgebra (SpatialTensorProduct π ρ hπ hρ) :=
  completionCStarAlgebraOfIsCStarNorm (spatialNorm_isCStarNorm π ρ hπ hρ)

/-! ## The canonical embedding -/

/-- Given [a star representation π of A on H](hyp:π) and [a star representation ρ of B
on K](hyp:ρ), with [π injective](hyp:hπ) and [ρ injective](hyp:hρ), [the canonical
star-algebra homomorphism into their spatial tensor product](goal) sends an algebraic
tensor to its image in the completion with the spatial norm. -/
noncomputable def spatialTensorIn :
    (A ⊗[ℂ] B) →⋆ₐ[ℂ] SpatialTensorProduct π ρ hπ hρ :=
  (CStarCompletion.coeStarAlgHom (SpatialPreTensor π ρ hπ hρ)).comp
    (WithCStarNorm.retagStarAlgHom (spatialNorm_isCStarNorm π ρ hπ hρ))

/-- If π is injective and ρ is injective, then for [an algebraic
tensor](hyp:x), [the norm of its canonical image in the spatial tensor product equals its
spatial norm for π and ρ](goal). -/
theorem norm_spatialTensorIn (x : A ⊗[ℂ] B) :
    ‖spatialTensorIn π ρ hπ hρ x‖ = spatialNorm π ρ x :=
  Completion.norm_coe _

-- keep: Preserve norm_spatialTensorIn_tmul as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If π is injective and ρ is injective, then for [an element a of A](hyp:a) and
[an element b of B](hyp:b), [the norm of the canonical image of their elementary tensor equals the norm of
π applied to a multiplied by the norm of ρ applied to b](goal). -/
theorem norm_spatialTensorIn_tmul (a : A) (b : B) :
    ‖spatialTensorIn π ρ hπ hρ (a ⊗ₜ[ℂ] b)‖ = ‖π.hom a‖ * ‖ρ.hom b‖ := by
  rw [norm_spatialTensorIn, spatialNorm_tmul]

-- keep: Preserve spatialTensorIn_injective as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If π is injective and ρ is injective, then [the canonical map
from the algebraic tensor product into their spatial tensor product is injective](goal). -/
theorem spatialTensorIn_injective :
    Function.Injective (spatialTensorIn π ρ hπ hρ) := by
  intro x y hxy
  have hz : ‖spatialTensorIn π ρ hπ hρ (x - y)‖ = 0 := by
    rw [map_sub, hxy, sub_self, norm_zero]
  rw [norm_spatialTensorIn] at hz
  exact sub_eq_zero.mp ((spatialNorm_isCStarNorm π ρ hπ hρ).eq_zero _ hz)

-- keep: Preserve denseRange_spatialTensorIn as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If π is injective and ρ is injective, then [the canonical image
of the algebraic tensor product is dense in their spatial tensor product](goal). -/
theorem denseRange_spatialTensorIn :
    DenseRange (spatialTensorIn π ρ hπ hρ) :=
  Completion.denseRange_coe.comp
    (WithCStarNorm.retagStarAlgHom_surjective
      (spatialNorm_isCStarNorm π ρ hπ hρ)).denseRange
    (Completion.continuous_coe _)

end CStarTensor
end GroupApproximation
