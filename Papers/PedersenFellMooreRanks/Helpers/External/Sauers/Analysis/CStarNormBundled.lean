/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarNormBundled.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarSeminormQuotient
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarCompletion

/-!
# From an unbundled C⋆-norm to a C⋆-algebra

## The connective tissue this supplies

The tensor lane produces C⋆-norms *unbundled*, as functions `A → ℝ`:
`StarRep.seminorm` is `fun a ↦ ‖π.hom a‖`, `StarRep.isCStarNorm_of_injective`
says it is an `IsCStarNorm`, and
`IsCStarSeminorm.exists_isCStarNorm_on_quotient` produces one on a quotient
when the representation is not faithful.  Nothing in that chain is a `Norm`
*instance*, so nothing in it can be fed to `Analysis/CStarCompletion`, which
completes a pre-C⋆-algebra --- and a `Norm` instance is what the completion
needs.

This file is the missing step.  `WithCStarNorm h` is the algebra retagged so
that the chosen C⋆-norm is its norm, and it carries every structure of
`CStarAlgebra` except completeness.  Composing with
`CStarCompletion.completionCStarAlgebra` closes the chain:

  `StarRep`  ⟶  `IsCStarSeminorm`  ⟶  (quotient)  `IsCStarNorm`
             ⟶  pre-C⋆-algebra  ⟶  C⋆-algebra.

`completion_isCStarAlgebra` is the last arrow and the point of the file.

## Why a type synonym

The norm has to be *chosen*: an algebra can carry many C⋆-norms (that is the
whole difficulty of the tensor product), so installing one as an instance on
`A` itself would be wrong.  Indexing the synonym by the proof `h` rather than
by `p` alone makes every instance below inferable, since `h` is recoverable
from the type; proof irrelevance means nothing is duplicated.

Mathlib warns that `AddGroupNorm.toNormedAddCommGroup` "creates bad
definitional equalities ... it does not take into account a possibly existing
`UniformSpace` instance".  On a fresh synonym there is no pre-existing
uniformity, and the additive group structure is the ambient one, so the
warning does not bite here.  It is exactly why this is done on a synonym and
not on `A`.

## Manuscript status

Infrastructure only; certifies no manuscript step.  `SO.16` and `RE.05` remain
**MISSING**: what is still absent is Takesaki's independence theorem (Stage C),
which is what would make the resulting C⋆-algebra `A ⊗_min B` rather than
`A ⊗_{π,ρ} B`.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

universe u

section Bundled

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] {p : A → ℝ}

/-- Given [a real-valued function satisfying the C⋆-norm axioms](hyp:_h),
[the algebra with that chosen norm](goal) is a copy of the underlying algebra on which
this function will serve as the norm. -/
def WithCStarNorm (_h : IsCStarNorm p) : Type u := A

namespace WithCStarNorm

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the canonical bijection to the copy with that norm](goal) identifies each element of
the original algebra with the same element of the copy. -/
def equiv (h : IsCStarNorm p) : A ≃ WithCStarNorm h := Equiv.refl _

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the ring structure on the copy with that norm](goal) uses the original algebra's
addition, multiplication, zero, one, and additive inverses. -/
instance ring (h : IsCStarNorm p) : Ring (WithCStarNorm h) :=
  inferInstanceAs (Ring A)

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the involutive ring structure on the copy with that norm](goal) uses the original
algebra's involution, which reverses products and preserves sums. -/
instance starRing (h : IsCStarNorm p) : StarRing (WithCStarNorm h) :=
  inferInstanceAs (StarRing A)

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the complex algebra structure on the copy with that norm](goal) uses the original
algebra's embedding of complex scalars. -/
instance algebra (h : IsCStarNorm p) : Algebra ℂ (WithCStarNorm h) :=
  inferInstanceAs (Algebra ℂ A)

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the compatibility of complex scaling with the involution on the copy](goal) is inherited
from the original algebra: taking the involution conjugates the scalar. -/
instance starModule [StarModule ℂ A] (h : IsCStarNorm p) :
    StarModule ℂ (WithCStarNorm h) :=
  inferInstanceAs (StarModule ℂ A)

/-- The chosen C⋆-norm, installed as the norm.  Its additive group is the
ambient one; only the metric and uniformity are new. -/
noncomputable instance normedAddCommGroup (h : IsCStarNorm p) :
    NormedAddCommGroup (WithCStarNorm h) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := p
      map_zero' := h.isCStarSeminorm.map_zero
      add_le' := h.isCStarSeminorm.add_le
      neg' := h.isCStarSeminorm.map_neg
      eq_zero_of_map_eq_zero' := h.eq_zero }

/-- If [the chosen function satisfies the C⋆-norm axioms](hyp:h), then
[the norm of each element in the corresponding copy equals the value of that function
at the element](goal). -/
@[simp] theorem norm_eq (h : IsCStarNorm p) (a : WithCStarNorm h) :
    ‖a‖ = p a := rfl

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the normed ring structure on the copy](goal) equips its inherited ring operations with
the chosen norm, for which the norm of a product is at most the product of the norms. -/
noncomputable instance normedRing (h : IsCStarNorm p) :
    NormedRing (WithCStarNorm h) :=
  { normedAddCommGroup h, ring h with
    norm_mul_le := h.isCStarSeminorm.mul_le }

/-- The involution is isometric, because a C⋆-seminorm is star-invariant --- a
theorem of `CStarTensorProductSeminorm`, not an axiom. -/
noncomputable instance normedStarGroup (h : IsCStarNorm p) :
    NormedStarGroup (WithCStarNorm h) where
  norm_star_le a := le_of_eq (h.isCStarSeminorm.map_star a)

/-- **The C⋆-identity**, transported from the unbundled statement. -/
noncomputable instance cstarRing (h : IsCStarNorm p) :
    CStarRing (WithCStarNorm h) where
  norm_mul_self_le a := le_of_eq (h.isCStarSeminorm.cstar a).symm

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the complex normed vector space structure on the copy](goal) uses the chosen norm;
scaling an element multiplies its norm by the absolute value of the complex scalar. -/
noncomputable instance normedSpace (h : IsCStarNorm p) :
    NormedSpace ℂ (WithCStarNorm h) where
  norm_smul_le c a := le_of_eq (h.isCStarSeminorm.smul c a)

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the complex normed algebra structure on the copy](goal) combines the inherited algebra
operations with the chosen norm and its compatibility with complex scaling. -/
noncomputable instance normedAlgebra (h : IsCStarNorm p) :
    NormedAlgebra ℂ (WithCStarNorm h) where
  norm_smul_le c a := le_of_eq (h.isCStarSeminorm.smul c a)

/-! ### Crossing the retagging

The synonym is `A` itself, so the identity is a ⋆-algebra homomorphism in each
direction and every field is `rfl`.  Both directions live here, beside the
`WithCStarNorm` they retag: the forward arrow was born in
`Analysis/CStarTensorProductAlgebra` and moved here in one commit so that no
call site had to change and no window existed in which the name was declared
twice. -/

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the identity map into the copy equipped with that norm](goal) preserves addition,
multiplication, complex scalars, the identity element, and the involution. -/
def retagStarAlgHom (h : IsCStarNorm p) : A →⋆ₐ[ℂ] WithCStarNorm h where
  toFun a := equiv h a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- If [the chosen function satisfies the C⋆-norm axioms](hyp:h), then
[the homomorphism into the corresponding copy sends each element to its image under
the canonical bijection](goal). -/
@[simp] theorem retagStarAlgHom_apply (h : IsCStarNorm p) (a : A) :
    retagStarAlgHom h a = equiv h a := rfl

/-- If [the chosen function satisfies the C⋆-norm axioms](hyp:h), then
[the identity homomorphism from the original algebra onto the copy with that norm
is surjective](goal). -/
theorem retagStarAlgHom_surjective (h : IsCStarNorm p) :
    Function.Surjective (retagStarAlgHom h) :=
  fun x => ⟨(equiv h).symm x, rfl⟩

/-- If [the chosen function satisfies the C⋆-norm axioms](hyp:h), then
[the norm of an element's image under the identity homomorphism into the copy equals
the chosen function's value at that element](goal). -/
@[simp] theorem norm_retagStarAlgHom (h : IsCStarNorm p) (a : A) :
    ‖retagStarAlgHom h a‖ = p a := rfl

/-- Given [a function satisfying the C⋆-norm axioms](hyp:h),
[the identity map from the copy with that norm back to the original algebra](goal)
preserves addition, multiplication, complex scalars, the identity element, and the
involution. -/
def unretagStarAlgHom (h : IsCStarNorm p) : WithCStarNorm h →⋆ₐ[ℂ] A where
  toFun := id
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- If [the chosen function satisfies the C⋆-norm axioms](hyp:h), then
[the homomorphism back to the original algebra leaves each element of the copy
unchanged](goal). -/
@[simp] theorem unretagStarAlgHom_apply (h : IsCStarNorm p)
    (a : WithCStarNorm h) : unretagStarAlgHom h a = a := rfl

end WithCStarNorm

/-- Given [a function satisfying the C⋆-norm axioms on a complex involutive algebra](hyp:h),
[the C⋆-algebra structure on its completion in that norm](goal) extends the algebra
operations and the involution continuously to a complete normed algebra satisfying
the C⋆-identity.

Every hypothesis of `CStarCompletion.completionCStarAlgebra` is discharged by
the instances above, so this is the composite

  `IsCStarNorm p` ⟶ pre-C⋆-algebra `WithCStarNorm h` ⟶ C⋆-algebra
  `Completion (WithCStarNorm h)`.

Applied to `StarRep.isCStarNorm_of_injective` for a faithful product
representation of `A ⊙ B` on `H ⊗ K`, the right-hand side is the roadmap's
`A ⊗_{π,ρ} B` as a genuine C⋆-algebra.  It is still indexed by `(π, ρ)`;
removing that index is Takesaki's theorem and is not done anywhere in this
development. -/
@[reducible] noncomputable def completionCStarAlgebraOfIsCStarNorm [StarModule ℂ A]
    (h : IsCStarNorm p) :
    CStarAlgebra (UniformSpace.Completion (WithCStarNorm h)) :=
  CStarCompletion.completionCStarAlgebra

end Bundled

end CStarTensor
end GroupApproximation
