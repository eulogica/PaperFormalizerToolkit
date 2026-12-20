/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarMaxTensorNorm.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarMinTensorNorm
public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarCompletionHom
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Star.TensorProduct

/-!
# The maximal tensor norm, and `A ⊗_max B` as a C⋆-algebra

## What this module builds

`CStarMinTensorNorm` builds the canonical *minimal* norm as a supremum over a
family of representations manufactured from states.  This module builds the
*maximal* one, which is the supremum over a family that cannot be manufactured
at all: **every** C⋆-seminorm on `A ⊙ B` under which the two factors act by
contractions.

* `IsTensorCStarSeminorm` is that family — a C⋆-seminorm `p` with
  `p (a ⊗ₜ 1) ≤ ‖a‖` and `p (1 ⊗ₜ b) ≤ ‖b‖`, which is what "contractive on
  both factors" says at the level of seminorms;
* `maxTensorNorm` is its pointwise supremum, a C⋆-seminorm by the supremum
  recipe, a **norm** because it dominates `minTensorNorm`, and a **cross norm
  on the nose** (`maxTensorNorm_tmul`);
* `MaxTensorProduct A B` is the completion, a C⋆-algebra through the
  `WithCStarNorm` chain, with `maxTensorIn` embedding the algebraic tensor
  product isometrically and densely;
* `maxTensorProduct_existsUnique_lift` is the universal property: a pair of
  ⋆-homomorphisms out of the two factors with commuting ranges factors
  uniquely through `A ⊗_max B`.

## Why the family is a set, and why that is the whole trick

"Supremum over all representations of `A ⊙ B` contractive on both factors" is a
supremum over a proper class.  The minimal norm escapes this by manufacturing a
*set* of representations out of states; nothing manufactures the representations
the maximal norm needs.  What is used instead is that a representation is only
ever consulted through the seminorm it induces, and a seminorm on `A ⊙ B` is a
function `(A ⊗[ℂ] B) → ℝ` — a set-sized object no matter where the
representation lives.  Indexing by seminorms rather than by representations is
the same device that gives the maximal group C⋆-algebra of
`Analysis/MaximalCStarPrintedCompletion` its universal property at every
universe, and it has the same consequence here: the target `C` of the universal
property below is quantified at a universe independent of `A` and `B`.

Two things then come for free, and both are worth naming because in the
textbook development they take work:

* **Definiteness.** `minTensorNorm` is itself a member of the family, so
  `minTensorNorm ≤ maxTensorNorm` is one application of `le_ciSup`, and
  `maxTensorNorm x = 0` forces `minTensorNorm x = 0`, which forces `x = 0`
  because the minimal norm is already known to be a norm.  No separate
  faithfulness argument for the maximal norm is needed.
* **Nonemptiness** of the index, needed before a supremum means anything, is
  witnessed by that same member.

## What is not claimed

**Nuclearity is now statable and is not claimed.**  `A` is nuclear when
`minTensorNorm = maxTensorNorm` for every `B`; with both norms defined, that
sentence is a well-formed proposition of this development for the first time.
Nothing here proves it in any instance, and nothing here proves its negation in
any instance either.  In particular this module does not show the two norms are
ever *different*, which is what a genuine `⊗_min ≠ ⊗_max` example would need.

Also not proved, and separate: that `maxTensorNorm` is the largest C⋆-norm on
`A ⊙ B` in the sense that dominates *any* C⋆-norm rather than any member of the
declared family; that requires knowing every C⋆-norm on `A ⊙ B` restricts to
contractions on the factors, which is a theorem about C⋆-norms
(`‖a ⊗ₜ 1‖ ≤ ‖a‖` for an arbitrary C⋆-norm) and is not established here.  The
family is therefore stated explicitly rather than as "all C⋆-norms", so that
what the supremum ranges over is visible in the definition.

## Manuscript status

Infrastructure; certifies no manuscript step on its own.  `SO.16` and `RE.05`
remain **MISSING**: exactness needs the noncommutative C⋆-quotient, and
nuclearity needs a theorem relating the two norms, not merely both of them.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped TensorProduct CStarAlgebra

universe u v w

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
  [Nontrivial A] [Nontrivial B]

/-! ## The family the supremum is taken over -/

/-- A C⋆-seminorm on the algebraic tensor product under which **both factors
act by contractions**.

This is the seminorm-level reading of "a ⋆-representation of `A ⊙ B` that is
contractive on each factor": such a representation induces a C⋆-seminorm with
exactly these two bounds, and conversely only these two bounds are ever used. -/
structure IsTensorCStarSeminorm (p : (A ⊗[ℂ] B) → ℝ) : Prop where
  /-- It is a C⋆-seminorm. -/
  isCStarSeminorm : IsCStarSeminorm p
  /-- The left factor acts by contractions. -/
  left_le : ∀ a : A, p (a ⊗ₜ[ℂ] (1 : B)) ≤ ‖a‖
  /-- The right factor acts by contractions. -/
  right_le : ∀ b : B, p ((1 : A) ⊗ₜ[ℂ] b) ≤ ‖b‖

-- nontriviality of the factors is what makes `‖1‖ = 1`, which the members of
-- the family below need; the two bounds themselves do not use it
omit [Nontrivial A] [Nontrivial B] in
/-- If [a C⋆-seminorm on the algebraic tensor product is contractive on both
factors](hyp:hp), then [its value on an elementary tensor is at most the product
of the norms of the two elements](goal). -/
theorem IsTensorCStarSeminorm.tmul_le {p : (A ⊗[ℂ] B) → ℝ}
    (hp : IsTensorCStarSeminorm p) (a : A) (b : B) :
    p (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ := by
  have hsplit : a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : B)) * ((1 : A) ⊗ₜ[ℂ] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit]
  refine (hp.isCStarSeminorm.mul_le _ _).trans ?_
  exact mul_le_mul (hp.left_le a) (hp.right_le b)
    (hp.isCStarSeminorm.nonneg _) (norm_nonneg a)

omit [Nontrivial A] [Nontrivial B] in
/-- At every element of the algebraic tensor product, [there is a real upper
bound shared by all C⋆-seminorms that are contractive on both factors](goal). -/
theorem exists_bound_of_isTensorCStarSeminorm (x : A ⊗[ℂ] B) :
    ∃ C : ℝ, ∀ p : (A ⊗[ℂ] B) → ℝ, IsTensorCStarSeminorm p → p x ≤ C := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ hp ↦ le_of_eq hp.isCStarSeminorm.map_zero⟩
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun _ hp ↦ hp.tmul_le a b⟩
  | add y z hy hz =>
      obtain ⟨Cy, hCy⟩ := hy
      obtain ⟨Cz, hCz⟩ := hz
      exact ⟨Cy + Cz, fun p hp ↦ (hp.isCStarSeminorm.add_le y z).trans
        (add_le_add (hCy p hp) (hCz p hp))⟩

omit [Nontrivial A] [Nontrivial B] in
/-- At any fixed algebraic tensor, [the set of values of C⋆-seminorms that are
contractive on both factors is bounded above](goal). -/
theorem bddAbove_isTensorCStarSeminorm (x : A ⊗[ℂ] B) :
    BddAbove (Set.range fun q : {p : (A ⊗[ℂ] B) → ℝ // IsTensorCStarSeminorm p} ↦
      q.1 x) := by
  obtain ⟨C, hC⟩ := exists_bound_of_isTensorCStarSeminorm x
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hC q.1 q.2

/-- [The minimal tensor norm is a C⋆-seminorm that is contractive on both
factors](goal). -/
theorem isTensorCStarSeminorm_minTensorNorm :
    IsTensorCStarSeminorm (minTensorNorm (A := A) (B := B)) where
  isCStarSeminorm := isCStarSeminorm_minTensorNorm
  left_le a := le_of_eq (by rw [minTensorNorm_tmul, CStarRing.norm_one, mul_one])
  right_le b := le_of_eq (by rw [minTensorNorm_tmul, CStarRing.norm_one, one_mul])

/-- [There exists a C⋆-seminorm on the algebraic tensor product that is
contractive on both factors](goal). -/
theorem nonempty_tensorCStarSeminorm :
    Nonempty {p : (A ⊗[ℂ] B) → ℝ // IsTensorCStarSeminorm p} :=
  ⟨⟨minTensorNorm, isTensorCStarSeminorm_minTensorNorm⟩⟩

/-! ## The maximal tensor norm -/

/-- The [maximal tensor norm](goal) assigns to each algebraic tensor the
supremum of its values under all C⋆-seminorms that are contractive on both factors. -/
noncomputable def maxTensorNorm : (A ⊗[ℂ] B) → ℝ :=
  iSupSeminorm fun q : {p : (A ⊗[ℂ] B) → ℝ // IsTensorCStarSeminorm p} ↦ q.1

omit [Nontrivial A] [Nontrivial B] in
/-- If [a C⋆-seminorm is contractive on both tensor factors](hyp:hp), then
[its value at any algebraic tensor is at most the maximal tensor norm of that
tensor](goal). -/
theorem le_maxTensorNorm {p : (A ⊗[ℂ] B) → ℝ} (hp : IsTensorCStarSeminorm p)
    (x : A ⊗[ℂ] B) : p x ≤ maxTensorNorm x := by
  show p x ≤ ⨆ q : {r : (A ⊗[ℂ] B) → ℝ // IsTensorCStarSeminorm r}, q.1 x
  exact le_ciSup (bddAbove_isTensorCStarSeminorm x) ⟨p, hp⟩

/-- [The maximal tensor norm satisfies the C⋆-seminorm axioms](goal). -/
theorem isCStarSeminorm_maxTensorNorm :
    IsCStarSeminorm (maxTensorNorm (A := A) (B := B)) :=
  isCStarSeminorm_iSup nonempty_tensorCStarSeminorm
    (fun q ↦ q.2.isCStarSeminorm) bddAbove_isTensorCStarSeminorm

/-- For every algebraic tensor, [the minimal tensor norm is at most the
maximal tensor norm](goal). -/
theorem minTensorNorm_le_maxTensorNorm (x : A ⊗[ℂ] B) :
    minTensorNorm x ≤ maxTensorNorm x :=
  le_maxTensorNorm isTensorCStarSeminorm_minTensorNorm x

/-- [The maximal tensor norm is a C⋆-norm, so it vanishes only at the zero
tensor](goal). -/
theorem isCStarNorm_maxTensorNorm :
    IsCStarNorm (maxTensorNorm (A := A) (B := B)) where
  isCStarSeminorm := isCStarSeminorm_maxTensorNorm
  eq_zero x hx := by
    refine isCStarNorm_minTensorNorm.eq_zero x
      (le_antisymm ?_ (isCStarSeminorm_minTensorNorm.nonneg x))
    rw [← hx]
    exact minTensorNorm_le_maxTensorNorm x

/-- [The maximal norm of an elementary tensor equals the product of the norms
of its two elements](goal). -/
theorem maxTensorNorm_tmul (a : A) (b : B) :
    maxTensorNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖ := by
  haveI := nonempty_tensorCStarSeminorm (A := A) (B := B)
  refine le_antisymm ?_ ?_
  · show (⨆ q : {r : (A ⊗[ℂ] B) → ℝ // IsTensorCStarSeminorm r},
      q.1 (a ⊗ₜ[ℂ] b)) ≤ ‖a‖ * ‖b‖
    exact ciSup_le fun q ↦ q.2.tmul_le a b
  · rw [← minTensorNorm_tmul a b]
    exact minTensorNorm_le_maxTensorNorm _

-- keep: Preserve isTensorCStarSeminorm_maxTensorNorm as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The maximal tensor norm is itself a C⋆-seminorm that is contractive on
both factors](goal). -/
theorem isTensorCStarSeminorm_maxTensorNorm :
    IsTensorCStarSeminorm (maxTensorNorm (A := A) (B := B)) where
  isCStarSeminorm := isCStarSeminorm_maxTensorNorm
  left_le a := le_of_eq (by rw [maxTensorNorm_tmul, CStarRing.norm_one, mul_one])
  right_le b := le_of_eq (by rw [maxTensorNorm_tmul, CStarRing.norm_one, one_mul])

/-! ## The object: `A ⊗_max B` -/

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B), the
[algebraic tensor product with the maximal norm](goal) is the algebraic tensor
product equipped with this C⋆-norm. -/
abbrev MaxPreTensor : Type (max u v) :=
  WithCStarNorm (isCStarNorm_maxTensorNorm (A := A) (B := B))

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B), the
[maximal tensor product](goal) is the completion of their algebraic tensor
product in the maximal C⋆-norm. -/
def MaxTensorProduct : Type (max u v) :=
  UniformSpace.Completion (MaxPreTensor A B)

/-- The [C⋆-algebra structure on the maximal tensor product](goal) is the
structure inherited by completing the algebraic tensor product in its maximal
C⋆-norm. -/
noncomputable instance instCStarAlgebraMaxTensorProduct :
    CStarAlgebra (MaxTensorProduct A B) :=
  completionCStarAlgebraOfIsCStarNorm isCStarNorm_maxTensorNorm

variable (A B) in
/-- For [the first C⋆-algebra](hyp:A) and [the second C⋆-algebra](hyp:B), the
[canonical star-algebra homomorphism into their maximal tensor product](goal)
sends an algebraic tensor to its image in the completion with the maximal norm. -/
noncomputable def maxTensorIn :
    (A ⊗[ℂ] B) →⋆ₐ[ℂ] MaxTensorProduct A B :=
  (CStarCompletion.coeStarAlgHom (MaxPreTensor A B)).comp
    (WithCStarNorm.retagStarAlgHom isCStarNorm_maxTensorNorm)

/-- [The norm of the canonical image of an algebraic tensor in the maximal
tensor product equals its maximal tensor norm](goal). -/
theorem norm_maxTensorIn (x : A ⊗[ℂ] B) :
    ‖maxTensorIn A B x‖ = maxTensorNorm x :=
  UniformSpace.Completion.norm_coe _

-- keep: Preserve norm_maxTensorIn_tmul as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The norm of the canonical image of an elementary tensor in the maximal
tensor product equals the product of the norms of its two elements](goal). -/
theorem norm_maxTensorIn_tmul (a : A) (b : B) :
    ‖maxTensorIn A B (a ⊗ₜ[ℂ] b)‖ = ‖a‖ * ‖b‖ := by
  rw [norm_maxTensorIn, maxTensorNorm_tmul]

-- keep: Preserve maxTensorIn_injective as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The canonical map from the algebraic tensor product into the maximal
tensor product is injective](goal). -/
theorem maxTensorIn_injective :
    Function.Injective (maxTensorIn A B) := by
  intro x y hxy
  have hz : ‖maxTensorIn A B (x - y)‖ = 0 := by
    rw [map_sub, hxy, sub_self, norm_zero]
  rw [norm_maxTensorIn] at hz
  exact sub_eq_zero.mp (isCStarNorm_maxTensorNorm.eq_zero _ hz)

/-- [The canonical images of algebraic tensors are dense in the maximal
tensor product](goal). -/
theorem denseRange_maxTensorIn :
    DenseRange (maxTensorIn A B) :=
  UniformSpace.Completion.denseRange_coe.comp
    (WithCStarNorm.retagStarAlgHom_surjective
      isCStarNorm_maxTensorNorm).denseRange
    (UniformSpace.Completion.continuous_coe _)

/-! ## The universal property

A pair of ⋆-homomorphisms out of the factors with commuting ranges factors
through `A ⊗_max B`, uniquely.  Contractivity of the pair is *not* a
hypothesis: a ⋆-homomorphism between C⋆-algebras is automatically contractive,
which is what puts the seminorm it induces into the family. -/

section UniversalProperty

variable {C : Type w} [CStarAlgebra C]

omit [Nontrivial A] [Nontrivial B] in
/-- If [every value of the first star-algebra homomorphism commutes with every
value of the second](hyp:hfg), then [their induced homomorphism on the algebraic
tensor product preserves the involution at every tensor](goal). -/
theorem tensorLift_star (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) (x : A ⊗[ℂ] B) :
    Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hfg (star x)
      = star (Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hfg x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [star_zero, map_zero, star_zero]
  | tmul a b =>
      rw [TensorProduct.star_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul, star_mul]
      show f (star a) * g (star b) = star (g b) * star (f a)
      rw [StarHomClass.map_star f a, StarHomClass.map_star g b]
      -- the involution carries a commuting pair to a commuting pair, and
      -- `Commute` unfolds to exactly this equation
      exact ((hfg a b).star_star).eq
  | add y z hy hz => rw [star_add, map_add, map_add, hy, hz, star_add]

/-- Given [a star-algebra homomorphism from the first factor into a common
C⋆-algebra](hyp:f) and [one from the second factor into that algebra](hyp:g)
whose [values commute with one another across the two factors](hyp:hfg), the
[induced star-algebra homomorphism on the algebraic tensor product](goal)
sends each elementary tensor to the product of the two images. -/
noncomputable def tensorStarLift (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) :
    (A ⊗[ℂ] B) →⋆ₐ[ℂ] C :=
  { Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom hfg with
    map_star' := tensorLift_star f g hfg }

omit [Nontrivial A] [Nontrivial B] in
/-- If [the two star-algebra homomorphisms have commuting ranges](hyp:hfg),
then [their induced homomorphism sends an elementary tensor to the product of
the images of its two elements](goal). -/
@[simp] theorem tensorStarLift_tmul (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) (a : A) (b : B) :
    tensorStarLift f g hfg (a ⊗ₜ[ℂ] b) = f a * g b := rfl

omit [Nontrivial A] [Nontrivial B] in
/-- If [the two star-algebra homomorphisms have commuting ranges](hyp:hfg),
then [the norm of their induced image defines a C⋆-seminorm on the algebraic
tensor product that is contractive on both factors](goal). -/
theorem isTensorCStarSeminorm_tensorStarLift (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) :
    IsTensorCStarSeminorm (fun x ↦ ‖tensorStarLift f g hfg x‖) where
  isCStarSeminorm := isCStarSeminorm_norm.comp (tensorStarLift f g hfg)
  left_le a := by
    show ‖tensorStarLift f g hfg (a ⊗ₜ[ℂ] (1 : B))‖ ≤ ‖a‖
    rw [tensorStarLift_tmul, map_one, mul_one]
    exact NonUnitalStarAlgHom.norm_apply_le f a
  right_le b := by
    show ‖tensorStarLift f g hfg ((1 : A) ⊗ₜ[ℂ] b)‖ ≤ ‖b‖
    rw [tensorStarLift_tmul, map_one, one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le g b

/-- If [the two star-algebra homomorphisms have commuting ranges](hyp:hfg),
then [the norm of the image of any algebraic tensor under their induced
homomorphism is at most that tensor's maximal norm](goal). -/
theorem norm_tensorStarLift_le (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) (y : MaxPreTensor A B) :
    ‖((tensorStarLift f g hfg).comp
        (WithCStarNorm.unretagStarAlgHom isCStarNorm_maxTensorNorm)) y‖ ≤ ‖y‖ :=
  le_maxTensorNorm (isTensorCStarSeminorm_tensorStarLift f g hfg) y

/-- Given [a star-algebra homomorphism from the first factor into a common
C⋆-algebra](hyp:f) and [one from the second factor into that algebra](hyp:g)
whose [ranges commute](hyp:hfg), the [induced homomorphism from the maximal
tensor product](goal) is the continuous extension of their homomorphism on
algebraic tensors. -/
noncomputable def maxTensorLift (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) :
    MaxTensorProduct A B →⋆ₐ[ℂ] C :=
  CStarCompletion.extendStarAlgHom
    ((tensorStarLift f g hfg).comp
      (WithCStarNorm.unretagStarAlgHom isCStarNorm_maxTensorNorm))
    (CStarCompletion.uniformContinuous_of_norm_le _ (norm_tensorStarLift_le f g hfg))

/-- If [the two star-algebra homomorphisms have commuting ranges](hyp:hfg),
then [their homomorphism on the maximal tensor product, evaluated at the
canonical image of an algebraic tensor, equals their algebraic tensor
homomorphism evaluated at that tensor](goal). -/
@[simp] theorem maxTensorLift_apply (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) (x : A ⊗[ℂ] B) :
    maxTensorLift f g hfg (maxTensorIn A B x) = tensorStarLift f g hfg x :=
  CStarCompletion.extendStarAlgHom_coe
    ((tensorStarLift f g hfg).comp
      (WithCStarNorm.unretagStarAlgHom isCStarNorm_maxTensorNorm))
    (CStarCompletion.uniformContinuous_of_norm_le _ (norm_tensorStarLift_le f g hfg))
    (WithCStarNorm.retagStarAlgHom isCStarNorm_maxTensorNorm x)

/-- If [the two star-algebra homomorphisms have commuting ranges](hyp:hfg),
then [their homomorphism on the maximal tensor product sends the canonical
image of an elementary tensor to the product of the two images](goal). -/
theorem maxTensorLift_tmul (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) (a : A) (b : B) :
    maxTensorLift f g hfg (maxTensorIn A B (a ⊗ₜ[ℂ] b)) = f a * g b := by
  rw [maxTensorLift_apply, tensorStarLift_tmul]

/-- [Every star-algebra homomorphism from the maximal tensor product into a
C⋆-algebra is continuous](goal). -/
theorem continuous_of_maxTensorProduct
    (Φ : MaxTensorProduct A B →⋆ₐ[ℂ] C) :
    Continuous (Φ : MaxTensorProduct A B → C) := by
  refine (LipschitzWith.mk_one fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le Φ (x - y)

/-- If [two star-algebra homomorphisms from the maximal tensor product agree
on the canonical image of every elementary tensor](hyp:h), then [the two
homomorphisms are equal](goal). -/
theorem maxTensorProduct_hom_ext (Φ Ψ : MaxTensorProduct A B →⋆ₐ[ℂ] C)
    (h : ∀ (a : A) (b : B),
      Φ (maxTensorIn A B (a ⊗ₜ[ℂ] b)) = Ψ (maxTensorIn A B (a ⊗ₜ[ℂ] b))) :
    Φ = Ψ := by
  have hall : ∀ x : A ⊗[ℂ] B, Φ (maxTensorIn A B x) = Ψ (maxTensorIn A B x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => exact h a b
    | add y z hy hz => simp only [map_add, hy, hz]
  have hfun : (Φ : MaxTensorProduct A B → C) = (Ψ : MaxTensorProduct A B → C) :=
    denseRange_maxTensorIn.equalizer (continuous_of_maxTensorProduct Φ)
      (continuous_of_maxTensorProduct Ψ) (funext hall)
  exact DFunLike.ext _ _ fun x ↦ congrFun hfun x

-- keep: Preserve maxTensorProduct_existsUnique_lift as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [two star-algebra homomorphisms from the factors into a common
C⋆-algebra have commuting ranges](hyp:hfg), then [there is a unique star-algebra
homomorphism from the maximal tensor product sending the canonical image of
each elementary tensor to the product of the two images](goal).

The target is quantified at a universe independent of those of `A` and `B`:
the family the norm is the supremum of is indexed by seminorms on `A ⊙ B`, and
a seminorm knows nothing about where `C` lives. -/
theorem maxTensorProduct_existsUnique_lift (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b)) :
    ∃! Φ : MaxTensorProduct A B →⋆ₐ[ℂ] C,
      ∀ (a : A) (b : B),
        Φ (maxTensorIn A B (a ⊗ₜ[ℂ] b)) = f a * g b := by
  refine ⟨maxTensorLift f g hfg, maxTensorLift_tmul f g hfg, ?_⟩
  intro Ψ hΨ
  refine maxTensorProduct_hom_ext Ψ _ fun a b ↦ ?_
  rw [hΨ a b, maxTensorLift_tmul]

end UniversalProperty

end CStarTensor
end GroupApproximation
