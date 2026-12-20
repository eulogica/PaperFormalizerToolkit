/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarTensorProductAdjointable.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjointable operators on a pre-Hilbert space, and the C⋆-identity

## Why this file exists

This is the first layer of the missing foundation for the *minimal (spatial)
tensor product* of C⋆-algebras, which `non_mf_group_notes.tex` needs twice:
once for the exactness of a reduced group C⋆-algebra (`The algebra is also
exact, by the block normal form of`, beneath `\ref{thm:reduced}`) and
once for the failure of nuclearity (`is not nuclear \cite{Lance}`).  Neither statement is currently
*expressible* in Mathlib: at the pinned revision there is no C⋆-tensor product
of any kind, and no completed Hilbert-space tensor product either.

The spatial norm of `x ∈ A ⊙ B` is the operator norm of the image of `x` under
a product representation on `H ⊗ K`.  The standard textbook route completes
`H ⊗ K` to a Hilbert space first.  **That completion is not needed**, and this
file is the reason: an operator algebra acting on an *incomplete* inner product
space already satisfies the C⋆-identity, because the identity
`‖T‖² = ‖T⋆T‖` is proved from Cauchy--Schwarz and the definition of the
operator norm alone, with no appeal to completeness, to the existence of
adjoints, or to the Riesz representation theorem.

Consequently the whole spatial construction can be carried out on the
*algebraic* tensor product `H ⊗[ℂ] K` equipped with its inner product, and
only the very last step (passing to a C⋆-algebra rather than a C⋆-normed
⋆-algebra) needs a completion.  See `CStarTensorProduct.lean` for the roadmap
in which this file is step 0.

## What is proved here

For `V` a complex inner product space --- explicitly **not** assumed complete
--- and `T S : V →L[ℂ] V`, write `IsAdjoint T S` for the relation
`⟪T x, y⟫ = ⟪x, S y⟫`.  Then:

* `IsAdjoint.symm` --- the relation is symmetric;
* `IsAdjoint.unique` --- an operator has at most one adjoint;
* `IsAdjoint.norm_eq` --- `‖S‖ = ‖T‖`, the adjoint is isometric;
* `IsAdjoint.norm_sq_le_norm_comp` --- `‖T‖² ≤ ‖S ∘ T‖`;
* `IsAdjoint.norm_comp_self` --- **the C⋆-identity** `‖S ∘ T‖ = ‖T‖ * ‖T‖`;
* closure of the adjointable operators under `0`, `1`, `+`, `-`, `•` and `∘`,
  with the adjoint computed in each case.

Nothing here assumes `CompleteSpace V`; Mathlib's `ContinuousLinearMap.adjoint`
does, which is exactly why the relation is respelled unbundled.

## Manuscript status

This file certifies no manuscript step by itself.  It is infrastructure for the
`⊗_min` construction that the exactness and nuclearity rows of the manuscript
would need; those rows remain **MISSING**, as the manuscript itself states.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## The adjoint relation -/

/-- For [bounded complex linear operators T](hyp:T) and [S](hyp:S) on
[a complex inner product space V](hyp:V), [the adjoint relation](goal) means that
the inner product of T applied to x with y equals the inner product of x with S applied
to y, for every pair of vectors x and y.

`V` is **not** assumed complete, so `S` cannot be produced from `T` by the
Riesz representation theorem; adjointability is a genuine restriction and is
carried as data.  On a complete space this is `S = ContinuousLinearMap.adjoint
T` and the relation always holds for a unique `S`. -/
def IsAdjoint (T S : V →L[ℂ] V) : Prop :=
  ∀ x y : V, ⟪T x, y⟫_ℂ = ⟪x, S y⟫_ℂ

/-- For bounded complex linear operators S and T, [their product equals their composition,
with T applied first and S second](goal). -/
@[simp] theorem mul_eq_comp (S T : V →L[ℂ] V) : S * T = S.comp T := rfl

namespace IsAdjoint

/-- If [S is an adjoint of T](hyp:h), then [T is an adjoint of S](goal). -/
theorem symm {T S : V →L[ℂ] V} (h : IsAdjoint T S) : IsAdjoint S T := by
  intro x y
  calc ⟪S x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, S x⟫_ℂ := (inner_conj_symm (S x) y).symm
    _ = (starRingEnd ℂ) ⟪T y, x⟫_ℂ := by rw [h y x]
    _ = ⟪x, T y⟫_ℂ := inner_conj_symm x (T y)

/-- If [S₁ is an adjoint of T](hyp:h₁) and [S₂ is also an adjoint of T](hyp:h₂),
then [S₁ and S₂ are equal](goal). -/
theorem unique {T S₁ S₂ : V →L[ℂ] V} (h₁ : IsAdjoint T S₁) (h₂ : IsAdjoint T S₂) :
    S₁ = S₂ := by
  ext y
  have hzero : ∀ x : V, ⟪x, S₁ y - S₂ y⟫_ℂ = 0 := by
    intro x
    rw [inner_sub_right, ← h₁ x y, ← h₂ x y, sub_self]
  have hself : ⟪S₁ y - S₂ y, S₁ y - S₂ y⟫_ℂ = 0 := hzero (S₁ y - S₂ y)
  have : S₁ y - S₂ y = 0 := inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp this

end IsAdjoint

/-! ## Two elementary auxiliary facts

Both are separated out so that the operator-theoretic proofs below are pure
calculations. -/

/-- The norm of the inner product of a vector with itself is the square of its
norm. -/
private theorem norm_inner_self (v : V) : ‖⟪v, v⟫_ℂ‖ = ‖v‖ ^ 2 := by
  rw [← inner_self_re_eq_norm]
  exact inner_self_eq_norm_sq v

/-- A quadratic bound on all vectors bounds the square of the operator norm. -/
private theorem opNorm_sq_le_of_forall {T : V →L[ℂ] V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : V, ‖T x‖ ^ 2 ≤ c * ‖x‖ ^ 2) : ‖T‖ ^ 2 ≤ c := by
  have hb : ∀ x : V, ‖T x‖ ≤ Real.sqrt c * ‖x‖ := by
    intro x
    have hnn : 0 ≤ Real.sqrt c * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x)
    have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt c * ‖x‖) ^ 2 := by
      have hexp : (Real.sqrt c * ‖x‖) ^ 2 = c * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc]
      rw [hexp]
      exact h x
    have hroot := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg (T x)), Real.sqrt_sq hnn] at hroot
  have hle : ‖T‖ ≤ Real.sqrt c := T.opNorm_le_bound (Real.sqrt_nonneg c) hb
  have hmul := mul_self_le_mul_self (norm_nonneg T) hle
  have hsq : ‖T‖ ^ 2 ≤ Real.sqrt c ^ 2 := by
    rw [pow_two, pow_two]
    exact hmul
  rwa [Real.sq_sqrt hc] at hsq

/-- For bounded complex linear operators S and T, [the norm of their composition, applying
T first and S second, is at most the product of their norms](goal). -/
theorem norm_comp_le_mul (S T : V →L[ℂ] V) : ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  refine (S.comp T).opNorm_le_bound (mul_nonneg (norm_nonneg S) (norm_nonneg T))
    fun x ↦ ?_
  calc ‖(S.comp T) x‖ = ‖S (T x)‖ := by rw [ContinuousLinearMap.comp_apply]
    _ ≤ ‖S‖ * ‖T x‖ := S.le_opNorm (T x)
    _ ≤ ‖S‖ * (‖T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg S)
    _ = ‖S‖ * ‖T‖ * ‖x‖ := by ring

namespace IsAdjoint

/-! ## Norm identities -/

/-- If [S is an adjoint of T](hyp:h), then [the norm of S is at most the norm of T](goal). -/
theorem norm_le {T S : V →L[ℂ] V} (h : IsAdjoint T S) : ‖S‖ ≤ ‖T‖ := by
  refine S.opNorm_le_bound (norm_nonneg T) fun y ↦ ?_
  have hy : ⟪S y, S y⟫_ℂ = ⟪y, T (S y)⟫_ℂ := h.symm y (S y)
  have hquad : ‖S y‖ * ‖S y‖ ≤ ‖T‖ * ‖y‖ * ‖S y‖ := by
    have hstep : ‖S y‖ ^ 2 ≤ ‖T‖ * ‖y‖ * ‖S y‖ := by
      calc ‖S y‖ ^ 2 = ‖⟪S y, S y⟫_ℂ‖ := (norm_inner_self (S y)).symm
        _ = ‖⟪y, T (S y)⟫_ℂ‖ := by rw [hy]
        _ ≤ ‖y‖ * ‖T (S y)‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖T‖ * ‖S y‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm (S y)) (norm_nonneg y)
        _ = ‖T‖ * ‖y‖ * ‖S y‖ := by ring
    rwa [pow_two] at hstep
  rcases eq_or_lt_of_le (norm_nonneg (S y)) with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (norm_nonneg T) (norm_nonneg y)
  · exact le_of_mul_le_mul_right hquad hpos

/-- If [S is an adjoint of T](hyp:h), then [S and T have equal norms](goal). -/
theorem norm_eq {T S : V →L[ℂ] V} (h : IsAdjoint T S) : ‖S‖ = ‖T‖ :=
  le_antisymm h.norm_le h.symm.norm_le

/-- If [S is an adjoint of T](hyp:h), then [the squared norm of T is at most the norm
of the composition that applies T first and S second](goal). -/
theorem norm_sq_le_norm_comp {T S : V →L[ℂ] V} (h : IsAdjoint T S) :
    ‖T‖ ^ 2 ≤ ‖S.comp T‖ := by
  refine opNorm_sq_le_of_forall (norm_nonneg (S.comp T)) fun x ↦ ?_
  have hx : ⟪T x, T x⟫_ℂ = ⟪x, S (T x)⟫_ℂ := h x (T x)
  have hcomp : (S.comp T) x = S (T x) := ContinuousLinearMap.comp_apply S T x
  calc ‖T x‖ ^ 2 = ‖⟪T x, T x⟫_ℂ‖ := (norm_inner_self (T x)).symm
    _ = ‖⟪x, S (T x)⟫_ℂ‖ := by rw [hx]
    _ ≤ ‖x‖ * ‖S (T x)‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * ‖(S.comp T) x‖ := by rw [hcomp]
    _ ≤ ‖x‖ * (‖S.comp T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((S.comp T).le_opNorm x) (norm_nonneg x)
    _ = ‖S.comp T‖ * ‖x‖ ^ 2 := by ring

/-- If [S is an adjoint of T](hyp:h), then [the norm of the composition that applies T
first and S second equals the norm of T multiplied by itself](goal).

No completeness of `V` is used anywhere in the proof: the two inequalities come
from Cauchy--Schwarz and from submultiplicativity of the operator norm together
with the isometry of the adjoint. -/
theorem norm_comp_self {T S : V →L[ℂ] V} (h : IsAdjoint T S) :
    ‖S.comp T‖ = ‖T‖ * ‖T‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := norm_comp_le_mul S T
      _ = ‖T‖ * ‖T‖ := by rw [h.norm_eq]
  · have hsq := h.norm_sq_le_norm_comp
    rwa [pow_two] at hsq

-- keep: Preserve norm_mul_self as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [S is an adjoint of T](hyp:h), then [the norm of the operator product S times T
equals the norm of T multiplied by itself](goal). -/
theorem norm_mul_self {T S : V →L[ℂ] V} (h : IsAdjoint T S) :
    ‖S * T‖ = ‖T‖ * ‖T‖ := by
  rw [mul_eq_comp]
  exact h.norm_comp_self

end IsAdjoint

/-! ## The adjointable operators are closed under the ⋆-algebra operations

Each lemma both witnesses closure and computes the adjoint. -/

/-- [The zero operator is its own adjoint](goal). -/
theorem isAdjoint_zero : IsAdjoint (0 : V →L[ℂ] V) 0 := by
  intro x y
  simp

/-- [The identity operator is its own adjoint](goal). -/
@[simp] theorem isAdjoint_id : IsAdjoint (ContinuousLinearMap.id ℂ V)
    (ContinuousLinearMap.id ℂ V) := by
  intro x y
  rfl

/-- [The multiplicative identity in the algebra of bounded complex linear operators is
its own adjoint](goal). -/
theorem isAdjoint_one : IsAdjoint (1 : V →L[ℂ] V) 1 :=
  isAdjoint_id

/-- If [S₁ is an adjoint of T₁](hyp:h₁) and [S₂ is an adjoint of T₂](hyp:h₂), then
[S₁ plus S₂ is an adjoint of T₁ plus T₂](goal). -/
theorem IsAdjoint.add {T₁ S₁ T₂ S₂ : V →L[ℂ] V} (h₁ : IsAdjoint T₁ S₁)
    (h₂ : IsAdjoint T₂ S₂) : IsAdjoint (T₁ + T₂) (S₁ + S₂) := by
  intro x y
  have hx : (T₁ + T₂) x = T₁ x + T₂ x := rfl
  have hy : (S₁ + S₂) y = S₁ y + S₂ y := rfl
  rw [hx, hy, inner_add_left, inner_add_right, h₁ x y, h₂ x y]

/-- If [S is an adjoint of T](hyp:h), then [the negative of S is an adjoint of the
negative of T](goal). -/
theorem IsAdjoint.neg {T S : V →L[ℂ] V} (h : IsAdjoint T S) :
    IsAdjoint (-T) (-S) := by
  intro x y
  have hx : (-T) x = -(T x) := rfl
  have hy : (-S) y = -(S y) := rfl
  rw [hx, hy, inner_neg_left, inner_neg_right, h x y]

/-- If [S₁ is an adjoint of T₁](hyp:h₁) and [S₂ is an adjoint of T₂](hyp:h₂), then
[S₁ minus S₂ is an adjoint of T₁ minus T₂](goal). -/
theorem IsAdjoint.sub {T₁ S₁ T₂ S₂ : V →L[ℂ] V} (h₁ : IsAdjoint T₁ S₁)
    (h₂ : IsAdjoint T₂ S₂) : IsAdjoint (T₁ - T₂) (S₁ - S₂) := by
  have hsubT : T₁ - T₂ = T₁ + (-T₂) := by rw [sub_eq_add_neg]
  have hsubS : S₁ - S₂ = S₁ + (-S₂) := by rw [sub_eq_add_neg]
  rw [hsubT, hsubS]
  exact h₁.add h₂.neg

/-- If [S is an adjoint of T](hyp:h), then for every complex scalar c, [the complex
conjugate of c times S is an adjoint of c times T](goal). -/
theorem IsAdjoint.smul {T S : V →L[ℂ] V} (h : IsAdjoint T S) (c : ℂ) :
    IsAdjoint (c • T) ((starRingEnd ℂ c) • S) := by
  intro x y
  have hx : (c • T) x = c • T x := rfl
  have hy : ((starRingEnd ℂ c) • S) y = (starRingEnd ℂ c) • S y := rfl
  rw [hx, hy, inner_smul_left, inner_smul_right, h x y]

/-- If [S₁ is an adjoint of T₁](hyp:h₁) and [S₂ is an adjoint of T₂](hyp:h₂), then
[the composition applying S₁ first and S₂ second is an adjoint of the composition applying
T₂ first and T₁ second](goal). -/
theorem IsAdjoint.comp {T₁ S₁ T₂ S₂ : V →L[ℂ] V} (h₁ : IsAdjoint T₁ S₁)
    (h₂ : IsAdjoint T₂ S₂) : IsAdjoint (T₁.comp T₂) (S₂.comp S₁) := by
  intro x y
  have hx : (T₁.comp T₂) x = T₁ (T₂ x) := ContinuousLinearMap.comp_apply T₁ T₂ x
  have hy : (S₂.comp S₁) y = S₂ (S₁ y) := ContinuousLinearMap.comp_apply S₂ S₁ y
  rw [hx, hy, h₁ (T₂ x) y, h₂ x (S₁ y)]

/-- If [S₁ is an adjoint of T₁](hyp:h₁) and [S₂ is an adjoint of T₂](hyp:h₂), then
[the product S₂ times S₁ is an adjoint of the product T₁ times T₂](goal). -/
theorem IsAdjoint.mul {T₁ S₁ T₂ S₂ : V →L[ℂ] V} (h₁ : IsAdjoint T₁ S₁)
    (h₂ : IsAdjoint T₂ S₂) : IsAdjoint (T₁ * T₂) (S₂ * S₁) := by
  rw [mul_eq_comp, mul_eq_comp]
  exact h₁.comp h₂

-- keep: Preserve isAdjoint_algebraMap as public API of the recorded Sauers proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- For every complex scalar c, [the operator multiplying each vector by the complex
conjugate of c is an adjoint of the operator multiplying each vector by c](goal). -/
theorem isAdjoint_algebraMap (c : ℂ) :
    IsAdjoint (algebraMap ℂ (V →L[ℂ] V) c)
      (algebraMap ℂ (V →L[ℂ] V) (starRingEnd ℂ c)) := by
  have hc : algebraMap ℂ (V →L[ℂ] V) c = c • (1 : V →L[ℂ] V) :=
    Algebra.algebraMap_eq_smul_one c
  have hc' : algebraMap ℂ (V →L[ℂ] V) (starRingEnd ℂ c)
      = (starRingEnd ℂ c) • (1 : V →L[ℂ] V) :=
    Algebra.algebraMap_eq_smul_one _
  rw [hc, hc']
  exact isAdjoint_one.smul c

end CStarTensor
end GroupApproximation
