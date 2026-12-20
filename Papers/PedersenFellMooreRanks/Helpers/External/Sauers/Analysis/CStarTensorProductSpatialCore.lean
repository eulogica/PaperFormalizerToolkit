/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarTensorProductSpatial.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarTensorProductSeminorm
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The spatial (minimal) C⋆-norm on an algebraic tensor product

## What this file constructs

Given ⋆-representations `π` of a complex ⋆-algebra `A` on an inner product
space `H` and `ρ` of `B` on `K`, this file builds the **product
representation** of the algebraic tensor product `A ⊗[ℂ] B` on `H ⊗[ℂ] K`,
sending `a ⊗ₜ b` to `S ↦ π a ⊗ ρ b`, and shows that it is again a
⋆-representation by adjointable operators.  Combining with
`StarRep.isCStarSeminorm` from `CStarTensorProductSeminorm.lean`, the
**spatial seminorm**

  `‖x‖_{π,ρ} = ‖(π ⊗ ρ)(x)‖`

is a C⋆-seminorm on `A ⊗[ℂ] B`, and a C⋆-norm when the product representation
is faithful.  It is also proved to be a **cross norm** on elementary tensors:
`‖a ⊗ₜ b‖_{π,ρ} = ‖π a‖ * ‖ρ b‖`, via the equality `‖S ⊗ T‖ = ‖S‖ * ‖T‖`
(`norm_mapL`), which Mathlib states only as an inequality.

No completeness of `H` or `K` is used, so nothing here needs a Hilbert-space
tensor product: the operator algebra lives on the *algebraic* tensor product,
which by `Mathlib/Analysis/InnerProductSpace/TensorProduct.lean` is an inner
product space in its own right.  See `CStarTensorProduct.lean` for the full
roadmap and for what this does *not* achieve --- namely independence of the
norm from the chosen pair of representations, which is Takesaki's theorem and
is what would make `⊗_min` canonical.

## What Mathlib supplies, and what it does not

The pinned revision does have, in
`Mathlib/Analysis/InnerProductSpace/TensorProduct.lean`, the inner product
space structure on `E ⊗[𝕜] F` with `⟪a ⊗ₜ b, c ⊗ₜ d⟫ = ⟪a, c⟫ * ⟪b, d⟫`, the
continuous map `TensorProduct.mapL`, and `norm_mapL_le : ‖mapL f g‖ ≤ ‖f‖ ‖g‖`;
and in `Mathlib/Algebra/Star/TensorProduct.lean` and
`Mathlib/RingTheory/TensorProduct/Basic.lean` the full ⋆-ring structure on
`A ⊗[R] B` with `star (a ⊗ₜ b) = star a ⊗ₜ star b`.  It does **not** have: the
adjoint of `mapL f g`, the reverse inequality `‖S‖ ‖T‖ ≤ ‖mapL S T‖`, any
C⋆-norm on a tensor product, or the minimal tensor product itself.

The first two are supplied here outright.  The third is supplied **only as a
C⋆-seminorm**: `spatialNorm_isCStarSeminorm` is unconditional, but
`spatialNorm_isCStarNorm_of_injective` assumes `Function.Injective (spatialHom
π ρ)`, and **nothing in this repository discharges that hypothesis** --- see
the analysis at the end of this docstring.  The fourth is not supplied at all.

## Contents

* `isAdjoint_mapL` --- `mapL S' T'` is an adjoint of `mapL S T`.
* `norm_mapL` --- `‖mapL S T‖ = ‖S‖ * ‖T‖`.
* `rTensorAlgHom`, `lTensorAlgHom` --- amplification as algebra maps.
* `spatialHom`, `spatialRep` --- the product representation.
* `spatialNorm`, `spatialNorm_isCStarSeminorm`, `spatialNorm_tmul`,
  `spatialNorm_isCStarNorm_of_injective`.

## The hypothesis that used to be undischarged --- now discharged

`spatialNorm_isCStarNorm_of_injective` assumes `Function.Injective (spatialHom
π ρ)`.  That hypothesis is **now proved**, as `spatialHom_injective`, from the
natural condition that each factor be faithfully represented; the unconditional
consequence is `spatialNorm_isCStarNorm`.  Previously nothing in this
repository established it and non-degeneracy was known only on **elementary**
tensors (`CStarTensorProductConcrete.spatialNorm_tmul_ne_zero`), so the lane
delivered a C⋆-seminorm unconditionally and a C⋆-norm only conditionally.

The rest of this section is kept because the *reason* it was cheap is worth
recording, and because the roadmap in `CStarTensorProduct.lean` still budgets
it wrongly.

**The roadmap's Stage A overestimates this step.**  It says full faithfulness
"requires states on a C⋆-algebra and the fact that they separate points
(Mathlib has `GelfandNaimarkSegal`)", and budgets ~800 lines.  That is the cost
of the *analytic* slice maps --- the ones that must be shown continuous for the
minimal norm, which is what Takesaki's theorem needs.  **Mere injectivity of
`spatialHom π ρ` on the algebraic tensor product needs no states, no GNS and no
continuity**: the vector functionals already separate points.

**The argument.**  Suppose `π.hom` and `ρ.hom` are injective and
`spatialHom π ρ x = 0`.

1. *The vector functionals separate points.*  For `a ≠ 0`, injectivity gives
   `π.hom a ≠ 0`, so `π.hom a ξ ≠ 0` for some `ξ`; taking `ξ' = π.hom a ξ`
   makes `⟪π.hom a ξ, ξ'⟫ = ‖π.hom a ξ‖² ≠ 0`.  Likewise for `ρ`.
2. *Matrix coefficients of the product representation factor.*  For fixed
   `ξ, ξ', η, η'` let `Φ : A ⊗[ℂ] B →ₗ[ℂ] ℂ` be `TensorProduct.lift` of the
   bilinear map `(a, b) ↦ ⟪π.hom a ξ, ξ'⟫ * ⟪ρ.hom b η, η'⟫`.  Then
   `⟪spatialHom π ρ x (ξ ⊗ₜ η), ξ' ⊗ₜ η'⟫ = Φ x`, by
   `TensorProduct.induction_on` on `x` using `TensorProduct.inner_tmul` and
   `TensorProduct.mapL_tmul`.  Hence `Φ x = 0` for all four vectors.
3. *Kill the first slice.*  Because the `ρ`-vector functionals separate the
   points of `B`, vanishing for every `η, η'` forces the slice
   `sliceRight (vecFunctional π ξ ξ') x` to be `0`, for every `ξ, ξ'`.
4. *Collapse.*  Apply a basis coordinate of `B` and move it across
   `coord_sliceRight`; the `π`-vector functionals then kill `coordSlice c j x`,
   so that is `0` for every `j`, and
   `eq_zero_of_forall_coordSlice_eq_zero` gives `x = 0`.

**The one linear-algebra fact.**  Step 4's last move is the only step that is
not bookkeeping, and Mathlib supplies both halves of it:
`Module.Basis.tensorProduct` makes `b i ⊗ₜ c j` a basis of `A ⊗[ℂ] B`, and
`Module.Basis.forall_coord_eq_zero_iff` (`LinearAlgebra/Basis/Defs.lean:670`) says a
vector all of whose coordinates vanish is zero.  What has to be checked is only
that the `(i, j)` coordinate functional of that basis *is* the composite of the
two slices (`tensorProduct_coord_apply`), an identity on elementary tensors
extended by additivity.

An earlier draft of this analysis routed the same step through
`TensorProduct.finsuppRight` and a transport along `c.repr`.  That works too,
but it is strictly more plumbing --- it drags in the `R S M N ι` scalar-tower
signature of `finsuppRight` --- and the `Module.Basis.tensorProduct` route above needs
no transport at all.

**Verdict: it was closable at this Mathlib pin, and it is now closed.**  Every
ingredient was present: `Module.Basis.ofVectorSpace`
(`LinearAlgebra/Basis/VectorSpace.lean:150`), `Module.Basis.tensorProduct` and
`Module.Basis.tensorProduct_repr_tmul_apply`
(`LinearAlgebra/TensorProduct/Basis.lean:38,55`),
`Module.Basis.forall_coord_eq_zero_iff`, `TensorProduct.lid`/`rid`, and
`TensorProduct.inner_tmul`
(`Analysis/InnerProductSpace/TensorProduct.lean:69`).  **No literature input
and no analysis** --- in particular no states, no GNS, and no continuity.

**What it would still not give.**  Independence of the norm from `(π, ρ)` is
untouched by the above: that is Takesaki's theorem.  (It has since been
proved downstream: for faithful pairs on complete Hilbert spaces the spatial
norm equals the canonical minimal norm,
`CStarTakesakiIdentification.spatialNorm_eq_minTensorNorm`; this file's own
content remains exactly the fixed-pair construction.)  On its own this
repair upgrades the lane from "a conditional C⋆-norm attached to a chosen
pair" to "a C⋆-norm attached to a chosen pair", and **does not** make
C⋆-exactness statable.  See `CStarExactness.lean`.

## Manuscript status

Infrastructure; certifies no manuscript step.  The exactness and nuclearity
rows remain **MISSING**.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace TensorProduct

universe u v w x

variable {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-! ## Adjoints of tensor products of operators -/

/-- If [S′ is an adjoint of S](hyp:hS) and [T′ is an adjoint of T](hyp:hT), then
[the tensor product of S′ and T′ is an adjoint of the tensor product of S and T](goal). -/
theorem isAdjoint_mapL {S S' : H →L[ℂ] H} {T T' : K →L[ℂ] K}
    (hS : IsAdjoint S S') (hT : IsAdjoint T T') :
    IsAdjoint (TensorProduct.mapL S T) (TensorProduct.mapL S' T') := by
  have key : ∀ (a : H) (b : K) (v : H ⊗[ℂ] K),
      ⟪TensorProduct.mapL S T (a ⊗ₜ[ℂ] b), v⟫_ℂ
        = ⟪(a ⊗ₜ[ℂ] b : H ⊗[ℂ] K), TensorProduct.mapL S' T' v⟫_ℂ := by
    intro a b v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
        rw [TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
          TensorProduct.inner_tmul, TensorProduct.inner_tmul, hS a c, hT b d]
    | add v₁ v₂ h₁ h₂ =>
        rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
  intro u v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact key a b v
  | add u₁ u₂ h₁ h₂ =>
      rw [map_add, inner_add_left, inner_add_left, h₁, h₂]

/-! ## The norm of a tensor product of operators

Mathlib proves `‖mapL S T‖ ≤ ‖S‖ * ‖T‖`.  The reverse inequality is what makes
the spatial norm a *cross* norm, and it is proved here by cancelling the two
factors one at a time. -/

/-- If `‖S ξ‖ * d ≤ c * ‖ξ‖` for every `ξ`, then `‖S‖ * d ≤ c`.  The point is
the degenerate case `d = 0`, where no cancellation is available. -/
private theorem opNorm_mul_le_of_forall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (S : E →L[ℂ] F)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ξ : E, ‖S ξ‖ * d ≤ c * ‖ξ‖) :
    ‖S‖ * d ≤ c := by
  rcases eq_or_lt_of_le hd with hz | hpos
  · rw [← hz, mul_zero]
    exact hc
  · have hbound : ∀ ξ : E, ‖S ξ‖ ≤ (c / d) * ‖ξ‖ := by
      intro ξ
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact h ξ
    have hSle : ‖S‖ ≤ c / d :=
      S.opNorm_le_bound (div_nonneg hc (le_of_lt hpos)) hbound
    rwa [le_div_iff₀ hpos] at hSle

/-- [The operator norm of the tensor product of S and T equals the product of their
operator norms](goal). -/
theorem norm_mapL (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    ‖TensorProduct.mapL S T‖ = ‖S‖ * ‖T‖ := by
  refine le_antisymm (TensorProduct.norm_mapL_le S T) ?_
  -- `opNorm_nonneg`, not `norm_nonneg`: `H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K` carries two
  -- `Norm` instances (`SeminormedAddGroup.toNorm` and
  -- `ContinuousLinearMap.hasOpNorm`) and Lean will not unify them, so the
  -- lemma has to be the one stated at the operator norm.
  have hCnn : (0 : ℝ) ≤ ‖TensorProduct.mapL S T‖ :=
    (TensorProduct.mapL S T).opNorm_nonneg
  have hpt : ∀ (ξ : H) (η : K),
      ‖S ξ‖ * ‖T η‖ ≤ ‖TensorProduct.mapL S T‖ * (‖ξ‖ * ‖η‖) := by
    intro ξ η
    have h2 := (TensorProduct.mapL S T).le_opNorm (ξ ⊗ₜ[ℂ] η)
    simp only [TensorProduct.mapL_tmul, TensorProduct.norm_tmul] at h2
    exact h2
  have step1 : ∀ η : K, ‖S‖ * ‖T η‖ ≤ ‖TensorProduct.mapL S T‖ * ‖η‖ := by
    intro η
    refine opNorm_mul_le_of_forall S (mul_nonneg hCnn (norm_nonneg η))
      (norm_nonneg (T η)) ?_
    intro ξ
    calc ‖S ξ‖ * ‖T η‖
        ≤ ‖TensorProduct.mapL S T‖ * (‖ξ‖ * ‖η‖) := hpt ξ η
      _ = ‖TensorProduct.mapL S T‖ * ‖η‖ * ‖ξ‖ := by ring
  have step2 : ‖T‖ * ‖S‖ ≤ ‖TensorProduct.mapL S T‖ := by
    refine opNorm_mul_le_of_forall T hCnn S.opNorm_nonneg ?_
    intro η
    calc ‖T η‖ * ‖S‖ = ‖S‖ * ‖T η‖ := mul_comm _ _
      _ ≤ ‖TensorProduct.mapL S T‖ * ‖η‖ := step1 η
  calc ‖S‖ * ‖T‖ = ‖T‖ * ‖S‖ := mul_comm _ _
    _ ≤ ‖TensorProduct.mapL S T‖ := step2

/-! ## Amplification as algebra homomorphisms -/

variable (K) in
/-- For [the second inner product space K](hyp:K), the [complex-linear amplification
map](goal) sends each operator on H to its tensor product with the identity on K. -/
noncomputable def rTensorₗ :
    (H →L[ℂ] H) →ₗ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) where
  toFun S := S.rTensor K
  map_add' S S' := by simp
  map_smul' c S := by simp

variable (H) in
/-- For [the first inner product space H](hyp:H), the [complex-linear amplification
map](goal) sends each operator on K to the identity on H tensored with that operator. -/
noncomputable def lTensorₗ :
    (K →L[ℂ] K) →ₗ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) where
  toFun T := T.lTensor H
  map_add' T T' := by simp
  map_smul' c T := by simp

variable (K) in
/-- For [the second inner product space K](hyp:K), the [amplification homomorphism of
complex algebras](goal) sends each operator on H to its tensor product with the identity on K. -/
noncomputable def rTensorAlgHom :
    (H →L[ℂ] H) →ₐ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) :=
  AlgHom.ofLinearMap (rTensorₗ K)
    (by
      show (1 : H →L[ℂ] H).rTensor K = 1
      simp)
    (fun S S' => by
      show (S * S').rTensor K = S.rTensor K * S'.rTensor K
      rw [ContinuousLinearMap.rTensor_mul])

variable (H) in
/-- For [the first inner product space H](hyp:H), the [amplification homomorphism of
complex algebras](goal) sends each operator on K to the identity on H tensored with that operator. -/
noncomputable def lTensorAlgHom :
    (K →L[ℂ] K) →ₐ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) :=
  AlgHom.ofLinearMap (lTensorₗ H)
    (by
      show (1 : K →L[ℂ] K).lTensor H = 1
      simp)
    (fun T T' => by
      show (T * T').lTensor H = T.lTensor H * T'.lTensor H
      rw [ContinuousLinearMap.lTensor_mul])

/-- [The first amplification homomorphism sends S to its tensor product with the identity
on K](goal). -/
@[simp] theorem rTensorAlgHom_apply (S : H →L[ℂ] H) :
    rTensorAlgHom K S = S.rTensor K := rfl

/-- [The second amplification homomorphism sends T to the identity on H tensored with
T](goal). -/
@[simp] theorem lTensorAlgHom_apply (T : K →L[ℂ] K) :
    lTensorAlgHom H T = T.lTensor H := rfl

/-- [Applying S to the first tensor factor commutes with applying T to the second tensor
factor](goal). -/
theorem commute_rTensor_lTensor (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    Commute (S.rTensor K) (T.lTensor H) := by
  show S.rTensor K * T.lTensor H = T.lTensor H * S.rTensor K
  refine ContinuousLinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      show (S.rTensor K) ((T.lTensor H) (u ⊗ₜ[ℂ] v))
        = (T.lTensor H) ((S.rTensor K) (u ⊗ₜ[ℂ] v))
      rw [ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.rTensor_tmul,
        ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.lTensor_tmul]
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-! ## The product representation and the spatial norm -/

/-- From [a star representation π of A on H](hyp:π) and [a star representation ρ of B on
K](hyp:ρ), the [product algebra homomorphism](goal) represents the algebraic tensor product
of A and B on the tensor product of H and K, sending an elementary tensor to the tensor
product of the represented operators. -/
noncomputable def spatialHom (π : StarRep A H) (ρ : StarRep B K) :
    (A ⊗[ℂ] B) →ₐ[ℂ] ((H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K)) :=
  Algebra.TensorProduct.lift
    ((rTensorAlgHom K).comp π.hom)
    ((lTensorAlgHom H).comp ρ.hom)
    (fun a b => commute_rTensor_lTensor (π.hom a) (ρ.hom b))

omit [StarModule ℂ A] [StarModule ℂ B] in
/-- [The product representation sends the elementary tensor of a and b to the tensor
product of the operator representing a under π and the operator representing b under ρ](goal). -/
@[simp] theorem spatialHom_tmul (π : StarRep A H) (ρ : StarRep B K)
    (a : A) (b : B) :
    spatialHom π ρ (a ⊗ₜ[ℂ] b) = TensorProduct.mapL (π.hom a) (ρ.hom b) := rfl

/-- From [a star representation π of A on H](hyp:π) and [a star representation ρ of B on
K](hyp:ρ), the [product star representation](goal) acts on the tensor product of H and K
by tensoring the operators representing the two factors, with the star operation represented
by adjoints. -/
noncomputable def spatialRep (π : StarRep A H) (ρ : StarRep B K) :
    StarRep (A ⊗[ℂ] B) (H ⊗[ℂ] K) where
  hom := spatialHom π ρ
  isAdjoint_star := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
        simp only [star_zero, map_zero]
        exact isAdjoint_zero
    | tmul a b =>
        rw [TensorProduct.star_tmul, spatialHom_tmul, spatialHom_tmul]
        exact isAdjoint_mapL (π.isAdjoint_star a) (ρ.isAdjoint_star b)
    | add x y hx hy =>
        simp only [star_add, map_add]
        exact hx.add hy

/-- For [a star representation π of A on H](hyp:π) and [a star representation ρ of B on
K](hyp:ρ), the [spatial seminorm](goal) of an algebraic tensor is the operator norm of its
image under their product representation. -/
noncomputable def spatialNorm (π : StarRep A H) (ρ : StarRep B K) :
    (A ⊗[ℂ] B) → ℝ :=
  (spatialRep π ρ).seminorm

/-- [The spatial seminorm of x equals the operator norm of its image under the product
representation associated with π and ρ](goal). -/
@[simp] theorem spatialNorm_apply (π : StarRep A H) (ρ : StarRep B K)
    (x : A ⊗[ℂ] B) : spatialNorm π ρ x = ‖spatialHom π ρ x‖ := rfl

/-- [The spatial seminorm associated with π and ρ satisfies the C-star seminorm axioms](goal).
These include the triangle inequality, submultiplicativity, and the C-star identity. -/
theorem spatialNorm_isCStarSeminorm (π : StarRep A H) (ρ : StarRep B K) :
    IsCStarSeminorm (spatialNorm π ρ) :=
  (spatialRep π ρ).isCStarSeminorm

/-- [The spatial seminorm of the elementary tensor of a and b equals the product of the
operator norms of a represented under π and b represented under ρ](goal).

When `π` and `ρ` are faithful representations of C⋆-algebras on Hilbert
spaces, injective ⋆-homomorphisms of C⋆-algebras are isometric, so the right
side is `‖a‖ * ‖b‖`; that upgrade is not available at this level of
generality, where the target `H →L[ℂ] H` need not be a C⋆-algebra because `H`
need not be complete. -/
theorem spatialNorm_tmul (π : StarRep A H) (ρ : StarRep B K) (a : A) (b : B) :
    spatialNorm π ρ (a ⊗ₜ[ℂ] b) = ‖π.hom a‖ * ‖ρ.hom b‖ := by
  show ‖spatialHom π ρ (a ⊗ₜ[ℂ] b)‖ = ‖π.hom a‖ * ‖ρ.hom b‖
  rw [spatialHom_tmul]
  exact norm_mapL (π.hom a) (ρ.hom b)

/-- If [the product representation associated with π and ρ is injective](hyp:h), then
[their spatial seminorm is a C-star norm](goal).

This is as far as the spatial construction goes without Takesaki's theorem:
the norm is completely constructed and all its C⋆-axioms are proved, but it is
attached to the chosen pair `(π, ρ)`.  Independence of that choice --- which
is what makes `⊗_min` canonical, and what is needed before `A ⊗_min B` can be
written --- is *not* proved here or anywhere in this development. -/
theorem spatialNorm_isCStarNorm_of_injective (π : StarRep A H) (ρ : StarRep B K)
    (h : Function.Injective (spatialHom π ρ)) :
    IsCStarNorm (spatialNorm π ρ) :=
  (spatialRep π ρ).isCStarNorm_of_injective h


end CStarTensor
end GroupApproximation
