/-
Adapted from SauersML/group-approximation at b4cbab68177c23556f0db49f8a45a431729f6e23.
Released under Apache 2.0; the upstream LICENSE is preserved alongside this port.
Original file: GroupApproximation/Analysis/CStarTensorProductSpatial.lean
Modified 2026-11-11: paper-local imports and Lean 4.33 module exposure; source hypotheses retained.
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.Sauers.Analysis.CStarTensorProductSpatialCore

@[expose] public section
namespace GroupApproximation
namespace CStarTensor
open scoped InnerProductSpace TensorProduct
universe u v w x
variable {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
/-! ## Non-degeneracy: the product representation is faithful

Everything in this section is algebra.  No completeness, no states, no GNS, no
continuity of slice maps: the vector functionals `a ↦ ⟪ξ', π a ξ⟫` already
separate the points of `A` as soon as `π.hom` is injective, and separation plus
a Hamel basis on one factor is enough.  See the analysis in the module
docstring for why this is much cheaper than the roadmap's Stage A. -/

section Injectivity

/-! ### Vector functionals

These need a ⋆-representation, hence `StarRing`, but no `StarModule`; they are
given their own minimal variable block rather than inheriting the file's, so
that no unused section variable is auto-included. -/

section VecFunctional

variable {M : Type u} [Ring M] [StarRing M] [Algebra ℂ M]
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For [an adjoint-preserving operator representation](hyp:π), [an input vector](hyp:ξ),
and [a vector against which to take inner products](hyp:ξ'), define [the complex linear
vector functional](goal) by [pairing the latter vector with the represented element
acting on the input vector](step:1), with [additivity](step:2) and
[compatibility with complex scalar multiplication](step:3).

The inner product is taken with the representation's value in the *second*
argument, because Mathlib's `inner` is conjugate-linear in the first: written
the other way round this would be conjugate-linear in `a` and would not be a
`ℂ`-linear functional at all. -/
noncomputable def vecFunctional (π : StarRep M E) (ξ ξ' : E) : M →ₗ[ℂ] ℂ where
  toFun a := ⟪ξ', π.hom a ξ⟫_ℂ
  map_add' a b := by
    simp only [map_add, add_apply, inner_add_right]
  map_smul' r a := by
    simp only [map_smul, smul_apply, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]

/-- [The vector functional at an algebra element is the inner product of the testing
vector with the represented element acting on the input vector](goal). -/
@[simp] theorem vecFunctional_apply (π : StarRep M E) (ξ ξ' : E) (a : M) :
    vecFunctional π ξ ξ' a = ⟪ξ', π.hom a ξ⟫_ℂ := rfl

/-- If [an operator representation is injective](hyp:hπ) and [all its vector
functionals vanish at an algebra element](hyp:h), then [that element is zero](goal). -/
theorem eq_zero_of_forall_vecFunctional_eq_zero (π : StarRep M E)
    (hπ : Function.Injective π.hom) {a : M}
    (h : ∀ ξ ξ' : E, vecFunctional π ξ ξ' a = 0) : a = 0 := by
  have hz : π.hom a = 0 := by
    refine ContinuousLinearMap.ext fun ξ => ?_
    show π.hom a ξ = 0
    exact inner_self_eq_zero.mp (h ξ (π.hom a ξ))
  have hzz : π.hom a = π.hom 0 := by rw [hz, map_zero]
  exact hπ hzz

end VecFunctional

/-! ### Slices

Pure linear algebra: no ⋆-structure and no topology anywhere below, so these
are stated for bare `ℂ`-vector spaces.  They specialise to `A` and `B` because
`Ring` plus `Algebra ℂ` supplies `AddCommGroup` and `Module ℂ`. -/

section Slices

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Given [a complex linear functional on the first vector space](hyp:φ), define
[the linear slice map from the tensor product to the second vector space, which
sends an elementary tensor to the functional's value on its first factor times
its second factor](goal). -/
noncomputable def sliceRight (φ : V →ₗ[ℂ] ℂ) : (V ⊗[ℂ] W) →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id

/-- [Slicing an elementary tensor along a functional on the first factor gives the
functional's value on that factor multiplied by the second factor](goal). -/
@[simp] theorem sliceRight_tmul (φ : V →ₗ[ℂ] ℂ) (a : V) (b : W) :
    sliceRight φ (a ⊗ₜ[ℂ] b) = φ a • b := by
  simp only [sliceRight, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

/-- Given [a basis of the second vector space](hyp:c) and [an index of that basis](hyp:j),
define [the linear coordinate slice from the tensor product to the first vector space,
which multiplies the first factor of an elementary tensor by the selected coordinate
of its second factor](goal). -/
noncomputable def coordSlice {κ : Type*} (c : Module.Basis κ ℂ W) (j : κ) :
    (V ⊗[ℂ] W) →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ LinearMap.lTensor V (c.coord j)

/-- [The coordinate slice of an elementary tensor is its first factor multiplied
by the selected basis coordinate of its second factor](goal). -/
@[simp] theorem coordSlice_tmul {κ : Type*} (c : Module.Basis κ ℂ W) (j : κ)
    (a : V) (b : W) : coordSlice c j (a ⊗ₜ[ℂ] b) = c.repr b j • a := by
  simp only [coordSlice, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    Module.Basis.coord_apply]

/-- [Taking a basis coordinate after slicing a tensor along a functional on its first
factor gives the same scalar as applying that functional to the corresponding
coordinate slice on its second factor](goal). -/
theorem coord_sliceRight {κ : Type*} (c : Module.Basis κ ℂ W) (j : κ)
    (φ : V →ₗ[ℂ] ℂ) (y : V ⊗[ℂ] W) :
    c.coord j (sliceRight φ y) = φ (coordSlice c j y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      simp only [sliceRight_tmul, coordSlice_tmul, map_smul, Module.Basis.coord_apply,
        smul_eq_mul]
      exact mul_comm _ _
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-! ### The one linear-algebra fact this turns on

Pure linear algebra over a field, and the only step of the faithfulness proof
that is not bookkeeping.  It is short because Mathlib supplies both halves:
`Module.Basis.tensorProduct` makes `b i ⊗ₜ c j` a basis of `V ⊗[ℂ] W`, and
`Module.Basis.forall_coord_eq_zero_iff` says a vector with all coordinates zero is
zero.  All that has to be checked is that the `(i, j)` coordinate functional of
that basis *is* the composite of the two slices, which is an identity on
elementary tensors extended by additivity. -/

/-- [A tensor's coordinate at a pair of basis indices equals the first basis's
coordinate of the tensor's coordinate slice at the second basis index](goal). -/
theorem tensorProduct_coord_apply {ι κ : Type*} (b : Module.Basis ι ℂ V)
    (c : Module.Basis κ ℂ W) (i : ι) (j : κ) (y : V ⊗[ℂ] W) :
    (b.tensorProduct c).coord (i, j) y = b.coord i (coordSlice c j y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a β =>
      rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, coordSlice_tmul,
        map_smul, Module.Basis.coord_apply]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- If [every coordinate slice of a tensor along a basis of the second factor
is zero](hyp:h), then [the tensor is zero](goal).

No topology and no analysis: the basis of `V` is an arbitrary Hamel basis,
supplied by `Module.Basis.ofVectorSpace`. -/
theorem eq_zero_of_forall_coordSlice_eq_zero {κ : Type*} (c : Module.Basis κ ℂ W)
    {x : V ⊗[ℂ] W} (h : ∀ j : κ, coordSlice c j x = 0) : x = 0 := by
  classical
  refine ((Module.Basis.ofVectorSpace ℂ V).tensorProduct c).forall_coord_eq_zero_iff.mp ?_
  rintro ⟨i, j⟩
  rw [tensorProduct_coord_apply (Module.Basis.ofVectorSpace ℂ V) c i j x, h j, map_zero]

end Slices

/-! ### Matrix coefficients of the product representation

From here on the full variable block is needed: these statements mention
`spatialHom`, and through `spatialRep` the ⋆-structure really is in play. -/

section Faithful

-- No local `variable` block: these statements mention `spatialHom`, so they
-- want exactly the file-level variables declared at the top of this file.
-- Re-declaring them here would shadow rather than reuse them.

omit [StarModule ℂ A] [StarModule ℂ B] in
/-- [The inner product of a testing elementary tensor with the product representation
of an algebra tensor acting on an input elementary tensor equals the second
representation's vector functional applied to the slice of the algebra tensor
along the first representation's vector functional](goal).

(`spatialHom` needs no `StarModule`; only `spatialRep` does, so those two
section variables are omitted here as they are on `spatialHom_tmul`.) -/
theorem inner_spatialHom_apply (π : StarRep A H) (ρ : StarRep B K)
    (ξ ξ' : H) (η η' : K) (x : A ⊗[ℂ] B) :
    ⟪(ξ' ⊗ₜ[ℂ] η' : H ⊗[ℂ] K), spatialHom π ρ x (ξ ⊗ₜ[ℂ] η)⟫_ℂ
      = vecFunctional ρ η η' (sliceRight (vecFunctional π ξ ξ') x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      rw [spatialHom_tmul, TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
        sliceRight_tmul]
      -- `smul_apply` and `inner_smul_right` are deliberately absent: the
      -- linter reports them as never firing, so `map_smul` is already
      -- reaching the normal form on its own.  Needing a fact and needing a
      -- `simp only` entry for it are different things.
      simp only [vecFunctional_apply, map_smul, smul_eq_mul]
  | add x y hx hy =>
      rw [map_add, add_apply, inner_add_right, hx, hy,
        map_add, map_add]

/-! ### Faithfulness -/

omit [StarModule ℂ A] [StarModule ℂ B] in
/-- If [the first adjoint-preserving operator representation is injective](hyp:hπ)
and [the second such representation is injective](hyp:hρ), then [their product
representation on the tensor product is injective](goal).

This discharges the hypothesis of `spatialNorm_isCStarNorm_of_injective`, which
until now had to be assumed, and it replaces it by the natural condition that
each factor be faithfully represented.

The argument, in four steps.  Suppose `spatialHom π ρ x = 0`.

1. Every matrix coefficient vanishes, so by `inner_spatialHom_apply` the
   `ρ`-vector functionals all kill `sliceRight (vecFunctional π ξ ξ') x`.
2. Those functionals separate the points of `B`
   (`eq_zero_of_forall_vecFunctional_eq_zero`), so that slice is `0`, for
   every `ξ, ξ'`.
3. Apply a basis coordinate and move it across `coord_sliceRight`: every
   `π`-vector functional kills `coordSlice c j x`, so that is `0` too, for
   every `j`.
4. `eq_zero_of_forall_coordSlice_eq_zero` turns the vanishing of all
   coordinate slices into `x = 0`. -/
theorem spatialHom_injective (π : StarRep A H) (ρ : StarRep B K)
    (hπ : Function.Injective π.hom) (hρ : Function.Injective ρ.hom) :
    Function.Injective (spatialHom π ρ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  set c := Module.Basis.ofVectorSpace ℂ B
  -- Steps 1 and 2: every first-variable slice vanishes.
  have hslice : ∀ ξ ξ' : H, sliceRight (vecFunctional π ξ ξ') x = 0 := by
    intro ξ ξ'
    refine eq_zero_of_forall_vecFunctional_eq_zero ρ hρ ?_
    intro η η'
    rw [← inner_spatialHom_apply π ρ ξ ξ' η η' x, hx]
    simp
  -- Step 3: every second-variable coordinate slice vanishes.
  have hcoord : ∀ j, coordSlice c j x = 0 := by
    intro j
    refine eq_zero_of_forall_vecFunctional_eq_zero π hπ ?_
    intro ξ ξ'
    rw [← coord_sliceRight c j (vecFunctional π ξ ξ') x, hslice ξ ξ']
    simp
  -- Step 4.
  exact eq_zero_of_forall_coordSlice_eq_zero c hcoord

/-- If [the first adjoint-preserving operator representation is injective](hyp:hπ)
and [the second such representation is injective](hyp:hρ), then [the spatial
seminorm associated with this pair is a C⋆-norm](goal).

This is `spatialNorm_isCStarNorm_of_injective` with its hypothesis discharged
by `spatialHom_injective`.

**What this does and does not buy.**  It converts the lane's *conditional*
C⋆-norm into an unconditional one **for a fixed pair `(π, ρ)`**.  It says
nothing whatever about canonicity: the norm still depends on the chosen pair,
independence of that choice is Takesaki's theorem, and until that is proved the
norm must not be written `‖·‖_min`.  In particular this is **not** progress on
the manuscript's exactness row, which needs `⊗_min` and a noncommutative
C⋆-quotient before it is even statable.  See `CStarExactness.lean`. -/
theorem spatialNorm_isCStarNorm (π : StarRep A H) (ρ : StarRep B K)
    (hπ : Function.Injective π.hom) (hρ : Function.Injective ρ.hom) :
    IsCStarNorm (spatialNorm π ρ) :=
  spatialNorm_isCStarNorm_of_injective π ρ (spatialHom_injective π ρ hπ hρ)

end Faithful

end Injectivity

end CStarTensor
end GroupApproximation
