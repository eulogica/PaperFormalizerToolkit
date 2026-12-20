/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Basic lemmas about bases

A vector whose coordinates in a basis vanish outside a single index is that one coordinate times
the corresponding basis vector.  This repackages `Module.Basis.repr_symm_single`, which it runs
through in the same direction, for the common situation where what one holds is a bound on the
support rather than an explicit `Finsupp.single`.

The coordinate and linear-map lemmas hold over a semiring of scalars. For a finite integer basis of
an additive group, we also express an additive map in coordinates. A ring homomorphism's values on
an integer basis cannot all vanish when its target is nontrivial. Over a ring in which `2 ≠ 0`, no
basis vector is the negative of a basis vector. For a basis indexed by a sum `ι ⊕ κ`, the linear
maps with prescribed values on the vectors indexed by `κ` are parametrized by their values on the
vectors indexed by `ι`.

## Main results

* `Module.Basis.eq_smul_of_repr_support_subset_singleton`: a vector supported on one coordinate is
  that coordinate times the corresponding basis vector.
* `Module.Basis.intertwines_of_apply`: a linear map that intertwines two endomorphisms on a basis
  intertwines them everywhere.
* `Module.Basis.coord_map_apply`: the coordinates with respect to a basis transported along a
  linear equivalence are the coordinates of the vector transported back.
* `Module.Basis.linearIndependent_coe_basis`: the vectors of a basis of a submodule `U`, viewed in
  the ambient module, are linearly independent.
* `Module.Basis.repr_eq_zero_of_mem_of_notMem`: a vector of a submodule spanned by basis vectors has
  zero coordinate at every basis vector outside the submodule.
* `Module.Basis.linearIndependent_of_repr_eq_single`: a family indexed by a finite set `S` of
  indices, whose `s`-th member has the coordinates of `b s` at the indices in `S`, is linearly
  independent.
* `Module.Basis.apply_eq_sum_repr_zsmul`: an additive map evaluated at a vector is the sum of its
  values on a finite integer basis, weighted by the coordinates.
* `Module.Basis.ringHom_comp_ne_zero`: the values of a ring homomorphism to a nontrivial ring on
  an integer basis do not all vanish.
* `Module.Basis.ne_neg`: over a ring in which `2 ≠ 0`, no basis vector is the negative of a basis
  vector.
* `Module.Basis.constrSumInrEquiv`: the linear maps with prescribed values on the basis vectors
  `b (inr j)` correspond to their values on the basis vectors `b (inl l)`.
-/

public section

namespace Module.Basis

variable {ι K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- If [the coordinates of w in the basis b vanish outside index i](hyp:h), then [w is its
i-th coordinate multiplied by the i-th basis vector](goal). -/
theorem eq_smul_of_repr_support_subset_singleton (b : Module.Basis ι K V) {w : V} {i : ι}
    (h : (b.repr w).support ⊆ {i}) : w = b.repr w i • b i :=
  calc w = b.repr.symm (b.repr w) := (b.repr.symm_apply_apply w).symm
    _ = b.repr.symm (Finsupp.single i (b.repr w i)) :=
        congrArg _ (Finsupp.support_subset_singleton.1 h)
    _ = b.repr w i • b i := b.repr_symm_single i _

-- keep: Preserve repr_map_eq_of_map_basis as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [the linear map f sends each vector of the basis b to the corresponding vector of the
basis c](hyp:hf), then [the coordinates of f applied to x in c equal the coordinates of x in
b](goal). -/
theorem repr_map_eq_of_map_basis
    {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (b : Module.Basis ι R M) (c : Module.Basis ι R N) (f : M →ₗ[R] N)
    (hf : ∀ i, f (b i) = c i) (x : M) : c.repr (f x) = b.repr x := by
  have h : c.repr.toLinearMap ∘ₗ f = b.repr.toLinearMap := by
    apply b.ext
    intro i
    exact (congrArg c.repr (hf i)).trans
      ((c.repr_self i).trans (b.repr_self i).symm)
  exact DFunLike.congr_fun h x

-- keep: Preserve repr_comp_apply_apply as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The k-th coordinate in b of first applying f and then g to the i-th vector of b is the sum,
over the finite intermediate basis c, of the j-th coordinate of f applied to that vector times
the k-th coordinate of g applied to the j-th vector of c](goal).

The order of multiplication also applies over noncommutative semirings. -/
theorem repr_comp_apply_apply {κ W : Type*} [Fintype κ] [AddCommMonoid W] [Module K W]
    (b : Basis ι K V) (c : Basis κ K W) (f : V →ₗ[K] W) (g : W →ₗ[K] V) (i k : ι) :
    b.repr ((g ∘ₗ f) (b i)) k =
      ∑ j, c.repr (f (b i)) j * b.repr (g (c j)) k := by
  conv_lhs => rw [LinearMap.comp_apply, ← c.sum_repr (f (b i))]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]

-- keep: Preserve intertwines_of_apply as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [applying f and then e agrees with applying e and then g on every vector of the basis
b](hyp:h), then [these two compositions agree at every vector x](goal). -/
theorem intertwines_of_apply {W : Type*} [AddCommMonoid W] [Module K W]
    (b : Module.Basis ι K V) (e : V →ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ i, e (f (b i)) = g (e (b i))) (x : V) : e (f x) = g (e x) := by
  have hmap : e.comp f = g.comp e := by
    apply b.ext
    intro i
    simpa only [LinearMap.comp_apply] using h i
  exact LinearMap.congr_fun hmap x

-- keep: Preserve coord_map_apply as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The i-th coordinate of x in the basis obtained by transporting b along the linear
equivalence f equals the i-th coordinate in b of x transported back along the inverse of
f](goal).

Not a simp lemma: simp already unfolds the left side through `Module.Basis.coord_apply`. -/
theorem coord_map_apply {R M M' ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (b : Module.Basis ι R M) (f : M ≃ₗ[R] M') (i : ι) (x : M') :
    (b.map f).coord i x = b.coord i (f.symm x) := by
  simp only [coord_apply, map_repr, LinearEquiv.trans_apply]

-- keep: Preserve linearIndependent_of_repr_eq_single as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [for each s in the finite index set S, the coordinates of the vector v indexed by s,
restricted to S, are one at s and zero at every other index](hyp:hv), then [the family v is
linearly independent over the scalar semiring](goal). -/
theorem linearIndependent_of_repr_eq_single {b : Module.Basis ι K V} {S : Finset ι} {v : S → V}
    (hv : ∀ s : S, ∀ t ∈ S, b.repr (v s) t = Finsupp.single (s : ι) 1 t) :
    LinearIndependent K v := by
  classical
  let π : V →ₗ[K] (S → K) := LinearMap.pi fun t ↦ b.coord t
  have hπ : π ∘ v = fun s ↦ Pi.single s 1 := by
    funext s t
    simp only [Function.comp_apply, π, LinearMap.pi_apply, coord_apply]
    rw [hv s t t.2]
    by_cases hst : t = s
    · simp [hst]
    · rw [Finsupp.single_eq_of_ne (fun h : (t : ι) = s ↦ hst (Subtype.ext h)),
        Pi.single_eq_of_ne hst]
  exact LinearIndependent.of_comp π (hπ ▸ Pi.linearIndependent_single_one S K)

section Submodule

variable {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {U : Submodule R M}

-- keep: Preserve linearIndependent_coe_basis as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The vectors of the basis b of a submodule U remain linearly independent when viewed in
the ambient module](goal). -/
theorem linearIndependent_coe_basis (b : Module.Basis n R U) :
    LinearIndependent R fun i ↦ (b i : M) :=
  b.linearIndependent.map_injOn U.subtype U.injective_subtype.injOn

-- keep: Preserve repr_eq_zero_of_mem_of_notMem as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [S is spanned by the vectors of the basis cb that belong to S](hyp:hS), [the j-th basis
vector does not belong to S](hyp:hj), and [z belongs to S](hyp:hz), then [the j-th coordinate of
z in cb is zero](goal). -/
theorem repr_eq_zero_of_mem_of_notMem (cb : Basis ι R M) {S : Submodule R M}
    (hS : S = Submodule.span R (cb '' {j | cb j ∈ S})) {j : ι} (hj : cb j ∉ S) {z : M}
    (hz : z ∈ S) : cb.repr z j = 0 := by
  by_contra hn
  exact hj ((cb.mem_span_image.mp (hS ▸ hz)) (Finsupp.mem_support_iff.mpr hn))

end Submodule

-- keep: Preserve apply_eq_sum_repr_zsmul as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The value of an additive map f at y is the sum over the finite integer basis b of the
integer coordinate of y times the value of f at the corresponding basis vector](goal). -/
theorem apply_eq_sum_repr_zsmul {M N F : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] [Fintype ι] (b : Basis ι ℤ M) (f : F) (y : M) :
    f y = ∑ l, b.repr y l • f (b l) := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_zsmul]

section RingHom

variable {R S : Type*} [NonAssocRing R] [NonAssocRing S] (b : Basis ι ℤ R)

-- keep: Preserve ringHom_comp_ne_zero as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The function assigning to each index the value of the ring homomorphism at the
corresponding vector of the integer basis b is not identically zero](goal), when the target
ring is nontrivial.

The basis need not be finite. -/
theorem ringHom_comp_ne_zero [Nontrivial S] (ψ : R →+* S) : ⇑ψ ∘ ⇑b ≠ 0 := fun h ↦ by
  have : ψ.toAddMonoidHom.toIntLinearMap = 0 := b.ext fun l ↦ by simpa using congrFun h l
  simpa using LinearMap.congr_fun this 1

end RingHom

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

-- keep: Preserve ne_neg as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [two is nonzero in the scalar ring](hyp:h2), then [the i-th vector of the basis b is not
the negative of its j-th vector](goal).

When two is zero, every vector is its own negative. -/
theorem ne_neg (b : Basis ι R M) (h2 : (2 : R) ≠ 0) (i j : ι) : b i ≠ -b j := by
  intro h
  have h' := congrArg (fun x ↦ b.repr x i) h
  simp only [repr_self, map_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at h'
  by_cases hji : j = i
  · subst hji
    rw [Finsupp.single_eq_same] at h'
    refine h2 ?_
    rw [← one_add_one_eq_two]
    nth_rw 1 [h']
    exact neg_add_cancel 1
  · rw [Finsupp.single_eq_of_ne (Ne.symm hji), neg_zero] at h'
    exact h2 (by rw [← one_add_one_eq_two, h', add_zero])

end Ring

section SumInr

variable {κ R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (b : Basis (ι ⊕ κ) R M) (v : κ → N)

/-- Given [a basis b whose indices are split into two parts](hyp:b) and [prescribed values v in
the target module for the second part](hyp:v), [the parametrizing bijection](goal) identifies
linear maps taking those prescribed values with arbitrary assignments of values to the first
part, by restricting a map to the first part and extending an assignment using the basis. -/
noncomputable def constrSumInrEquiv :
    {f : M →ₗ[R] N // ∀ j, f (b (.inr j)) = v j} ≃ (ι → N) where
  toFun f l := f.1 (b (.inl l))
  invFun g := ⟨b.constr ℕ (Sum.elim g v), fun j ↦ by rw [constr_basis, Sum.elim_inr]⟩
  left_inv f := Subtype.ext <| b.ext fun i ↦ by rcases i with l | j <;> simp [f.2]
  right_inv g := funext fun l ↦ by simp

/-- For [a linear map f taking the prescribed values v on the second part of the basis
b](hyp:f), [its parameter at an index l in the first part equals its value on the basis vector
at that index](goal). -/
@[simp]
theorem constrSumInrEquiv_apply (f : {f : M →ₗ[R] N // ∀ j, f (b (.inr j)) = v j}) (l : ι) :
    b.constrSumInrEquiv v f l = f.1 (b (.inl l)) :=
  (rfl)

/-- [The linear map recovered from an assignment g on the first part of the basis b equals the
basis extension that uses g on the first part and the prescribed values v on the second
part](goal). -/
@[simp]
theorem coe_constrSumInrEquiv_symm_apply (g : ι → N) :
    ((b.constrSumInrEquiv v).symm g).1 = b.constr ℕ (Sum.elim g v) :=
  (rfl)

end SumInr

end Module.Basis
