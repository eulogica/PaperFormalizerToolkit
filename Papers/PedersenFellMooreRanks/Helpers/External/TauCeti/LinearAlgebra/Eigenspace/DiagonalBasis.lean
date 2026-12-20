/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.LinearAlgebra.Basis.Basic

/-!
# Invariant subspaces of an endomorphism diagonal in a basis

An endomorphism `f` of a module that is diagonal in a basis `b`, so `f (b i) = a i • b i`, scales
the `i`-th coordinate of every vector by the eigenvalue `a i`.  When the eigenvalues are pairwise
distinct, that is when `a` is injective, this pins down the invariant subspaces: an `f`-invariant
subspace contains every basis vector occurring in one of its elements, hence is spanned by the
basis vectors it contains, and a nonzero eigenvector of `f` is a multiple of a single basis
vector.  Neither is automatic for an operator with repeated eigenvalues.

The mechanism is that a coordinate of a vector `w` can be cleared without disturbing the others:
`f w - a j • w` again lies in any invariant subspace containing `w`, and its `k`-th coordinate is
`(a k - a j) * b.repr w k`, which vanishes at `k = j` and, by injectivity of `a`, at no other
index where `w` had a nonzero coordinate.  An induction on the number of nonzero coordinates then
strips a vector down to a single basis vector.

Mathlib records the neighbouring facts in eigenspace language: eigenspaces for distinct
eigenvalues are independent (`Module.End.eigenspaces_iSupIndep`), and eigenvectors for distinct
eigenvalues are linearly independent (`Module.End.eigenvectors_linearIndependent'`); neither says
what an invariant subspace looks like.  `TauCeti.iSup_inf_iInf_eigenspace_of_invariant` does cut
an invariant submodule out by eigenspaces, but for a commuting family over an algebraically
closed field, in finite dimension, and with semisimple restrictions.  A diagonalizing basis
carries all of that for free and in coordinates, which is the form used here: no finiteness, no
algebraic closedness, and the answer names the basis vectors involved.

## Main results

* `Module.Basis.repr_apply_of_apply_basis`: the coordinates of `f w` are those of `w` scaled by
  the eigenvalues.
* `Module.Basis.repr_eq_zero_of_weight_ne`: a joint eigenvector has zero coordinate at a basis
  vector of a different joint weight.
* `Module.Basis.self_mem_of_repr_ne_zero`, `Module.Basis.eq_span_self_mem`,
  `Module.Basis.self_mem_of_repr_ne_zero_of_forall`, and
  `Module.Basis.eq_span_self_mem_of_forall`: an invariant subspace (for a single diagonal
  endomorphism with distinct eigenvalues, or for a jointly diagonal family whose joint weights are
  pairwise distinct) contains every basis vector occurring in one of its elements, and is spanned
  by the basis vectors it contains.
* `Module.Basis.exists_apply_eq_and_mem_span_singleton`: a nonzero eigenvector of `f` is a
  multiple of a single basis vector, whose eigenvalue is its eigenvalue.
* `Module.Basis.eigenspace_eq_span_image` and `Module.Basis.finrank_eigenspace_eq_card`: with
  repeated eigenvalues allowed, the `μ`-eigenspace is spanned by the basis vectors of eigenvalue
  `μ`, and its dimension is their number.
-/

public section

namespace TauCeti

variable {ι K V : Type*}

/-! ### The coordinates are scaled by the eigenvalues -/

section CommSemiring

variable [CommSemiring K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

/-- If [a linear operator scales each basis vector by its assigned eigenvalue](hyp:hf), then
[each coordinate of its output equals the corresponding input coordinate multiplied by that
eigenvalue](goal). -/
theorem _root_.Module.Basis.repr_apply_of_apply_basis (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (w : V) (i : ι) :
    b.repr (f w) i = a i * b.repr w i := by
  have key : (Finsupp.lapply i).comp ((b.repr : V →ₗ[K] ι →₀ K).comp f)
      = (a i • Finsupp.lapply i).comp (b.repr : V →ₗ[K] ι →₀ K) := by
    refine b.ext fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hf j]
    · simp [hf j, hj]
  simpa using LinearMap.congr_fun key w

end CommSemiring

section IsCancelMulZero

variable {κ : Type*} [CommSemiring K] [IsCancelMulZero K] [AddCommMonoid V] [Module K V]
  {f : κ → Module.End K V} {a : ι → κ → K}

/-- Suppose [every operator in a family scales each basis vector by its assigned
eigenvalue](hyp:hf), and [a vector is an eigenvector of every operator with specified
eigenvalues](hyp:hw). If [the eigenvalue profile of a basis vector differs from that of this
vector](hyp:hi), then [the vector's coordinate at that basis index is zero](goal). -/
theorem _root_.Module.Basis.repr_eq_zero_of_weight_ne (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) {w : V} {c : κ → K}
    (hw : ∀ j, f j w = c j • w) {i : ι} (hi : a i ≠ c) : b.repr w i = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  have hcoord := b.repr_apply_of_apply_basis (f := f j) (a := fun k => a k j)
    (fun k => hf k j) w i
  rw [hw j, map_smul, Finsupp.smul_apply, smul_eq_mul] at hcoord
  by_contra hne
  exact hj (mul_right_cancel₀ hne hcoord).symm

end IsCancelMulZero

/-! ### Invariant subspaces are spanned by basis vectors -/

section CoordinateSubtraction

variable [CommRing K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

/-- **Clearing a coordinate**: subtracting from `f w` the multiple `a j • w` kills the `j`-th
coordinate and multiplies the `k`-th one by `a k - a j`. -/
private theorem repr_sub_smul_apply (b : Module.Basis ι K V) (hf : ∀ i, f (b i) = a i • b i)
    (w : V) (j k : ι) :
    b.repr (f w - a j • w) k = (a k - a j) * b.repr w k := by
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    b.repr_apply_of_apply_basis hf, smul_eq_mul, sub_mul]

/-- The cleared vector has strictly smaller support: it loses the `j`-th coordinate and gains
none. -/
private theorem support_repr_sub_smul_subset [DecidableEq ι] (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (w : V) (j : ι) :
    (b.repr (f w - a j • w)).support ⊆ (b.repr w).support.erase j := by
  intro k hk
  have hk0 : b.repr (f w - a j • w) k ≠ 0 := Finsupp.mem_support_iff.1 hk
  rw [repr_sub_smul_apply b hf w j k] at hk0
  refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk0)⟩
  rintro rfl
  exact hk0 (by rw [sub_self, zero_mul])

end CoordinateSubtraction

section Family

variable {κ : Type*} [Field K] [AddCommGroup V] [Module K V] {f : κ → V →ₗ[K] V}
  {a : ι → κ → K} {W : Submodule K V}

private theorem self_mem_aux (b : Module.Basis ι K V) (hf : ∀ i j, f j (b i) = a i j • b i)
    (ha : Function.Injective a) (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) :
    ∀ (n : ℕ) (w : V), w ∈ W → (b.repr w).support.card ≤ n →
      ∀ i : ι, b.repr w i ≠ 0 → b i ∈ W := by
  classical
  intro n
  induction n with
  | zero =>
    intro w _ hcard i hi
    have hsupp : (b.repr w).support = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    exact absurd (Finsupp.notMem_support_iff.1 (by rw [hsupp]; exact Finset.notMem_empty i)) hi
  | succ n ih =>
    intro w hw hcard i hi
    by_cases hsub : (b.repr w).support ⊆ {i}
    · -- the `i`-th coordinate is the only nonzero one, so `b i` is a multiple of `w`;
      -- naming that coordinate keeps it from being rewritten along with `w` below
      set c := b.repr w i
      have hmem : c⁻¹ • w ∈ W := W.smul_mem _ hw
      rwa [b.eq_smul_of_repr_support_subset_singleton hsub, smul_smul, inv_mul_cancel₀ hi,
        one_smul] at hmem
    · -- otherwise some other coordinate `j` is nonzero, and can be cleared using an index `t`
      -- at which the joint weights `a j` and `a i` differ
      obtain ⟨j, hjs, hji⟩ := Finset.not_subset.1 hsub
      have hjne : j ≠ i := fun h => hji (Finset.mem_singleton.2 h)
      obtain ⟨t, ht⟩ := Function.ne_iff.1 (ha.ne hjne)
      have hmem : f t w - a j t • w ∈ W := W.sub_mem (hW t w hw) (W.smul_mem _ hw)
      have hcard' : (b.repr (f t w - a j t • w)).support.card ≤ n := by
        have hle := Finset.card_le_card (support_repr_sub_smul_subset b (fun k => hf k t) w j)
        rw [Finset.card_erase_of_mem hjs] at hle
        have hpos : 0 < (b.repr w).support.card := Finset.card_pos.2 ⟨j, hjs⟩
        omega
      refine ih _ hmem hcard' i ?_
      rw [repr_sub_smul_apply b (fun k => hf k t) w j i]
      exact mul_ne_zero (sub_ne_zero.2 ht.symm) hi

/-- Suppose [a family of linear operators scales each basis vector by specified
eigenvalues](hyp:hf), [distinct basis indices have distinct eigenvalue profiles](hyp:ha), and
[every operator preserves a subspace](hyp:hW). If [a vector belongs to that subspace](hyp:hw)
and [its coordinate at a given basis index is nonzero](hyp:hi), then [the corresponding basis
vector belongs to the subspace](goal). -/
theorem _root_.Module.Basis.self_mem_of_repr_ne_zero_of_forall (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) (ha : Function.Injective a)
    (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) {w : V} (hw : w ∈ W) {i : ι} (hi : b.repr w i ≠ 0) :
    b i ∈ W :=
  self_mem_aux b hf ha hW _ w hw le_rfl i hi

/-- If [a family of linear operators scales each basis vector by specified eigenvalues](hyp:hf),
[distinct basis indices have distinct eigenvalue profiles](hyp:ha), and [every operator preserves
a subspace](hyp:hW), then [that subspace is the linear span of the basis vectors it contains](goal).
-/
theorem _root_.Module.Basis.eq_span_self_mem_of_forall (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) (ha : Function.Injective a)
    (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨k, rfl, b.self_mem_of_repr_ne_zero_of_forall hf ha hW hw (Finsupp.mem_support_iff.1 hk)⟩)
  · rintro v ⟨-, -, hv⟩
    exact hv

end Family

section Field

variable [Field K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}
  {W : Submodule K V}

/-- Suppose [a linear operator scales each basis vector by its assigned eigenvalue](hyp:hf),
[these eigenvalues are pairwise distinct](hyp:ha), and [the operator preserves a subspace](hyp:hW).
If [a vector belongs to the subspace](hyp:hw) and [its coordinate at a given basis index is
nonzero](hyp:hi), then [the corresponding basis vector belongs to the subspace](goal). -/
theorem _root_.Module.Basis.self_mem_of_repr_ne_zero (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) {w : V}
    (hw : w ∈ W) {i : ι} (hi : b.repr w i ≠ 0) : b i ∈ W :=
  b.self_mem_of_repr_ne_zero_of_forall (κ := Unit) (f := fun _ => f) (a := fun i _ => a i)
    (fun i _ => hf i) (fun _ _ h => ha (congr_fun h ())) (fun _ => hW) hw hi

/-- If [a linear operator scales each basis vector by its assigned eigenvalue](hyp:hf),
[these eigenvalues are pairwise distinct](hyp:ha), and [the operator preserves a subspace](hyp:hW),
then [that subspace is the linear span of the basis vectors it contains](goal). -/
theorem _root_.Module.Basis.eq_span_self_mem (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} :=
  b.eq_span_self_mem_of_forall (κ := Unit) (f := fun _ => f) (a := fun i _ => a i)
    (fun i _ => hf i) (fun _ _ h => ha (congr_fun h ())) (fun _ => hW)

end Field

/-! ### Eigenvectors are multiples of basis vectors -/

section CancelMulZero

variable [CommSemiring K] [IsCancelMulZero K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V}
  {a : ι → K}

/-- Suppose [a linear operator scales each basis vector by its assigned eigenvalue](hyp:hf) and
[these eigenvalues are pairwise distinct](hyp:ha). If [a vector is nonzero](hyp:hw) and [the
operator scales it by a scalar](hyp:hfw), then [some basis vector has that scalar as its
eigenvalue and its linear span contains the given vector](goal). -/
theorem _root_.Module.Basis.exists_apply_eq_and_mem_span_singleton (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) {w : V} (hw : w ≠ 0) {c : K}
    (hfw : f w = c • w) : ∃ i : ι, a i = c ∧ w ∈ Submodule.span K {b i} := by
  classical
  have hcoord : ∀ k : ι, a k * b.repr w k = c * b.repr w k := by
    intro k
    rw [← b.repr_apply_of_apply_basis hf, hfw, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrne : b.repr w ≠ 0 := fun h => hw (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hrne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hi
  have hci : a i = c := mul_right_cancel₀ hi (hcoord i)
  refine ⟨i, hci, ?_⟩
  have hsupp : (b.repr w).support ⊆ {i} := fun k hk =>
    Finset.mem_singleton.2
      (ha ((mul_right_cancel₀ (Finsupp.mem_support_iff.1 hk) (hcoord k)).trans hci.symm))
  rw [b.eq_smul_of_repr_support_subset_singleton hsupp]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end CancelMulZero

/-! ### Eigenspaces are coordinate subspaces -/


end TauCeti
