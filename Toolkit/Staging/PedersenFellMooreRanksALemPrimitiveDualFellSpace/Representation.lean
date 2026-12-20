module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Order.Irreducible
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Hilbert-space representations and primitive kernels

Representations are continuous complex star homomorphisms into bounded operators on a
Hilbert space. Irreducibility uses closed invariant subspaces and excludes the zero
representation. No identity element is required in the algebra.

Hilbert spaces are allowed in the algebra's universe. Every irreducible representation
is cyclic, so representatives of this size suffice up to unitary equivalence. In particular,
no restriction to finite-dimensional or separable Hilbert spaces is made here.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- A [complex C*-algebra](hyp:A,hA) has [Hilbert-space representations](goal), consisting of
[a complete complex inner product space](step:1), [a complex star homomorphism into its bounded
operators](step:2), and [continuity of that homomorphism in operator norm](step:3). -/
structure HilbertRepresentation (A : Type u) [hA : NonUnitalCStarAlgebra A] where
  /-- For [the complex C*-algebra](hyp:A,hA), [the space on which the representation
  acts](goal) is the underlying space of its Hilbert space. -/
  H : Type u
  /-- On [the representation space](hyp:H), [the additive normed group structure](goal)
  supplies vector addition and a norm. -/
  [normedAddCommGroup : NormedAddCommGroup H]
  /-- On [the representation space](hyp:H) with [its additive normed group
  structure](hyp:normedAddCommGroup),
  [the complex inner product structure](goal) supplies scalar multiplication and an inner
  product inducing that norm. -/
  [innerProductSpace : InnerProductSpace ℂ H]
  /-- [The representation space with its norm](hyp:H,normedAddCommGroup)
  [is complete: every Cauchy sequence converges](goal). -/
  [completeSpace : CompleteSpace H]
  /-- For [the complex C*-algebra](hyp:A,hA) and [the complex inner product
  space](hyp:H,normedAddCommGroup,innerProductSpace), [the action by bounded complex linear
  operators](goal) preserves addition, multiplication, complex scalars, and adjoints. -/
  hom : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  /-- For [the complex C*-algebra](hyp:A,hA) acting on [the complex inner product
  space](hyp:H,normedAddCommGroup,innerProductSpace), [the representation's algebra
  action](hyp:hom) [is continuous in the operator norm](goal). -/
  continuous_hom : Continuous hom

attribute [instance] HilbertRepresentation.normedAddCommGroup
  HilbertRepresentation.innerProductSpace HilbertRepresentation.completeSpace

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- A [representation of a complex C*-algebra](hyp:A,hA,π) is [irreducible](goal) when
[it is nonzero](step:1) and [its only closed complex linear subspaces preserved by every
operator in the representation are zero and the whole space](step:2). -/
def HilbertRepresentation.IsIrreducible (π : HilbertRepresentation A) : Prop :=
  (∃ a : A, π.hom a ≠ 0) ∧
    ∀ V : ClosedSubmodule ℂ π.H,
      (∀ (a : A) (v : π.H), v ∈ V → π.hom a v ∈ V) → V = ⊥ ∨ V = ⊤

/-- For a [complex C*-algebra](hyp:A,hA), the [irreducible representations](goal) are its
nonzero Hilbert-space representations having no proper nonzero closed invariant subspace. -/
def IrreducibleRepresentation (A : Type u) [hA : NonUnitalCStarAlgebra A] :=
  {π : HilbertRepresentation A // π.IsIrreducible}

/-- The [kernel](goal) of a [Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π)
is the two-sided ideal of elements represented by the zero operator. -/
noncomputable def HilbertRepresentation.kernel (π : HilbertRepresentation A) : TwoSidedIdeal A :=
  TwoSidedIdeal.ker π.hom

/-- For a [Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π),
[an algebra element](hyp:a) [belongs to its kernel exactly when its represented operator
is zero](goal). -/
theorem HilbertRepresentation.mem_kernel_iff (π : HilbertRepresentation A) (a : A) :
    a ∈ π.kernel ↔ π.hom a = 0 :=
  TwoSidedIdeal.mem_ker π.hom

/-- The [kernel of a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π)
[is closed in the norm topology](goal). -/
theorem HilbertRepresentation.isClosed_kernel (π : HilbertRepresentation A) :
    IsClosed (π.kernel : Set A) := by
  have h : (π.kernel : Set A) = π.hom ⁻¹' {0} := by
    ext a
    exact π.mem_kernel_iff a
  rw [h]
  exact isClosed_singleton.preimage π.continuous_hom

/-- An [irreducible representation of a complex C*-algebra](hyp:A,hA,π)
[has a proper kernel](goal). -/
theorem IrreducibleRepresentation.kernel_ne_top (π : IrreducibleRepresentation A) :
    π.val.kernel ≠ ⊤ := by
  intro h
  obtain ⟨a, ha⟩ := π.property.1
  exact ha ((π.val.mem_kernel_iff a).mp (h ▸ TwoSidedIdeal.mem_top A))

/-- In an [irreducible representation of a complex C*-algebra](hyp:A,hA,π),
[a vector killed by every represented operator](hyp:v,hv) [is zero](goal).

The common nullspace is closed and invariant. If it were the whole space, the representation
would be zero. This is the nondegeneracy step needed before using cyclic orbit spans.
-/
theorem IrreducibleRepresentation.eq_zero_of_forall_apply_eq_zero
    (π : IrreducibleRepresentation A) (v : π.val.H)
    (hv : ∀ a : A, π.val.hom a v = 0) : v = 0 := by
  let V : ClosedSubmodule ℂ π.val.H :=
    ⨅ a : A, (⊥ : ClosedSubmodule ℂ π.val.H).comap (π.val.hom a)
  have memV (w : π.val.H) : w ∈ V ↔ ∀ a : A, π.val.hom a w = 0 := by
    simp [V]
  have hinv : ∀ (a : A) (w : π.val.H), w ∈ V → π.val.hom a w ∈ V := by
    intro a w hw
    apply (memV _).mpr
    intro b
    rw [(memV w).mp hw a, map_zero]
  rcases π.property.2 V hinv with hbot | htop
  · exact ClosedSubmodule.mem_bot.mp (hbot ▸ (memV v).mpr hv)
  · obtain ⟨a, ha⟩ := π.property.1
    apply False.elim
    apply ha
    ext w
    exact (memV w).mp (htop ▸ ClosedSubmodule.mem_top) a

/-- For an [irreducible representation of a complex C*-algebra](hyp:A,hA,π),
[the orbit of a nonzero vector](hyp:v,hv) [has dense complex linear span](goal).

Close the orbit span, show that it is invariant, and use irreducibility. Nondegeneracy
excludes a zero orbit; that exclusion is essential for nonunital algebras.
-/
theorem IrreducibleRepresentation.dense_orbit_span
    (π : IrreducibleRepresentation A) (v : π.val.H) (hv : v ≠ 0) :
    Dense (Submodule.span ℂ (Set.range (fun a : A ↦ π.val.hom a v)) : Set π.val.H) := by
  let S := Submodule.span ℂ (Set.range (fun a : A ↦ π.val.hom a v))
  have hinv : ∀ (a : A) (w : π.val.H), w ∈ S.closure → π.val.hom a w ∈ S.closure := by
    intro a
    change S.closure ≤ S.closure.comap (π.val.hom a)
    apply Submodule.closure_le.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    change π.val.hom a (π.val.hom b v) ∈ S.closure
    have hm : π.val.hom a (π.val.hom b v) = π.val.hom (a * b) v := by
      rw [map_mul]
      rfl
    rw [hm]
    exact subset_closure (Submodule.subset_span ⟨a * b, rfl⟩)
  rcases π.property.2 S.closure hinv with hbot | htop
  · exfalso
    apply hv
    apply π.eq_zero_of_forall_apply_eq_zero v
    intro a
    have hw : π.val.hom a v ∈ S.closure :=
      subset_closure (Submodule.subset_span ⟨a, rfl⟩)
    rw [hbot] at hw
    exact hw
  · rw [dense_iff_closure_eq]
    exact congrArg (fun W : ClosedSubmodule ℂ π.val.H ↦ (W : Set π.val.H)) htop

/-- The [kernel of an irreducible representation of a complex C*-algebra](hyp:A,hA,π)
[is a prime element of the lattice of two-sided ideals: if an intersection lies in this
kernel, one of the two ideals lies in it](goal).

If neither ideal lies in the kernel, choose nonzero represented operators from both.
The dense-orbit lemma gives an algebra element between them with nonzero product.
The corresponding algebra product belongs to the intersection, a contradiction.
This is primality even among algebraic, possibly nonclosed, two-sided ideals.
-/
theorem IrreducibleRepresentation.kernel_infPrime (π : IrreducibleRepresentation A) :
    InfPrime π.val.kernel := by
  classical
  refine ⟨not_isMax_iff_ne_top.mpr π.kernel_ne_top, ?_⟩
  intro I J hIJ
  by_cases hI : I ≤ π.val.kernel
  · exact Or.inl hI
  right
  intro b hb
  apply (π.val.mem_kernel_iff b).mpr
  by_contra hbn
  have hex : ∃ v : π.val.H, π.val.hom b v ≠ 0 := by
    by_contra! hn
    apply hbn
    ext v
    exact hn v
  obtain ⟨v, hv⟩ := hex
  apply hI
  intro a ha
  apply (π.val.mem_kernel_iff a).mpr
  apply ContinuousLinearMap.ext_on (π.dense_orbit_span (π.val.hom b v) hv)
  rintro _ ⟨c, rfl⟩
  have hmem : a * (c * b) ∈ I ⊓ J := by
    exact ⟨I.mul_mem_right _ _ ha, J.mul_mem_left _ _ (J.mul_mem_left _ _ hb)⟩
  have hz := (π.val.mem_kernel_iff (a * (c * b))).mp (hIJ hmem)
  have hzv := congrArg (fun T : π.val.H →L[ℂ] π.val.H ↦ T v) hz
  simpa only [map_mul, mul_apply_eq_comp, zero_apply] using hzv

end Toolkit.Tricks.Analysis.Normed
