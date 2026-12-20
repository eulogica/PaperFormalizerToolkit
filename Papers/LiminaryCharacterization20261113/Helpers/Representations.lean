module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Separation.Basic
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealQuotient

/-!
# Hilbert representations and the primitive-kernel topology

This module constructs the representation carrier, its unitary dual, and the kernel topology
used for the paper's spectral space. The type I identification with the primitive spectrum is
left as a separate theorem obligation; this module does not assume it. The universe parameter
`v` fixes the universe of Hilbert-space carriers.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped CStarAlgebra Topology

universe u v

namespace Papers.LiminaryCharacterization20261113.Helpers

/-- A nonzero, nondegenerate, irreducible Hilbert-space representation of a complex C*-algebra.

Nondegeneracy means that the linear span of the operator ranges is dense. Irreducibility means
that every closed invariant complex subspace is either zero or the whole Hilbert space.
-/
structure HilbertRepresentation (A : Type u) [NonUnitalCStarAlgebra A] where
  H : Type v -- @realizes H_\pi(Hilbert representation carrier)
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H] -- @realizes H_\pi(complex inner product)
  [instCompleteSpace : CompleteSpace H] -- @realizes H_\pi(completeness)
  ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) -- @realizes \pi(non-unital complex star representation)
  nontrivial : Nontrivial H -- @realizes H_\pi(nonzero Hilbert space)
  nondegenerate :
    (Submodule.span ℂ (Set.range fun p : A × H ↦ ρ p.1 p.2)).topologicalClosure = ⊤
    -- @realizes \pi(nondegeneracy: the represented ranges have dense span)
  irreducible : ∀ (W : Submodule ℂ H), IsClosed (W : Set H) →
    (∀ (a : A) (x : H), x ∈ W → ρ a x ∈ W) → W = ⊥ ∨ W = ⊤
    -- @realizes \pi(irreducibility on closed invariant complex subspaces)

namespace HilbertRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its Hilbert space inherits its normed additive commutative group structure](goal). -/
instance (π : HilbertRepresentation A) : NormedAddCommGroup π.H :=
  π.instNormedAddCommGroup

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its Hilbert space inherits its complex inner product space structure](goal). -/
instance (π : HilbertRepresentation A) : InnerProductSpace ℂ π.H :=
  π.instInnerProductSpace

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its Hilbert space inherits completeness in its norm metric](goal). -/
instance (π : HilbertRepresentation A) : CompleteSpace π.H :=
  π.instCompleteSpace

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its kernel](goal) is the set of algebra elements represented by the zero operator. -/
def kernel (π : HilbertRepresentation A) : Set A := {a | π.ρ a = 0}

/-- For [a representation](hyp:π) and [a second representation](hyp:σ) of
[the complex C*-algebra](hyp:A), [unitary equivalence](goal) means that there is a
surjective complex linear isometry between their Hilbert spaces that
[intertwines their actions on every algebra element and vector](step:1). -/
def UnitaryEquivalent (π σ : HilbertRepresentation A) : Prop :=
  ∃ U : π.H ≃ₗᵢ[ℂ] σ.H, ∀ (a : A) (x : π.H), U (π.ρ a x) = σ.ρ a (U x)

/-- If [two Hilbert representations are unitarily equivalent](hyp:h),
[their kernels are equal](goal). -/
theorem kernel_eq_of_unitaryEquivalent {π σ : HilbertRepresentation A}
    (h : π.UnitaryEquivalent σ) : π.kernel = σ.kernel := by
  rcases h with ⟨U, hU⟩
  ext a
  change (π.ρ a = 0) ↔ (σ.ρ a = 0)
  constructor
  · intro ha
    change π.ρ a = 0 at ha
    ext y
    have hy := hU a (U.symm y)
    simpa [ha] using hy.symm
  · intro ha
    change σ.ρ a = 0 at ha
    ext x
    have hx := hU a x
    apply U.injective
    simpa [ha] using hx

end HilbertRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [the complex C*-algebra](hyp:A), [the equivalence relation on its irreducible
Hilbert representations](goal) uses [unitary equivalence as its relation](step:1),
with [reflexivity, symmetry, and transitivity](step:2). -/
def irreducibleRepresentationSetoid : Setoid (HilbertRepresentation.{u, v} A) where
  r := HilbertRepresentation.UnitaryEquivalent
  iseqv := ⟨
    fun π ↦ ⟨LinearIsometryEquiv.refl ℂ π.H, by intro a x; rfl⟩,
    fun {π σ} h ↦ by
      rcases h with ⟨U, hU⟩
      refine ⟨U.symm, ?_⟩
      intro a y
      apply U.injective
      simpa using (hU a (U.symm y)).symm,
    fun {π σ τ} h₁ h₂ ↦ by
      rcases h₁ with ⟨U, hU⟩
      rcases h₂ with ⟨V, hV⟩
      refine ⟨U.trans V, ?_⟩
      intro a x
      change V (U (π.ρ a x)) = τ.ρ a (V (U x))
      rw [hU a x, hV a (U x)]⟩

/-- For [a complex C*-algebra](hyp:A), [its unitary dual](goal) is the collection of
unitary-equivalence classes of nonzero, nondegenerate, irreducible Hilbert representations. -/
def AlgebraDual (A : Type u) [NonUnitalCStarAlgebra A] :=
  Quotient (irreducibleRepresentationSetoid.{u, v} (A := A))

/-- For [a complex C*-algebra](hyp:A), [its Hilbert-representation spectrum](goal) is its
unitary dual, whose points are unitary-equivalence classes of nonzero, nondegenerate,
irreducible Hilbert representations. -/
abbrev HilbertRepresentationSpectrum (A : Type u) [NonUnitalCStarAlgebra A] :=
  AlgebraDual.{u, v} A

/-- For [a point of the unitary dual](hyp:t) of [the complex C*-algebra](hyp:A),
[its kernel](goal) is the set of algebra elements represented by zero in any representative
of that unitary-equivalence class. -/
def algebraKernel (t : AlgebraDual.{u, v} A) : Set A :=
  Quotient.lift HilbertRepresentation.kernel
    (fun π σ h ↦ HilbertRepresentation.kernel_eq_of_unitaryEquivalent (by
      change HilbertRepresentation.UnitaryEquivalent π σ at h
      exact h)) t

namespace HilbertRepresentation

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its kernel ideal](goal) is the two-sided ideal consisting of the elements represented by zero. -/
def kernelIdeal (π : HilbertRepresentation A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' π.kernel
    (by change π.ρ 0 = 0; simp)
    (by
      intro a b ha hb
      change π.ρ a = 0 at ha
      change π.ρ b = 0 at hb
      change π.ρ (a + b) = 0
      simp [ha, hb])
    (by
      intro a ha
      change π.ρ a = 0 at ha
      change π.ρ (-a) = 0
      simp [ha])
    (by
      intro a b hb
      change π.ρ b = 0 at hb
      change π.ρ (a * b) = 0
      simp [hb])
    (by
      intro a b ha
      change π.ρ a = 0 at ha
      change π.ρ (a * b) = 0
      simp [ha])

/-- [The underlying set of a representation's kernel ideal equals its kernel set](goal). -/
theorem coe_kernelIdeal (π : HilbertRepresentation A) :
    (π.kernelIdeal : Set A) = π.kernel := by
  ext a
  simp [kernelIdeal]

/-- [The kernel of a Hilbert representation is a closed subset of the algebra](goal). -/
theorem kernel_isClosed (π : HilbertRepresentation A) : IsClosed (π.kernel : Set A) := by
  change IsClosed ((π.ρ) ⁻¹' ({0} : Set (π.H →L[ℂ] π.H)))
  exact isClosed_singleton.preimage (map_continuous π.ρ)

/-- If [an algebra element belongs to the kernel of a Hilbert representation](hyp:ha),
[its adjoint also belongs to that kernel](goal). -/
theorem star_mem_kernel (π : HilbertRepresentation A) {a : A} (ha : a ∈ π.kernel) :
    star a ∈ π.kernel := by
  change π.ρ a = 0 at ha
  change π.ρ (star a) = 0
  simp only [map_star, ha, star_zero]

/-- For [a Hilbert representation](hyp:π) of [the complex C*-algebra](hyp:A),
[its kernel submodule](goal) is the complex linear subspace consisting of the elements
represented by zero.

This subspace is obtained from the closed kernel ideal. -/
def kernelSubmodule (π : HilbertRepresentation A) : Submodule ℂ A :=
  closedIdealSubmodule π.kernelIdeal (by
    rw [coe_kernelIdeal]
    exact π.kernel_isClosed)

/-- [An algebra element belongs to a representation's kernel submodule if and only if
it belongs to its kernel set](goal). -/
theorem mem_kernelSubmodule_iff (π : HilbertRepresentation A) (a : A) :
    a ∈ π.kernelSubmodule ↔ a ∈ π.kernel := by
  change a ∈ π.kernelIdeal ↔ a ∈ π.kernel
  simp [kernelIdeal]

end HilbertRepresentation

/-- [The kernel associated with any point of the unitary dual is closed in the algebra](goal). -/
theorem algebraKernel_isClosed (t : AlgebraDual.{u, v} A) :
    IsClosed (algebraKernel t : Set A) := by
  refine Quotient.inductionOn t ?_
  intro π
  exact π.kernel_isClosed

/-- [For every point of the unitary dual, there exists a two-sided ideal whose underlying
set is exactly the kernel associated with that point](goal). -/
theorem algebraKernel_isTwoSidedIdeal (t : AlgebraDual.{u, v} A) :
    ∃ I : TwoSidedIdeal A, (I : Set A) = algebraKernel t := by
  refine Quotient.inductionOn t ?_
  intro π
  exact ⟨π.kernelIdeal, by simp [algebraKernel, HilbertRepresentation.kernelIdeal]⟩

/-- If [an algebra element belongs to the kernel associated with a point of the unitary
dual](hyp:ha), [its adjoint belongs to the same kernel](goal). -/
theorem algebraKernel_star_mem (t : AlgebraDual.{u, v} A) {a : A}
    (ha : a ∈ algebraKernel t) : star a ∈ algebraKernel t := by
  revert ha
  refine Quotient.inductionOn t ?_
  intro π ha
  change a ∈ π.kernel at ha
  exact π.star_mem_kernel ha

/-- For [a complex C*-algebra](hyp:A), [its primitive spectrum](goal) is the collection of
subsets that occur as kernels of nonzero, nondegenerate, irreducible Hilbert representations. -/
def PrimitiveSpectrum (A : Type u) [NonUnitalCStarAlgebra A] :=
  {P : Set A // ∃ t : AlgebraDual.{u, v} A, algebraKernel t = P}

/-- For [an element](hyp:a) of [the complex C*-algebra](hyp:A),
[its generating open set in the primitive spectrum](goal) consists of the primitive kernels
that do not contain that element. -/
def primitiveKernelOpen (a : A) : Set (PrimitiveSpectrum.{u, v} A) := {P | a ∉ P.1}

/-- The Jacobson topology on the primitive kernels represented by irreducible representations. -/
instance primitiveSpectrumTopology : TopologicalSpace (PrimitiveSpectrum.{u, v} A) :=
  generateFrom (Set.range (primitiveKernelOpen (A := A)))

/-- [The subset of the algebra represented by any point of the primitive spectrum is closed](goal). -/
theorem primitiveSpectrum_isClosed (P : PrimitiveSpectrum.{u, v} A) : IsClosed (P.1 : Set A) := by
  rcases P.2 with ⟨t, ht⟩
  rw [← ht]
  exact algebraKernel_isClosed t

/-- [For every point of the primitive spectrum, there exists a two-sided ideal whose
underlying set is exactly the subset represented by that point](goal). -/
theorem primitiveSpectrum_isTwoSidedIdeal (P : PrimitiveSpectrum.{u, v} A) :
    ∃ I : TwoSidedIdeal A, (I : Set A) = P.1 := by
  rcases P.2 with ⟨t, ht⟩
  rcases algebraKernel_isTwoSidedIdeal t with ⟨I, hI⟩
  exact ⟨I, hI.trans ht⟩

/-- If [an algebra element belongs to the subset represented by a point of the primitive
spectrum](hyp:ha), [its adjoint belongs to that same subset](goal). -/
theorem primitiveSpectrum_star_mem (P : PrimitiveSpectrum.{u, v} A) {a : A}
    (ha : a ∈ P.1) : star a ∈ P.1 := by
  rcases P.2 with ⟨t, ht⟩
  rw [← ht] at ha ⊢
  exact algebraKernel_star_mem t ha

/-- For [a point of the unitary dual](hyp:t) of [the complex C*-algebra](hyp:A),
[its image under the primitive kernel map](goal) is its kernel, viewed as a point of the
primitive spectrum. -/
def primitiveKernelMap (t : AlgebraDual.{u, v} A) : PrimitiveSpectrum.{u, v} A :=
  ⟨algebraKernel t, ⟨t, rfl⟩⟩

/-- For [an element](hyp:a) of [the complex C*-algebra](hyp:A),
[its kernel open set in the unitary dual](goal) consists of the representation classes
whose kernels do not contain that element. -/
def kernelOpen (a : A) : Set (AlgebraDual.{u, v} A) := {t | a ∉ algebraKernel t}

/-- The unitary dual has the inverse-image topology under the kernel map. -/
instance algebraDualTopology : TopologicalSpace (AlgebraDual.{u, v} A) :=
  induced (primitiveKernelMap (A := A)) (inferInstance : TopologicalSpace (PrimitiveSpectrum A))

/-- [Every point of the primitive spectrum is the image of a point of the unitary dual
under the kernel map](goal). -/
theorem primitiveKernelMap_surjective :
    Function.Surjective (primitiveKernelMap.{u, v} (A := A)) := by
  rintro ⟨P, t, rfl⟩
  exact ⟨t, rfl⟩

/-- [The inverse image under the kernel map of the primitive kernels excluding an algebra
element is exactly the set of unitary-dual points whose kernels exclude that element](goal). -/
theorem primitiveKernelMap_preimage_open (a : A) :
    primitiveKernelMap.{u, v} (A := A) ⁻¹' primitiveKernelOpen (A := A) a = kernelOpen a := rfl

/-- [The topology on the unitary dual is exactly the topology induced by the kernel map
from the primitive spectrum](goal). -/
theorem primitiveKernelMap_isInducing : IsInducing (primitiveKernelMap.{u, v} (A := A)) :=
  ⟨rfl⟩

/-- [The kernel map from the unitary dual to the primitive spectrum is continuous](goal). -/
theorem primitiveKernelMap_continuous : Continuous (primitiveKernelMap.{u, v} (A := A)) :=
  primitiveKernelMap_isInducing.continuous

/-- [The kernel map is surjective, and a subset of the primitive spectrum is open if and
only if its inverse image in the unitary dual is open](goal). -/
theorem primitiveKernelMap_isQuotientMap : IsQuotientMap (primitiveKernelMap.{u, v} (A := A)) :=
  primitiveKernelMap_isInducing.isQuotientMap_of_surjective primitiveKernelMap_surjective

/-- If [the kernel map from the unitary dual to the primitive spectrum is injective](hyp:hinj),
[it is a homeomorphism](goal). -/
theorem primitiveKernelMap_isHomeomorph_of_injective
    (hinj : Function.Injective (primitiveKernelMap.{u, v} (A := A))) :
    IsHomeomorph (primitiveKernelMap.{u, v} (A := A)) := by
  refine ⟨primitiveKernelMap_continuous, ?_, hinj, primitiveKernelMap_surjective⟩
  apply primitiveKernelMap_isInducing.isOpenMap
  rw [primitiveKernelMap_surjective.range_eq]
  exact isOpen_univ

end Papers.LiminaryCharacterization20261113.Helpers
