module

public import Mathlib.Topology.Homeomorph.TransferInstance
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumCompactness
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitaryEquivalence

/-!
# Primitive-spectrum topology and Type I unitary duals

The unitary dual has the pullback of the Jacobson topology under the kernel map, as in
the standard definition. This does not identify unitary equivalence with kernel equality:
that implication is a separate Type I representation theorem. In particular the dual
need not be T₀ for an arbitrary C*-algebra.

The requested API is primitiveSpectrum_isFellSpace. Its conclusion includes the closed-set
description and the homeomorphism and transferred Fell properties in the Type I case.
Promotion should place this module at Toolkit/Tricks/Analysis/Normed/PrimitiveSpectrum.lean.
Only this run's staging tree and Mathlib are used here.

Reference: M. Lupini, A new characterization of (pre)liminary C*-algebras,
https://arxiv.org/html/2509.20980v1, Section 2.1, Proposition 2.5(3)-(4), and Definition 3.2.
The primary HTML text was retrieved; the arXiv source archive was unreachable in this round.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For a [complex C*-algebra](hyp:A,hA), [the canonical map from its unitary dual
to its primitive spectrum](goal) sends each irreducible representation class to its kernel. -/
noncomputable def unitaryDualKernel : UnitaryDual A → PrimitiveSpectrum A :=
  Quotient.lift (fun π ↦ ⟨π.val.kernel, π, rfl⟩)
    (fun _ _ h ↦ Subtype.ext (UnitaryEquivalent.kernel_eq h))

/-- For a [complex C*-algebra](hyp:A,hA), [the Jacobson topology on its unitary dual](goal)
is the topology pulled back from its primitive spectrum by the canonical kernel map. -/
noncomputable instance unitaryDualTopology : TopologicalSpace (UnitaryDual A) :=
  TopologicalSpace.induced unitaryDualKernel inferInstance

/-- For a [complex C*-algebra](hyp:A,hA), [the canonical kernel map from its unitary
dual onto its primitive spectrum is surjective](goal). -/
theorem unitaryDualKernel_surjective : Function.Surjective (unitaryDualKernel (A := A)) := by
  intro p
  obtain ⟨π, hπ⟩ := p.property
  exact ⟨Quotient.mk _ π, Subtype.ext hπ⟩

/-- For a [Type I complex C*-algebra](hyp:A,hA,hTypeI), [the canonical kernel map from
its unitary dual to its primitive spectrum is a homeomorphism](goal).

Use unitaryEquivalent_of_kernel_eq for injectivity, unitaryDualKernel_surjective for
surjectivity, and the induced topology for continuity in both directions.
-/
theorem unitaryDualKernel_isHomeomorph (hTypeI : IsTypeI A) :
    IsHomeomorph (unitaryDualKernel (A := A)) := by
  have hinj : Function.Injective (unitaryDualKernel (A := A)) := by
    intro x y hxy
    obtain ⟨π, rfl⟩ := Quotient.exists_rep x
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound
      (unitaryEquivalent_of_kernel_eq hTypeI π ρ (congrArg Subtype.val hxy))
  exact (Equiv.ofBijective (unitaryDualKernel (A := A))
    ⟨hinj, unitaryDualKernel_surjective⟩).homeomorph.isHomeomorph

/-- Let [A be a complex C*-algebra](hyp:A,hA). If [A is separable](hyp:hsep), then
[its primitive spectrum, the set of kernels of irreducible representations, is locally
compact, second countable and T₀ in the Jacobson topology, whose closed sets consist of
the primitive ideals containing a fixed closed two-sided ideal. Here local compactness
means that each point has a basis of compact neighborhoods, and T₀ means that distinct
points are distinguished by an open set. If A is additionally Type I, the canonical map
from its unitary dual, the space of unitary equivalence classes of irreducible
representations with the Jacobson topology, to its primitive spectrum, sending each
representation class to its kernel, is a homeomorphism; consequently, its unitary dual
has the same three topological properties](goal).

The complex C*-algebra may be nonunital. The Type I condition is inside the
conclusion, so the primitive-spectrum assertions require only separability.
-/
theorem primitiveSpectrum_isFellSpace [hsep : TopologicalSpace.SeparableSpace A] :
    IsFellSpace (PrimitiveSpectrum A) ∧
      (∀ C : Set (PrimitiveSpectrum A),
        IsClosed C ↔ ∃ I : ClosedIdeal A, C = primitiveHull I.val) ∧
      (IsTypeI A → IsHomeomorph (unitaryDualKernel (A := A)) ∧ IsFellSpace (UnitaryDual A)) := by
  have : LocallyCompactSpace (PrimitiveSpectrum A) := primitiveSpectrum_locallyCompactSpace
  have : SecondCountableTopology (PrimitiveSpectrum A) := primitiveSpectrum_secondCountableTopology
  have : T0Space (PrimitiveSpectrum A) := primitiveSpectrum_t0Space
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, isClosed_primitiveSpectrum_iff, ?_⟩
  intro hTypeI
  have hk := unitaryDualKernel_isHomeomorph hTypeI
  let e := hk.homeomorph (unitaryDualKernel (A := A))
  exact ⟨hk, e.isClosedEmbedding.locallyCompactSpace,
    e.isInducing.secondCountableTopology, e.isEmbedding.t0Space⟩

end Toolkit.Tricks.Analysis.Normed
