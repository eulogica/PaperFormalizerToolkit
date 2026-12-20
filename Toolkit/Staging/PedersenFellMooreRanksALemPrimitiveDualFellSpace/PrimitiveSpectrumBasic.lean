module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.HullKernel
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Primitive ideals and the underlying Jacobson space

This elementary layer defines primitive ideals using actual irreducible representations
and equips them with the relative lower topology of the ideal lattice. It has no analytic
quotient-norm or Type I uniqueness obligations. The distance definition below is shared
by the independent metric and hull-kernel proof layers.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- The [primitive spectrum](goal) of a [complex C*-algebra](hyp:A,hA) is the set of
two-sided ideals that occur as kernels of irreducible Hilbert-space representations. -/
def PrimitiveSpectrum (A : Type u) [hA : NonUnitalCStarAlgebra A] :=
  {I : TwoSidedIdeal A // ∃ π : IrreducibleRepresentation A, π.val.kernel = I}

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For a [complex C*-algebra](hyp:A,hA), the [Jacobson topology on its primitive
spectrum](goal) is the topology induced by the lower topology of its ideal lattice. -/
instance primitiveSpectrumTopology : TopologicalSpace (PrimitiveSpectrum A) :=
  TopologicalSpace.induced Subtype.val (Topology.lower (TwoSidedIdeal A))

/-- The [hull](goal) of a [two-sided ideal in a complex C*-algebra](hyp:A,hA,I) is the
set of primitive ideals containing that ideal. -/
def primitiveHull (I : TwoSidedIdeal A) : Set (PrimitiveSpectrum A) :=
  {p | I ≤ p.val}

/-- For a [complex C*-algebra](hyp:A,hA), its [closed two-sided ideals](goal) are the
two-sided ideals closed in the norm topology. -/
def ClosedIdeal (A : Type u) [hA : NonUnitalCStarAlgebra A] :=
  {I : TwoSidedIdeal A // IsClosed (I : Set A)}

/-- A [primitive ideal of a complex C*-algebra](hyp:A,hA,p)
[is closed in the norm topology](goal). -/
theorem PrimitiveSpectrum.isClosed_ideal (p : PrimitiveSpectrum A) :
    IsClosed (p.val : Set A) := by
  obtain ⟨π, hπ⟩ := p.property
  rw [← hπ]
  exact π.val.isClosed_kernel

/-- A [primitive ideal of a complex C*-algebra](hyp:A,hA,p)
[is a prime element of the lattice of two-sided ideals](goal). -/
theorem PrimitiveSpectrum.infPrime (p : PrimitiveSpectrum A) : InfPrime p.val := by
  obtain ⟨π, hπ⟩ := p.property
  rw [← hπ]
  exact π.kernel_infPrime

/-- The [primitive spectrum of a complex C*-algebra](hyp:A,hA)
[distinguishes any two distinct primitive ideals by an open set](goal).

The lower topology of any partially ordered set is T₀, and this property passes to
subspaces. This step does not require separability or analytic representation theory.
-/
theorem primitiveSpectrum_t0Space : T0Space (PrimitiveSpectrum A) := by
  let : TopologicalSpace (TwoSidedIdeal A) := Topology.lower (TwoSidedIdeal A)
  have : Topology.IsLower (TwoSidedIdeal A) := ⟨rfl⟩
  exact t0Space_of_injective_of_continuous Subtype.val_injective continuous_subtype_val

/-- For a [complex C*-algebra](hyp:A,hA), the [quotient norm](goal) of
[an element](hyp:a) at [a primitive ideal](hyp:p) is its distance from that ideal. -/
noncomputable def primitiveQuotientNorm (p : PrimitiveSpectrum A) (a : A) : ℝ :=
  Metric.infDist a (p.val : Set A)

end Toolkit.Tricks.Analysis.Normed
