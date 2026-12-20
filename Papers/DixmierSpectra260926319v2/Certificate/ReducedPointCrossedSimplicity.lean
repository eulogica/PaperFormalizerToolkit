module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedFiniteSums
public import Mathlib.Dynamics.Minimal
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# The Archbold–Spielberg simplicity result

The citation is the corollary following Theorem 1 of R. J. Archbold
and J. Spielberg, *Topologically free actions and ideals in discrete
C*-dynamical systems*, Proc. Edinburgh Math. Soc. 37 (1994), 119–124,
DOI 10.1017/S0013091500018733.

The statement uses the compact-space specialization: dense orbits give
minimality of the coefficient action, and freeness gives topological
freeness. The finite-sum norm identifies the concrete algebra with the
reduced completion for the faithful family of point evaluations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Simplicity in the C*-algebra sense, using closed two-sided ideals. -/
def IsTopologicallySimpleCStarAlgebra (A : Type*) [Ring A] [TopologicalSpace A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- Archbold–Spielberg's corollary, specialized to the reduced product
of the compact space by the free minimal discrete action. -/
axiom archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct
    {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [ContinuousConstSMul Γ X]
    (hMinimal : MulAction.IsMinimal Γ X)
    (hFree : ∀ (g : Γ) (x : X), g • x = x → g = 1) :
    IsTopologicallySimpleCStarAlgebra (ReducedPointCrossedProduct Γ X)

end Papers.DixmierSpectra260926319v2.Certificate
