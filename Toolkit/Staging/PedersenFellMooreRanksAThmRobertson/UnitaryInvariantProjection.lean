module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Orthogonal projections for invariant unitary subspaces

This is the algebraic part of the extreme-coefficient irreducibility proof. A unitary
group action preserves the orthogonal complement of an invariant subspace, commutes
with its orthogonal projection, and splits each diagonal coefficient into the two
orthogonal coefficients. No topology on the group or extreme-point theorem is needed.
-/

public section

universe u v

namespace Toolkit.Tricks.Topology

/-- For [a group](hyp:G,hGroup) acting on [a complex inner product space](hyp:E,hNorm,hInner)
by [a norm preserving representation](hyp:ρ,hUnitary),
[a complex linear subspace preserved by the action](hyp:W,hInvariant) has
[an orthogonal complement also preserved by the action](goal).

For a vector in W, move it backwards by g inverse and use invariance of W; preservation
of inner products then gives orthogonality after acting by g. Alternatively package
each operator as a linear isometry equivalence and reuse Submodule.map_orthogonal_equiv.
No closedness or completeness assumption is needed.
-/
theorem invariant_orthogonal_of_unitary
    {G : Type u} [hGroup : Group G] {E : Type v} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (g : G) (v : E), ‖ρ g v‖ = ‖v‖)
    (W : Submodule ℂ E)
    (hInvariant : ∀ (g : G) (v : E), v ∈ W → ρ g v ∈ W) :
    ∀ (g : G) (v : E), v ∈ Wᗮ → ρ g v ∈ Wᗮ := by
  intro g v hv
  apply (W.mem_orthogonal _).2
  intro w hw
  have h := (LinearMap.norm_map_iff_inner_map_map (ρ g)).mp (hUnitary g)
    (ρ g⁻¹ w) v
  have hwv := (W.mem_orthogonal v).1 hv (ρ g⁻¹ w) (hInvariant g⁻¹ w hw)
  simpa [← mul_apply_eq_comp, ← map_mul] using h.trans hwv

/-- For [a group](hyp:G,hGroup) acting on [a complex inner product space](hyp:E,hNorm,hInner)
by [a norm preserving representation](hyp:ρ,hUnitary),
[an invariant complex linear subspace](hyp:W,hInvariant)
[admitting orthogonal projection](hyp:hProjection) has
[an orthogonal projection that commutes with every operator of the action](goal).

Use uniqueness of the orthogonal decomposition and invariance of both summands, or reuse
LinearIsometry.map_starProjection after proving the image of W under each operator is W.
The projection assumption holds for every closed subspace of a Hilbert space.
-/
theorem starProjection_commutes_of_unitary_invariant
    {G : Type u} [hGroup : Group G] {E : Type v} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (g : G) (v : E), ‖ρ g v‖ = ‖v‖)
    (W : Submodule ℂ E) [hProjection : W.HasOrthogonalProjection]
    (hInvariant : ∀ (g : G) (v : E), v ∈ W → ρ g v ∈ W) :
    ∀ (g : G) (v : E), W.starProjection (ρ g v) = ρ g (W.starProjection v) := by
  intro g v
  apply W.eq_starProjection_of_mem_orthogonal
    (hInvariant g _ (W.starProjection_apply_mem v))
  simpa only [map_sub] using
    invariant_orthogonal_of_unitary ρ hUnitary W hInvariant g
      (v - W.starProjection v) (W.sub_starProjection_mem_orthogonal v)

/-- For [a group](hyp:G,hGroup) acting on [a complex inner product space](hyp:E,hNorm,hInner)
by [a norm preserving representation](hyp:ρ,hUnitary),
[an invariant complex linear subspace](hyp:W,hInvariant)
[admitting orthogonal projection](hyp:hProjection)
splits [the diagonal coefficient of any vector at any group element](hyp:ξ,g)
[as the sum of the diagonal coefficients of its two orthogonal components](goal).

Expand ξ as its projection plus its orthogonal residual. The cross terms vanish by
invariance of W and its orthogonal complement. This supplies the unnormalized identity
for the later convex decomposition; it does not assert irreducibility or extremality.
-/
theorem unitary_coefficient_eq_projection_add
    {G : Type u} [hGroup : Group G] {E : Type v} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (g : G) (v : E), ‖ρ g v‖ = ‖v‖)
    (W : Submodule ℂ E) [hProjection : W.HasOrthogonalProjection]
    (hInvariant : ∀ (g : G) (v : E), v ∈ W → ρ g v ∈ W) (ξ : E) (g : G) :
    inner ℂ ξ (ρ g ξ) =
      inner ℂ (W.starProjection ξ) (ρ g (W.starProjection ξ)) +
        inner ℂ (ξ - W.starProjection ξ) (ρ g (ξ - W.starProjection ξ)) := by
  have hp : W.starProjection ξ ∈ W := W.starProjection_apply_mem ξ
  have hq : ξ - W.starProjection ξ ∈ Wᗮ := W.sub_starProjection_mem_orthogonal ξ
  have hpq : inner ℂ (W.starProjection ξ) (ρ g (ξ - W.starProjection ξ)) = 0 :=
    W.inner_right_of_mem_orthogonal hp
      (invariant_orthogonal_of_unitary ρ hUnitary W hInvariant g _ hq)
  have hqp : inner ℂ (ξ - W.starProjection ξ) (ρ g (W.starProjection ξ)) = 0 :=
    W.inner_left_of_mem_orthogonal (hInvariant g _ hp) hq
  have hsplit : W.starProjection ξ + (ξ - W.starProjection ξ) = ξ :=
    add_sub_cancel _ _
  calc
    inner ℂ ξ (ρ g ξ) =
        inner ℂ (W.starProjection ξ + (ξ - W.starProjection ξ))
          (ρ g (W.starProjection ξ + (ξ - W.starProjection ξ))) := by rw [hsplit]
    _ = _ := by simp only [map_add, inner_add_left, inner_add_right, hpq, hqp,
      add_zero, zero_add]

end Toolkit.Tricks.Topology
