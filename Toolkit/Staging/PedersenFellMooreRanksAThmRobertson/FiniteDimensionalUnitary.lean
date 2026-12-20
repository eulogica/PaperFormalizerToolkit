module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Compact targets for finite dimensional unitary representations

This module isolates the finite dimensional compact-target step from irreducible
representation separation. It does not depend on Gelfand–Raikov separation or Moore groups.
Strong continuity is stated using orbit maps, not continuity in operator norm.
-/

public section

universe u

namespace Toolkit.Tricks.Topology

/-- For [a group equipped with a topology](hyp:G,hGroup,hTop) and
[a finite dimensional complex inner product space](hyp:E,hNorm,hInner,hFinite),
[a representation by continuous linear operators](hyp:ρ) that
[preserves norms](hyp:hUnitary) and [has continuous orbit maps](hyp:hContinuous),
and [detects an element](hyp:g,hg),
[gives a continuous homomorphism into a compact Hausdorff group detecting that element](goal).

The intended target is the finite dimensional unitary group. Establish compactness of
that group using a closed bounded set of operators, and continuity of the homomorphism
using a finite basis and the orbit-map hypotheses. Retain the group's universe for the
target. No irreducible-representation separation theorem is needed at this layer. -/
theorem exists_compact_hom_separating_of_finiteDimensional_unitary
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    {E : Type u} [hNorm : NormedAddCommGroup E] [hInner : InnerProductSpace ℂ E]
    [hFinite : FiniteDimensional ℂ E] (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (x : G) (v : E), ‖ρ x v‖ = ‖v‖)
    (hContinuous : ∀ v : E, Continuous (fun x : G ↦ ρ x v))
    (g : G) (hg : ρ g ≠ 1) :
    ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (f : G →ₜ* K), f g ≠ 1 := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ (E →L[ℂ] E)
  have hCompact : IsCompact (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun A hA ↦ ?_⟩
    exact A.opNorm_le_bound (by norm_num) fun v ↦ by
      simpa using (A.norm_map_of_mem_unitary hA v).le
  let : CompactSpace (unitary (E →L[ℂ] E)) := isCompact_iff_compactSpace.mp hCompact
  have hMem (x : G) : ρ x ∈ unitary (E →L[ℂ] E) := by
    have hUnit : IsUnit (ρ x) := by
      refine ⟨⟨ρ x, ρ x⁻¹, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, mul_inv_cancel, map_one]
      · rw [← map_mul, inv_mul_cancel, map_one]
    exact hUnit.mem_unitary_of_star_mul_self
      ((ρ x).norm_map_iff_adjoint_comp_self.mp (hUnitary x))
  let f : G →ₜ* unitary (E →L[ℂ] E) :=
    { toFun := fun x ↦ ⟨ρ x, hMem x⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ρ x y)
      continuous_toFun := (continuous_clm_apply.mpr hContinuous).subtype_mk hMem }
  refine ⟨unitary (E →L[ℂ] E), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, ?_⟩
  intro h
  exact hg (congrArg Subtype.val h)

end Toolkit.Tricks.Topology
