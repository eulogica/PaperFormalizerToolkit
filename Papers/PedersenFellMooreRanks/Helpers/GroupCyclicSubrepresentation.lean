/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in External/TauCeti/LICENSE.
Adaptation to the paper's strongly continuous representation interface, 2026.
-/
module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarTypes
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Topology.Sequences.Small
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Analysis.InnerProductSpace.HilbertBasis.Small
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Small invariant Hilbert subrepresentations

The closed-span smallness argument follows TauCeti commit
7550358f47732d3a41117cdb6dc90d7aae03dcad,
Analysis/CStarAlgebra/Action/Covariant/Subrepresentation.lean, lines 129-186.
Restriction is constructed directly along a linear isometry, retaining strong orbit
continuity across independent Hilbert universes.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

/-- For any strongly continuous unitary representation and any vector, [there exist a
complete complex Hilbert space in the group's universe and a linear isometry into the
representation space whose range is invariant under every group operator and contains
that vector](goal).

The smallness argument adapts TauCeti Covariant/Subrepresentation.lean, lines 129-186,
specialized directly to the paper's strongly continuous unitary representation. -/
theorem groupRep_exists_smallInvariantRange {G : Type u} [Group G] [TopologicalSpace G]
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (ξ : π.H) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : K →ₗᵢ[ℂ] π.H),
      (∀ g, Set.MapsTo (π.op g) (Set.range V) (Set.range V)) ∧ ξ ∈ Set.range V := by
  let S := Submodule.span ℂ (Set.range fun g ↦ π.op g ξ)
  let W := S.topologicalClosure
  have hS (g : G) : Set.MapsTo (π.op g) S S := by
    have hm : S.map (π.op g).toLinearMap ≤ S := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨g * h, ?_⟩
      change π.op (g * h) ξ = π.op g (π.op h ξ)
      rw [π.map_mul]
      rfl
    exact fun x hx ↦ hm ⟨x, hx, rfl⟩
  have hW (g : G) : Set.MapsTo (π.op g) W W := by
    simpa only [W, Submodule.topologicalClosure_coe] using (hS g).closure (π.op g).continuous
  have : Small.{u} ℂ := small_lift.{0, u} ℂ
  have : Small.{u} (Set.range fun g ↦ π.op g ξ) := small_range _
  have : Small.{u} S := Submodule.small_span _
  have : Small.{u} (W : Set π.H) := by
    rw [Submodule.topologicalClosure_coe]
    exact Set.small_closure _
  have : Small.{u} W := this
  obtain ⟨ι, ⟨b⟩⟩ := TauCeti.exists_hilbertBasis_of_small.{u} ℂ W
  let V := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hV : Set.range V = W := by
    simp [V, Set.range_comp, b.repr.symm.surjective.range_eq]
  refine ⟨lp (fun _ : ι ↦ ℂ) 2, inferInstance, inferInstance, inferInstance, V, ?_, ?_⟩
  · intro g
    rw [hV]
    exact hW g
  · rw [hV]
    apply S.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, by simp [π.map_one]⟩


variable {G : Type u} [Group G] [TopologicalSpace G]
  (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (V : K →ₗᵢ[ℂ] π.H)
  (hV : ∀ g, Set.MapsTo (π.op g) (Set.range V) (Set.range V))

/-- Given [a strongly continuous unitary representation π](hyp:π), [a linear isometry V
into its Hilbert space](hyp:V), and [invariance of the range of V under all group
operators](hyp:hV), the [restricted operator](goal) for [a group element g](hyp:g) applies
the original operator inside that range and transports the result back along V. -/
def cyclicRestrictedOp (g : G) : K →L[ℂ] K :=
  V.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((π.op g).restrict (p := V.toLinearMap.range) (q := V.toLinearMap.range) (hV g)).comp
      V.equivRange.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace K] in
/-- Assuming the range of the isometry is invariant under every group operator,
[embedding the restricted action of a group element on a vector gives the same result
as applying the original action to the embedded vector](goal). -/
lemma cyclicRestrictedOp_intertwines (g : G) (x : K) :
    V (cyclicRestrictedOp π V hV g x) = π.op g (V x) := by
  exact congrArg Subtype.val (V.equivRange.apply_symm_apply
    ((π.op g).restrict (p := V.toLinearMap.range) (q := V.toLinearMap.range) (hV g)
      (V.equivRange x)))

/-- Given [a strongly continuous unitary representation π](hyp:π), [a linear isometry V
from a complete complex Hilbert space into its representation space](hyp:V), and
[invariance of the range of V under every group operator](hyp:hV), the [restricted
strongly continuous unitary representation](goal) acts on the smaller Hilbert space by
transporting the original action along V. -/
def cyclicRestrictedRepresentation : StronglyContinuousUnitaryRepresentation.{u, w} G := by
  let R : ContRepresentation ℂ G K := .ofMonoidHom
    { toFun := cyclicRestrictedOp π V hV
      map_one' := by
        ext x
        apply V.injective
        rw [cyclicRestrictedOp_intertwines, π.map_one]
        rfl
      map_mul' g h := by
        ext x
        apply V.injective
        rw [cyclicRestrictedOp_intertwines, π.map_mul]
        change π.op g (π.op h (V x)) =
          V (cyclicRestrictedOp π V hV g (cyclicRestrictedOp π V hV h x))
        rw [cyclicRestrictedOp_intertwines, cyclicRestrictedOp_intertwines] }
  have hu : R.IsUnitary := by
    apply (ContRepresentation.isUnitary_iff_norm_map R).mpr
    intro g x
    have hn : ‖π.op g (V x)‖ = ‖V x‖ :=
      (LinearMap.norm_map_iff_inner_map_map (π.op g)).mpr
        ((π.op g).inner_map_map_of_mem_unitary (π.isUnitary g)) (V x)
    calc ‖R g x‖ = ‖V (R g x)‖ := (V.norm_map _).symm
      _ = ‖π.op g (V x)‖ := congrArg norm (cyclicRestrictedOp_intertwines π V hV g x)
      _ = ‖V x‖ := hn
      _ = ‖x‖ := V.norm_map x
  exact
    { H := K
      op := R
      map_one := map_one R.toMonoidHom
      map_mul := map_mul R.toMonoidHom
      isUnitary g := by
        have hmem := (ContRepresentation.isUnitary_iff_mem_unitary R).mp hu g
        exact ⟨Unitary.star_mul_self_of_mem hmem, Unitary.mul_star_self_of_mem hmem⟩
      stronglyContinuous x := by
        apply V.isometry.isEmbedding.continuous_iff.mpr
        exact (π.stronglyContinuous (V x)).congr fun g ↦
          (cyclicRestrictedOp_intertwines π V hV g x).symm }

/-- Assuming the range of the isometry is invariant under every group operator,
[embedding the action of the restricted representation on a vector equals the original
representation's action on the embedded vector](goal). -/
lemma cyclicRestrictedRepresentation_intertwines (g : G) (x : K) :
    V ((cyclicRestrictedRepresentation π V hV).op g x) = π.op g (V x) :=
  cyclicRestrictedOp_intertwines π V hV g x


end Papers.PedersenFellMooreRanks
