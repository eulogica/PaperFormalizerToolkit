module
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.Real.Sqrt

/-!
# Strong and weak operator convergence on the unitary group

The proof uses the Hilbert-space norm identity, not a literature axiom.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace Papers.PedersenFellMooreRanks

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a net of unitary operators and a unitary limit, [convergence of every matrix
coefficient is equivalent to norm convergence of the images of every vector](goal). -/
theorem unitary_weak_iff_strong {ι : Type v} {l : Filter ι}
    (U : ι → unitary (H →L[ℂ] H)) (V : unitary (H →L[ℂ] H)) :
    (∀ x y : H, Tendsto (fun i ↦ ⟪y, (U i : H →L[ℂ] H) x⟫_ℂ) l
      (𝓝 ⟪y, (V : H →L[ℂ] H) x⟫_ℂ)) ↔
      ∀ x : H, Tendsto (fun i ↦ (U i : H →L[ℂ] H) x) l
        (𝓝 ((V : H →L[ℂ] H) x)) := by
  constructor
  · intro hw x
    have hi := Complex.continuous_re.continuousAt.tendsto.comp
      (hw x ((V : H →L[ℂ] H) x))
    change Tendsto (fun i ↦ RCLike.re ⟪(V : H →L[ℂ] H) x,
      (U i : H →L[ℂ] H) x⟫_ℂ) l
      (𝓝 (RCLike.re ⟪(V : H →L[ℂ] H) x, (V : H →L[ℂ] H) x⟫_ℂ)) at hi
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), Unitary.norm_map] at hi
    have hs : Tendsto (fun i ↦ ‖(V : H →L[ℂ] H) x - (U i : H →L[ℂ] H) x‖ ^ 2)
        l (𝓝 0) := by
      have hc : Tendsto (fun _ : ι ↦ ‖x‖ ^ 2) l (𝓝 (‖x‖ ^ 2)) :=
        tendsto_const_nhds
      have htwo : Tendsto (fun _ : ι ↦ (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
      convert (hc.sub (htwo.mul hi)).add hc using 1
      · funext i
        rw [norm_sub_sq (𝕜 := ℂ), Unitary.norm_map, Unitary.norm_map]
      · congr 1
        ring
    have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hs
    have hd : Tendsto (fun i ↦ ‖(V : H →L[ℂ] H) x - (U i : H →L[ℂ] H) x‖)
        l (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn
    exact (tendsto_iff_norm_sub_tendsto_zero).mpr (by simpa [norm_sub_rev] using hd)
  · intro hs x y
    exact tendsto_const_nhds.inner (hs x)

/-- On the unitary operators of [a complex Hilbert space](hyp:H), [the strong operator
topology](goal) is the topology induced by evaluating operators at every vector. -/
abbrev unitaryStrongOperatorTopology : TopologicalSpace (unitary (H →L[ℂ] H)) :=
  TopologicalSpace.induced (fun U : unitary (H →L[ℂ] H) ↦ fun x : H ↦
    (U : H →L[ℂ] H) x) inferInstance

/-- On the unitary operators of [a complex Hilbert space](hyp:H), [the weak operator
topology](goal) is the topology induced by all matrix coefficients. -/
noncomputable abbrev unitaryWeakOperatorTopology : TopologicalSpace (unitary (H →L[ℂ] H)) :=
  TopologicalSpace.induced (fun U : unitary (H →L[ℂ] H) ↦
    ContinuousLinearMapWOT.ofCLM (U : H →L[ℂ] H)) inferInstance

/-- [A net of unitary operators converges in the strong operator topology to a given
unitary operator if and only if its values at every vector converge in norm to the
value of that operator](goal). -/
theorem unitaryStrongOperatorTopology_tendsto_iff {ι : Type v} {l : Filter ι}
    (U : ι → unitary (H →L[ℂ] H)) (V : unitary (H →L[ℂ] H)) :
    Tendsto U l (@nhds _ unitaryStrongOperatorTopology V) ↔
      ∀ x : H, Tendsto (fun i ↦ (U i : H →L[ℂ] H) x) l
        (𝓝 ((V : H →L[ℂ] H) x)) := by
  rw [unitaryStrongOperatorTopology, nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds

/-- [A net of unitary operators converges in the weak operator topology to a given
unitary operator if and only if every matrix coefficient converges to the corresponding
coefficient of that operator](goal). -/
theorem unitaryWeakOperatorTopology_tendsto_iff {ι : Type v} {l : Filter ι}
    (U : ι → unitary (H →L[ℂ] H)) (V : unitary (H →L[ℂ] H)) :
    Tendsto U l (@nhds _ unitaryWeakOperatorTopology V) ↔
      ∀ x y : H, Tendsto (fun i ↦ ⟪y, (U i : H →L[ℂ] H) x⟫_ℂ) l
        (𝓝 ⟪y, (V : H →L[ℂ] H) x⟫_ℂ) := by
  rw [unitaryWeakOperatorTopology, nhds_induced, tendsto_comap_iff]
  exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto

/-- [The strong and weak operator topologies on the unitary group of a complex Hilbert
space are equal](goal). -/
-- @node: lem:blackadar-unitary-operator-topologies
theorem unitaryStrongOperatorTopology_eq_weakOperatorTopology :
    unitaryStrongOperatorTopology (H := H) = unitaryWeakOperatorTopology (H := H) := by
  refine TopologicalSpace.ext_nhds fun V ↦ eq_of_forall_le_iff fun l ↦ ?_
  simp_rw [← tendsto_id', unitaryStrongOperatorTopology_tendsto_iff,
    unitaryWeakOperatorTopology_tendsto_iff]
  exact (unitary_weak_iff_strong id V).symm

end Papers.PedersenFellMooreRanks
