module

public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CyclicUnitaryRealization
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.ExtremeCoefficientDetection
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Module.Basic
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteCoefficients
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteGeometry
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteKernel
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryContinuity
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryInvariantProjection
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.UnitaryKernelAction

/-!
# Extreme coefficients and cyclic unitary representations

The analytic separation argument is split into three obligations: find a detecting extreme
coefficient, realize a continuous positive definite coefficient by a cyclic unitary action,
and prove that extremality makes that cyclic action topologically irreducible.

Mathlib already supplies positive-kernel Hilbert spaces in RKHS.OfKernel and the C*-algebra
GNS construction in Analysis.CStarAlgebra.GelfandNaimarkSegal. Neither supplies the group action,
its strong continuity, or the pure-coefficient irreducibility theorem automatically.
No decomposition of an arbitrary unitary representation into irreducible subrepresentations
is assumed here. All Hilbert spaces remain in the group's universe.
-/

public section

universe u

namespace Toolkit.Tricks.Topology

/-- In [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC),
[a normalized continuous positive definite function](hyp:φ,hφ)
[whose value at an element differs from one](hyp:g,hDetect) guarantees
[an extreme normalized continuous positive definite function that also detects that element](goal).

This is the pure-coefficient selection step, not an assertion that all normalized continuous
positive definite functions form a compact set in the pointwise topology. A proof must obtain
the required compact face or use an integrated group C*-algebra and pure-state separation.
Continuity must survive the selection; unrestricted pointwise limits need not be continuous.
PositiveDefiniteGeometry isolates convexity and coefficient bounds first. These are
necessary prerequisites, not a compactness proof: the remaining route must construct
a compact face with continuity control or develop pure states for the integrated action.
-/
theorem exists_extreme_positiveDefinite_detecting
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G)
    (g : G) (hDetect : φ g ≠ 1) :
    ∃ ψ ∈ Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G),
      ψ g ≠ 1 := by
  exact exists_extreme_positiveDefinite_detecting_from_pure_states φ hφ g hDetect

private theorem normalized_unitary_coefficient_of_nonzero
    {G : Type u} [Group G] [TopologicalSpace G]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖)
    (hContinuous : ∀ w : E, Continuous (fun x : G ↦ ρ x w))
    (v : E) (hv : v ≠ 0) :
    ∃ φ ∈ normalizedContinuousPositiveDefiniteFunctions G,
      ∀ g : G, (‖v‖ ^ 2 : ℝ) • φ g = inner ℂ v (ρ g v) := by
  let w : E := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  refine ⟨fun g ↦ inner ℂ w (ρ g w), ?_, ?_⟩
  · refine ⟨continuous_const.inner (hContinuous w), ?_,
      posSemidef_unitary_coefficient ρ hUnitary w⟩
    simp [inner_self_eq_norm_sq_to_K, hw]
  · intro g
    change (‖v‖ ^ 2 : ℝ) • inner ℂ ((‖v‖⁻¹ : ℝ) • v)
      (ρ g ((‖v‖⁻¹ : ℝ) • v)) = _
    rw [(ρ g).map_smul_of_tower, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      smul_smul, smul_smul]
    have hn : ‖v‖ ^ 2 * ‖v‖⁻¹ * ‖v‖⁻¹ = 1 := by
      field_simp [norm_ne_zero_iff.mpr hv]
    rw [hn, one_smul]

/-- For [a topological group](hyp:G,hGroup,hTop,hG) acting on
[a complex Hilbert space](hyp:E,hNorm,hInner,hComplete) by
[a norm preserving representation](hyp:ρ,hUnitary) with
[continuous orbit maps](hyp:hContinuous), if [a vector](hyp:ξ)
[has orbit with dense complex linear span](hyp:hCyclic) and
[its diagonal coefficient is an extreme normalized continuous positive definite
function](hyp:hExtreme),
then [the representation is nonzero and every closed invariant complex subspace is zero or the
whole space](goal).

For a closed invariant subspace, unitarity makes its orthogonal complement invariant as well.
The two orthogonal projections of ξ yield a convex decomposition of its normalized
coefficient. Extremality and cyclicity force one of the projections to be zero and then
force the corresponding invariant subspace to be zero. This is a separate step from GNS.
UnitaryInvariantProjection isolates orthogonal invariance, projection commutation, and
the coefficient splitting identity. Once those are closed, normalize the two nonzero
components, apply extremality to the resulting convex combination, then use cyclicity
to turn equality of coefficients into equality of vectors.
-/
theorem irreducible_of_extreme_unitary_coefficient
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] [hComplete : CompleteSpace E]
    (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖)
    (hContinuous : ∀ w : E, Continuous (fun x : G ↦ ρ x w)) (ξ : E)
    (hCyclic : (Submodule.span ℂ (Set.range (fun x : G ↦ ρ x ξ))).topologicalClosure = ⊤)
    (hExtreme : (fun x : G ↦ inner ℂ ξ (ρ x ξ)) ∈
      Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G)) :
    Nontrivial E ∧ ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
      (∀ (x : G) (w : E), w ∈ W → ρ x w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  classical
  have hξnorm : ‖ξ‖ = 1 := by
    have hself : inner ℂ ξ ξ = 1 := by simpa using hExtreme.1.2.1
    have hsq : ‖ξ‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hself]
      rfl
    nlinarith [norm_nonneg ξ]
  have hdense : Dense (Submodule.span ℂ (Set.range (fun x : G ↦ ρ x ξ)) : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hCyclic
  constructor
  · exact ⟨⟨ξ, 0, by intro h; simp [h] at hξnorm⟩⟩
  · intro W hW hInvariant
    let : IsClosed (W : Set E) := hW
    let : CompleteSpace W := hW.completeSpace_coe
    let p := W.starProjection ξ
    let q := ξ - p
    have hp : p ∈ W := W.starProjection_apply_mem ξ
    have hq : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal ξ
    have hpq : p + q = ξ := add_sub_cancel _ _
    have hcomm (g : G) (v : E) :
        W.starProjection (ρ g v) = ρ g (W.starProjection v) :=
      starProjection_commutes_of_unitary_invariant ρ hUnitary W hInvariant g v
    have htop (hξ : ξ ∈ W) : W = ⊤ := by
      apply top_unique
      have hs : Submodule.span ℂ (Set.range (fun g : G ↦ ρ g ξ)) ≤ W := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g, rfl⟩
        exact hInvariant g ξ hξ
      intro x _
      exact closure_minimal hs hW (hdense x)
    by_cases hpzero : p = 0
    · left
      have hz : W.starProjection = 0 := by
        apply ContinuousLinearMap.ext_on hdense
        rintro _ ⟨g, rfl⟩
        change W.starProjection (ρ g ξ) = 0
        rw [hcomm]
        change ρ g p = 0
        rw [hpzero, map_zero]
      apply bot_unique
      intro x hx
      change x = 0
      rw [← W.starProjection_eq_self_iff.mpr hx, hz]
      rfl
    · right
      by_cases hqzero : q = 0
      · exact htop (sub_eq_zero.mp hqzero ▸ hp)
      · have hnorm : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
          have he := W.norm_sq_eq_add_norm_sq_starProjection ξ
          rw [Submodule.starProjection_orthogonal_val] at he
          change ‖ξ‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 at he
          rw [hξnorm] at he
          simpa using he.symm
        let r : ℝ := ‖p‖ ^ 2
        have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hpzero)
        have hs : 0 < 1 - r := by
          have hqpos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqzero)
          dsimp [r]
          linarith
        obtain ⟨f, hf, hfeval⟩ :=
          normalized_unitary_coefficient_of_nonzero ρ hUnitary hContinuous p hpzero
        obtain ⟨h, hh, hheval⟩ :=
          normalized_unitary_coefficient_of_nonzero ρ hUnitary hContinuous q hqzero
        have hqnorm : ‖q‖ ^ 2 = 1 - r := by dsimp [r]; linarith
        have hsplit (g : G) :
            inner ℂ p (ρ g p) + inner ℂ q (ρ g q) = inner ℂ ξ (ρ g ξ) := by
          exact (unitary_coefficient_eq_projection_add ρ hUnitary W hInvariant ξ g).symm
        have hdecomp : r • f + (1 - r) • h = (fun g ↦ inner ℂ ξ (ρ g ξ)) := by
          funext g
          change r • f g + (1 - r) • h g = _
          rw [← hqnorm, hfeval, hheval, hsplit]
        have hfξ : f = (fun g ↦ inner ℂ ξ (ρ g ξ)) := hExtreme.2 hf hh
          ⟨r, 1 - r, hr, hs, by ring, hdecomp⟩
        have hcross (g : G) : inner ℂ p (ρ g q) = 0 :=
          W.inner_right_of_mem_orthogonal hp
            (invariant_orthogonal_of_unitary ρ hUnitary W hInvariant g q hq)
        have hin (g : G) : inner ℂ p (ρ g ξ) = r • inner ℂ ξ (ρ g ξ) := by
          calc
            _ = inner ℂ p (ρ g (p + q)) := by rw [hpq]
            _ = inner ℂ p (ρ g p) := by
              rw [map_add, inner_add_right, hcross, add_zero]
            _ = r • inner ℂ ξ (ρ g ξ) := by rw [← hfeval, hfξ]
        have heq : innerSL ℂ p = innerSL ℂ (r • ξ) := by
          apply ContinuousLinearMap.ext_on hdense
          rintro _ ⟨g, rfl⟩
          change inner ℂ p (ρ g ξ) = inner ℂ (r • ξ) (ρ g ξ)
          rw [hin, inner_smul_left_eq_smul]
        have hpξ : p = r • ξ := by
          apply ext_inner_right ℂ
          intro x
          exact congrArg (fun T : E →L[ℂ] ℂ ↦ T x) heq
        apply htop
        have hm : r⁻¹ • p ∈ W := W.smul_mem (r⁻¹ : ℝ) hp
        simpa only [hpξ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hm

end Toolkit.Tricks.Topology
