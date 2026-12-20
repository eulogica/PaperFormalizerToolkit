module
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongContinuity

/-!
Joint continuity of conjugation on the Hilbert--Schmidt space for the strong-operator
topology on unitaries. This formalizes the rank-one and finite-rank approximation argument in
`source/dixmier-two-borel-structures.tex`, around lines 1194--1197.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongContinuity
open Filter
open scoped Topology
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

def strongUnitaryToPointwise (U : H ≃ₗᵢ[ℂ] H) : H →Lₚₜ[ℂ] H :=
  ContinuousLinearMap.toPointwiseConvergenceCLM (𝕜₂ := ℂ) (σ := RingHom.id ℂ) (E := H) (F := H)
    (unitaryOperator U)

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem strongUnitary_eval_continuous (x : H) :
    Continuous (fun U : H ≃ₗᵢ[ℂ] H => U x) := by
  have h : Continuous (fun U : H ≃ₗᵢ[ℂ] H => strongUnitaryToPointwise U x) :=
    (continuous_eval_const x).comp continuous_induced_dom
  convert h using 1
  funext U
  change U x = U.toContinuousLinearEquiv x
  exact (congrFun (LinearIsometryEquiv.coe_toContinuousLinearEquiv (e := U)) x).symm

theorem strongUnitary_joint_eval_continuous :
    Continuous (fun p : (H ≃ₗᵢ[ℂ] H) × H => p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨U₀, x₀⟩
  change Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × H => p.1 p.2)
    (𝓝 (U₀, x₀)) (𝓝 (U₀ x₀))
  rw [tendsto_iff_dist_tendsto_zero]
  have hmove : Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × H => dist p.2 x₀)
      (𝓝 (U₀, x₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (continuous_snd.prodMk
      (continuous_const : Continuous fun _ : (H ≃ₗᵢ[ℂ] H) × H => x₀))).tendsto (U₀, x₀)
    change Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × H => dist p.2 x₀)
      (𝓝 (U₀, x₀)) (𝓝 (dist x₀ x₀)) at h
    simpa using h
  have heval : Continuous (fun p : (H ≃ₗᵢ[ℂ] H) × H => p.1 x₀) :=
    (strongUnitary_eval_continuous x₀).comp continuous_fst
  have hfixed : Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × H => dist (p.1 x₀) (U₀ x₀))
      (𝓝 (U₀, x₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (heval.prodMk
      (continuous_const : Continuous fun _ : (H ≃ₗᵢ[ℂ] H) × H => U₀ x₀))).tendsto (U₀, x₀)
    change Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × H => dist (p.1 x₀) (U₀ x₀))
      (𝓝 (U₀, x₀)) (𝓝 (dist (U₀ x₀) (U₀ x₀))) at h
    simpa using h
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using hmove.add hfixed)
  calc
    dist (p.1 p.2) (U₀ x₀) ≤ dist (p.1 p.2) (p.1 x₀) + dist (p.1 x₀) (U₀ x₀) :=
      dist_triangle _ _ _
    _ = dist p.2 x₀ + dist (p.1 x₀) (U₀ x₀) := by
      congr 1
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, p.1.norm_map]
theorem hsRankOne_sub_sub (hs : HilbertSchmidtIdeal H) (x y η ζ : H) :
    hsRankOne hs x η - hsRankOne hs y ζ =
      hsRankOne hs (x - y) η + hsRankOne hs y (η - ζ) := by
  apply hs.injective
  calc
    hs.toOperator (hsRankOne hs x η - hsRankOne hs y ζ) =
        hs.toOperator (hsRankOne hs x η) - hs.toOperator (hsRankOne hs y ζ) := by rw [map_sub]
    _ = InnerProductSpace.rankOne ℂ x η - InnerProductSpace.rankOne ℂ y ζ := by
      rw [hsRankOne_operator, hsRankOne_operator]
    _ = InnerProductSpace.rankOne ℂ (x - y) η +
        InnerProductSpace.rankOne ℂ y (η - ζ) := by
      ext z
      simp [InnerProductSpace.rankOne_apply]
    _ = hs.toOperator (hsRankOne hs (x - y) η + hsRankOne hs y (η - ζ)) := by
      rw [map_add, hsRankOne_operator, hsRankOne_operator]

theorem hsRankOne_sub_sub_norm_le (hs : HilbertSchmidtIdeal H) (x y η ζ : H) :
    ‖hsRankOne hs x η - hsRankOne hs y ζ‖ ≤
      ‖x - y‖ * ‖η‖ + ‖y‖ * ‖η - ζ‖ := by
  rw [hsRankOne_sub_sub]
  calc
    ‖hsRankOne hs (x - y) η + hsRankOne hs y (η - ζ)‖ ≤
        ‖hsRankOne hs (x - y) η‖ + ‖hsRankOne hs y (η - ζ)‖ := norm_add_le _ _
    _ = ‖x - y‖ * ‖η‖ + ‖y‖ * ‖η - ζ‖ := by
      rw [hsRankOne_norm, hsRankOne_norm]

noncomputable def hsRankOneMap (hs : HilbertSchmidtIdeal H) : H × H → hs.Space :=
  fun p => hsRankOne hs p.1 p.2

theorem continuous_hsRankOneMap (hs : HilbertSchmidtIdeal H) :
    Continuous (hsRankOneMap hs) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨x₀, η₀⟩
  change Tendsto (fun p : H × H => hsRankOne hs p.1 p.2)
    (𝓝 (x₀, η₀)) (𝓝 (hsRankOne hs x₀ η₀))
  have hleft : Tendsto (fun p : H × H => ‖p.1 - x₀‖) (𝓝 (x₀, η₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (continuous_fst.prodMk
      (continuous_const : Continuous fun _ : H × H => x₀))).tendsto (x₀, η₀)
    change Tendsto (fun p : H × H => dist p.1 x₀) (𝓝 (x₀, η₀)) (𝓝 (dist x₀ x₀)) at h
    simpa [dist_eq_norm] using h
  have hmiddle : Tendsto (fun p : H × H => ‖p.2‖) (𝓝 (x₀, η₀)) (𝓝 ‖η₀‖) := by
    have h := (continuous_norm.comp continuous_snd).tendsto (x₀, η₀)
    change Tendsto (fun p : H × H => ‖p.2‖) (𝓝 (x₀, η₀)) (𝓝 ‖η₀‖) at h
    exact h
  have hright : Tendsto (fun p : H × H => ‖p.2 - η₀‖) (𝓝 (x₀, η₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (continuous_snd.prodMk
      (continuous_const : Continuous fun _ : H × H => η₀))).tendsto (x₀, η₀)
    change Tendsto (fun p : H × H => dist p.2 η₀) (𝓝 (x₀, η₀)) (𝓝 (dist η₀ η₀)) at h
    simpa [dist_eq_norm] using h
  have hbound : Tendsto
      (fun p : H × H => ‖p.1 - x₀‖ * ‖p.2‖ + ‖x₀‖ * ‖p.2 - η₀‖)
      (𝓝 (x₀, η₀)) (𝓝 0) := by
    have h₁ := hleft.mul hmiddle
    have h₂ : Tendsto (fun p : H × H => ‖x₀‖ * ‖p.2 - η₀‖)
        (𝓝 (x₀, η₀)) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hright
    simpa using h₁.add h₂
  have hdist : Tendsto
      (fun p : H × H => dist (hsRankOneMap hs p) (hsRankOne hs x₀ η₀))
      (𝓝 (x₀, η₀)) (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hbound
    calc
      dist (hsRankOneMap hs p) (hsRankOne hs x₀ η₀) =
          ‖hsRankOne hs p.1 p.2 - hsRankOne hs x₀ η₀‖ := by
        simp [dist_eq_norm, hsRankOneMap]
      _ ≤ ‖p.1 - x₀‖ * ‖p.2‖ + ‖x₀‖ * ‖p.2 - η₀‖ := by
        exact hsRankOne_sub_sub_norm_le hs p.1 x₀ p.2 η₀
  exact (tendsto_iff_dist_tendsto_zero).2 hdist

theorem continuous_conjugation_hsRankOne (hs : HilbertSchmidtIdeal H) (x η : H) :
    Continuous (fun U : H ≃ₗᵢ[ℂ] H =>
      conjugationLinear hs U (hsRankOne hs x η)) := by
  have hpair : Continuous (fun U : H ≃ₗᵢ[ℂ] H => (U x, U η)) :=
    (strongUnitary_eval_continuous x).prodMk (strongUnitary_eval_continuous η)
  have h : Continuous (fun U : H ≃ₗᵢ[ℂ] H => hsRankOne hs (U x) (U η)) :=
    (continuous_hsRankOneMap hs).comp hpair
  have heq : (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U (hsRankOne hs x η)) =
      (fun U => hsRankOne hs (U x) (U η)) := by
    funext U
    exact conjugationLinear_hsRankOne hs U x η
  rw [heq]
  exact h

theorem continuous_conjugation_hsRankOneSpan (hs : HilbertSchmidtIdeal H) (x : hs.Space)
    (hx : x ∈ Submodule.span ℂ
      (Set.range fun p : H × H => hsRankOne hs p.1 p.2)) :
    Continuous (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U x) := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      exact continuous_conjugation_hsRankOne hs p.1 p.2
  | zero =>
      have hzero : (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U (0 : hs.Space)) =
          (fun _ => (0 : hs.Space)) := by
        funext U
        exact map_zero (conjugationLinear hs U)
      rw [hzero]
      exact continuous_const
  | add y z hy hz ihy ihz =>
      have hmap : (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U (y + z)) =
          (fun U => conjugationLinear hs U y + conjugationLinear hs U z) := by
        funext U
        exact map_add (conjugationLinear hs U) y z
      rw [hmap]
      exact ihy.add ihz
  | smul c y hy ih =>
      have hmap : (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U (c • y)) =
          (fun U => c • conjugationLinear hs U y) := by
        funext U
        exact map_smul (conjugationLinear hs U) c y
      rw [hmap]
      exact continuous_const.smul ih

theorem continuous_conjugation_hs (hs : HilbertSchmidtIdeal H) (x : hs.Space) :
    Continuous (fun U : H ≃ₗᵢ[ℂ] H => conjugationLinear hs U x) := by
  apply continuous_iff_continuousAt.2
  intro U₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ := Dense.exists_dist_lt
    (Papers.DixmierSpectra260926319v2.Helpers.NormalStates.hsRankOne_span_dense hs) x hε3
  have hfinite : ∀ᶠ U in 𝓝 U₀,
      dist (conjugationLinear hs U y) (conjugationLinear hs U₀ y) < ε / 3 := by
    have htendsto := (continuous_conjugation_hsRankOneSpan hs y hy).tendsto U₀
    exact (Metric.tendsto_nhds.1 htendsto) (ε / 3) hε3
  have hfirst (U : H ≃ₗᵢ[ℂ] H) :
      dist (conjugationLinear hs U x) (conjugationLinear hs U y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, conjugationLinear_norm_map]
  have hlast :
      dist (conjugationLinear hs U₀ y) (conjugationLinear hs U₀ x) = dist y x := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, conjugationLinear_norm_map]
  have hxy' : dist y x < ε / 3 := by simpa [dist_comm] using hxy
  filter_upwards [hfinite] with U hU
  calc
    dist (conjugationLinear hs U x) (conjugationLinear hs U₀ x) ≤
        dist (conjugationLinear hs U x) (conjugationLinear hs U y) +
          (dist (conjugationLinear hs U y) (conjugationLinear hs U₀ y) +
            dist (conjugationLinear hs U₀ y) (conjugationLinear hs U₀ x)) := by
      simpa [add_assoc] using
        (dist_triangle4 (conjugationLinear hs U x) (conjugationLinear hs U y)
          (conjugationLinear hs U₀ y) (conjugationLinear hs U₀ x))
    _ < ε := by
      rw [hfirst U, hlast]
      nlinarith [hxy, hxy', hU]

theorem continuous_joint_conjugation_hs (hs : HilbertSchmidtIdeal H) :
    Continuous (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
      conjugationLinear hs p.1 p.2) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨U₀, x₀⟩
  change Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
    conjugationLinear hs p.1 p.2)
    (𝓝 (U₀, x₀)) (𝓝 (conjugationLinear hs U₀ x₀))
  rw [tendsto_iff_dist_tendsto_zero]
  have hmove : Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space => dist p.2 x₀)
      (𝓝 (U₀, x₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (continuous_snd.prodMk
      (continuous_const : Continuous fun _ : (H ≃ₗᵢ[ℂ] H) × hs.Space => x₀))).tendsto
      (U₀, x₀)
    change Tendsto (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space => dist p.2 x₀)
      (𝓝 (U₀, x₀)) (𝓝 (dist x₀ x₀)) at h
    simpa using h
  have hfixedCont : Continuous (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
      conjugationLinear hs p.1 x₀) :=
    (continuous_conjugation_hs hs x₀).comp continuous_fst
  have hfixed : Tendsto
      (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
        dist (conjugationLinear hs p.1 x₀) (conjugationLinear hs U₀ x₀))
      (𝓝 (U₀, x₀)) (𝓝 0) := by
    have h := (continuous_dist.comp (hfixedCont.prodMk
      (continuous_const : Continuous fun _ : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
        conjugationLinear hs U₀ x₀))).tendsto (U₀, x₀)
    change Tendsto
      (fun p : (H ≃ₗᵢ[ℂ] H) × hs.Space =>
        dist (conjugationLinear hs p.1 x₀) (conjugationLinear hs U₀ x₀))
      (𝓝 (U₀, x₀))
      (𝓝 (dist (conjugationLinear hs U₀ x₀) (conjugationLinear hs U₀ x₀))) at h
    simpa using h
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
    (by simpa using hmove.add hfixed)
  calc
    dist (conjugationLinear hs p.1 p.2) (conjugationLinear hs U₀ x₀) ≤
        dist (conjugationLinear hs p.1 p.2) (conjugationLinear hs p.1 x₀) +
          dist (conjugationLinear hs p.1 x₀) (conjugationLinear hs U₀ x₀) :=
      dist_triangle _ _ _
    _ = dist p.2 x₀ + dist (conjugationLinear hs p.1 x₀) (conjugationLinear hs U₀ x₀) := by
      congr 1
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, conjugationLinear_norm_map]
end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology


end






