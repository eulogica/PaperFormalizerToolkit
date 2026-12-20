module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.CompleteSeparated

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Bornology Filter Function Set Topology TopologicalSpace
open scoped Uniformity

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
  [BanachTree.FrechetSpace N]

/-- The underlying linear map of the canonical strong-bidual evaluation. -/
noncomputable def canonicalStrongBidualLinear (N : Type*) [AddCommGroup N] [Module ℝ N]
    [TopologicalSpace N] [ContinuousSMul ℝ N] : N →ₗ[ℝ] StrongBidual N :=
  WeakDual.toStrongDual.toLinearMap.comp (canonicalWeakStarBidual (F := N)).toLinearMap

@[simp] theorem canonicalStrongBidualLinear_apply (x : N) (φ : StrongDual ℝ N) :
    canonicalStrongBidualLinear N x φ = φ x := rfl

set_option maxHeartbeats 800000 in
/-- A strongly bounded family of functionals on a Fréchet space is equicontinuous.
The resulting evaluation is continuous for the strong, bounded-convergence topology. -/
theorem continuous_canonicalStrongBidualLinear : Continuous (canonicalStrongBidualLinear N) := by
  let : (𝓤 N).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : BaireSpace N := inferInstance
  let : BarrelledSpace ℝ N := inferInstance
  let hGroup : IsTopologicalAddGroup (StrongBidual N) :=
    ContinuousLinearMap.topologicalAddGroup (σ := RingHom.id ℝ) (E := StrongDual ℝ N) (F := ℝ)
  let : ContinuousAdd (StrongBidual N) := hGroup.toContinuousAdd
  let J := canonicalStrongBidualLinear N
  change Continuous J.toAddMonoidHom
  apply continuous_of_tendsto_nhds_zero J.toAddMonoidHom
  rw [(ContinuousLinearMap.hasBasis_nhds_zero_of_basis (σ := RingHom.id ℝ)
    (E := StrongDual ℝ N) (Metric.nhds_basis_ball (x := (0 : ℝ)))).tendsto_right_iff]
  rintro ⟨S, ε⟩ ⟨hS, hε⟩
  let G (φ : S) : N →L[ℝ] ℝ := φ.val
  have hPoint (x : N) : IsVonNBounded ℝ (range fun φ : S ↦ G φ x) := by
    apply IsVonNBounded.subset _ (ContinuousLinearMap.isVonNBounded_image2_apply
      (R := ℝ) (σ := RingHom.id ℝ) hS (isVonNBounded_singleton (𝕜 := ℝ) x))
    rintro _ ⟨⟨φ, hφ⟩, rfl⟩
    exact ⟨φ, hφ, x, mem_singleton x, rfl⟩
  have hEqui := (PolynormableSpace.banach_steinhaus (𝓕 := G) hPoint).equicontinuous (0 : N)
  have hSmall := Metric.equicontinuousAt_iff_right.mp hEqui ε hε
  change ∀ᶠ x in 𝓝 (0 : N), ∀ φ ∈ S, φ x ∈ Metric.ball 0 ε
  filter_upwards [hSmall] with x hx φ hφ
  have hDist := hx (⟨φ, hφ⟩ : S)
  change dist (φ (0 : N)) (φ x) < ε at hDist
  rw [map_zero, dist_comm] at hDist
  exact hDist

/-- Canonical evaluation in the strong, bounded-convergence bidual. -/
noncomputable def canonicalStrongBidual (N : Type*) [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [BanachTree.FrechetSpace N] : N →L[ℝ] StrongBidual N :=
  ⟨canonicalStrongBidualLinear N, continuous_canonicalStrongBidualLinear⟩

@[simp] theorem canonicalStrongBidual_apply (x : N) (φ : StrongDual ℝ N) :
    canonicalStrongBidual N x φ = φ x := rfl

theorem canonicalStrongBidual_toWeakDual (x : N) :
    StrongDual.toWeakDual (canonicalStrongBidual N x) = canonicalWeakStarBidual x := by
  apply DFunLike.ext
  intro φ
  rfl

set_option maxHeartbeats 800000 in
/-- At each point a continuous seminorm is attained by a continuous dominated functional. -/
theorem exists_dual_eq_seminorm (p : Seminorm ℝ N) (hp : Continuous p) (x : N) :
    ∃ φ : StrongDual ℝ N, (∀ y, ‖φ y‖ ≤ p y) ∧ φ x = p x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, fun y ↦ by simpa only [zero_apply, norm_zero] using apply_nonneg p y, by simp⟩
  let e := LinearEquiv.coord ℝ N x hx
  let f : Module.Dual ℝ (ℝ ∙ x) := (p x) • e.toLinearMap
  have hBound (y : ℝ ∙ x) : ‖f y‖ ≤ p y := by
    have hy : e y • x = (y : N) := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℝ N x hx y
    change ‖p x * e y‖ ≤ p (y : N)
    apply le_of_eq
    calc
      ‖p x * e y‖ = ‖e y‖ * p x := by rw [norm_mul, Real.norm_of_nonneg (apply_nonneg p _), mul_comm]
      _ = p (e y • x) := (map_smul_eq_mul p _ _).symm
      _ = p (y : N) := congrArg p hy
  obtain ⟨g, hg, hDom⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ f hp hBound
  refine ⟨g, hDom, ?_⟩
  let v : ℝ ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
  calc
    g x = f v := hg v
    _ = p x * e v := rfl
    _ = p x := by rw [show e v = 1 from LinearEquiv.coord_self ℝ N x hx, mul_one]

set_option maxHeartbeats 800000 in
/-- The continuous functionals dominated by one continuous seminorm are bounded in the strong dual. -/
theorem isVonNBounded_dual_seminorm_polar (p : Seminorm ℝ N) (hp : Continuous p) :
    IsVonNBounded ℝ {φ : StrongDual ℝ N | ∀ x, ‖φ x‖ ≤ p x} := by
  apply (ContinuousLinearMap.isVonNBounded_iff (R := ℝ) (σ := RingHom.id ℝ)).mpr
  intro S hS
  obtain ⟨r, _, hr⟩ := ((PolynormableSpace.withSeminorms ℝ N).isVonNBounded_iff_seminorm_bounded.mp hS)
    ⟨p, hp⟩
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨r, ?_⟩
  rintro _ ⟨φ, hφ, x, hx, rfl⟩
  exact (hφ x).trans (hr x hx).le

set_option maxHeartbeats 800000 in
/-- The canonical strong-bidual evaluation induces the original uniformity. -/
theorem isUniformInducing_canonicalStrongBidual : IsUniformInducing (canonicalStrongBidual N) := by
  let J := canonicalStrongBidual N
  let : IsUniformAddGroup (StrongBidual N) :=
    ContinuousLinearMap.isUniformAddGroup (σ := RingHom.id ℝ) (E := StrongDual ℝ N) (F := ℝ)
  have hZero : 𝓝 (0 : N) = (𝓝 (0 : StrongBidual N)).comap J := by
    apply le_antisymm
    · exact Filter.map_le_iff_le_comap.mp (J.continuous.tendsto' 0 0 J.map_zero)
    · intro U hU
      let q := fun p : {p : Seminorm ℝ N // Continuous p} ↦ p.1
      have hQ : WithSeminorms q := PolynormableSpace.withSeminorms ℝ N
      obtain ⟨⟨s, ε⟩, hε, hSub⟩ := hQ.hasBasis_zero_ball.mem_iff.mp hU
      let p := s.sup q
      have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ ↦ i.property
      let P := {φ : StrongDual ℝ N | ∀ x, ‖φ x‖ ≤ p x}
      have hP : IsVonNBounded ℝ P := isVonNBounded_dual_seminorm_polar p hp
      let V := {w : StrongBidual N | ∀ φ ∈ P, w φ ∈ Metric.ball (0 : ℝ) ε}
      have hV : V ∈ 𝓝 (0 : StrongBidual N) :=
        ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℝ) hP (Metric.ball_mem_nhds 0 hε)
      refine Filter.mem_comap.mpr ⟨V, hV, ?_⟩
      intro x hx
      apply hSub
      obtain ⟨φ, hDom, hAt⟩ := exists_dual_eq_seminorm p hp x
      have hSmall := hx φ hDom
      change φ x ∈ Metric.ball (0 : ℝ) ε at hSmall
      rw [Metric.mem_ball, dist_zero_right, hAt, Real.norm_of_nonneg (apply_nonneg p x)] at hSmall
      change x ∈ p.ball 0 ε
      exact (p.mem_ball_zero).mpr hSmall
  change IsUniformInducing J
  refine ⟨?_⟩
  rw [uniformity_eq_comap_nhds_zero (StrongBidual N), uniformity_eq_comap_nhds_zero N,
    Filter.comap_comap, hZero, Filter.comap_comap]
  have hFun : (fun x : N × N ↦ J x.2 - J x.1) = fun x : N × N ↦ J (x.2 - x.1) := by
    funext x
    apply DFunLike.ext
    intro φ
    change φ x.2 - φ x.1 = φ (x.2 - x.1)
    exact (map_sub φ _ _).symm
  exact congrArg (fun f : N × N → StrongBidual N ↦ Filter.comap f (𝓝 0)) hFun

theorem isInducing_canonicalStrongBidual : IsInducing (canonicalStrongBidual N) :=
  isUniformInducing_canonicalStrongBidual.isInducing

/-- The canonical strong-bidual evaluation of an arbitrary real Fréchet space is a closed embedding. -/
theorem isClosedEmbedding_canonicalStrongBidual : IsClosedEmbedding (canonicalStrongBidual N) := by
  have hinj : Injective (canonicalStrongBidual N) := by
    intro x y hxy
    apply canonicalWeakStarBidual_injective (F := N)
    rw [← canonicalStrongBidual_toWeakDual, ← canonicalStrongBidual_toWeakDual, hxy]
  have he : IsUniformEmbedding (canonicalStrongBidual N) :=
    ⟨isUniformInducing_canonicalStrongBidual, hinj⟩
  exact he.isClosedEmbedding

end Papers.ComplexityPolishSubgroups20261115.BidualImages
