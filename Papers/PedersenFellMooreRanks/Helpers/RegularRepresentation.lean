module

public import Papers.PedersenFellMooreRanks.Helpers.CharacterAnnihilator
public import Papers.PedersenFellMooreRanks.Helpers.GroupMultipliers

/-!
# The regular representation

The left regular representation of a locally compact group G on L²(G) is a strongly continuous
unitary representation, and its coefficients vanish at infinity.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Set Filter Topology
open MeasureTheory.Measure (haar)
open scoped Pointwise InnerProductSpace ENNReal

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The [left regular representation of a locally compact group G](goal), on the square-integrable
functions for Haar measure. -/
noncomputable def regularRepresentation : GroupUnitaryRepresentation G where
  H := Lp ℂ 2 (haar : Measure G)
  op g := Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g
  map_one := map_one _
  map_mul := map_mul _
  isUnitary g := by
    have h1 (g : G) : star (Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g) *
        Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g = 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
        (Toolkit.Tricks.Topology.haarLeftRegular_norm (haar : Measure G) g)
    refine ⟨h1 g, ?_⟩
    have h2 : Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g *
        Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h3 : star (Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g) =
        Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) g⁻¹ :=
      left_inv_eq_right_inv (h1 g) h2
    rw [h3, h2]
  stronglyContinuous := Toolkit.Tricks.Topology.continuous_haarLeftRegular haar

/-- [The space of the regular representation is not zero](goal). -/
instance nontrivial_regularRepresentation : Nontrivial (regularRepresentation G).H := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  have h1 : indicatorConstLp 2 hK.isClosed.measurableSet hK.measure_lt_top.ne (1 : ℂ) ≠
      (0 : Lp ℂ 2 (haar : Measure G)) := by
    rw [Ne, ← norm_eq_zero, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one,
      one_mul]
    refine (Real.rpow_pos_of_pos ?_ _).ne'
    exact ENNReal.toReal_pos (MeasureTheory.Measure.measure_pos_of_mem_nhds _ hK1).ne'
      hK.measure_lt_top.ne
  exact ⟨⟨_, 0, h1⟩⟩

variable {G}

/-- For [square-integrable functions ξ and η](hyp:ξ,η) and [ε > 0](hyp:hε), [the coefficient ⟨λ(x)ξ,
η⟩ of the regular representation λ is smaller than ε outside a compact set](goal). -/
theorem exists_isCompact_haarLeftRegular_coefficient_lt (ξ η : Lp ℂ 2 (haar : Measure G)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Q : Set G, IsCompact Q ∧
      ∀ x ∉ Q, ‖⟪Toolkit.Tricks.Topology.haarLeftRegular haar x ξ, η⟫_ℂ‖ < ε := by
  let L (x : G) := Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) x
  have hL (x : G) (f) : ‖L x f‖ = ‖f‖ := Toolkit.Tricks.Topology.haarLeftRegular_norm haar x f
  have happ (f : Lp ℂ 2 (haar : Measure G)) {δ : ℝ} (hδ : 0 < δ) :
      ∃ (g : G → ℂ) (hg : MemLp g 2 (haar : Measure G)) (Q : Set G), IsCompact Q ∧
        (∀ x ∉ Q, g x = 0) ∧ ‖f - hg.toLp g‖ ≤ δ := by
    obtain ⟨g, Q, hg2, hg4, hQ0, hg1⟩ := exists_memLp_two_isCompact (Lp.memLp f)
      (ε := ENNReal.ofReal δ) (by simpa using hδ)
    refine ⟨g, hg4, Q, hQ0, hg1, ?_⟩
    have h1 : f - hg4.toLp g = ((Lp.memLp f).sub hg4).toLp ((f : G → ℂ) - g) := by
      rw [MemLp.toLp_sub (Lp.memLp f) hg4, Lp.toLp_coeFn]
    rw [h1, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hg2
  let δ : ℝ := min 1 (ε / (2 * (‖ξ‖ + ‖η‖ + 1)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (‖ξ‖ + ‖η‖ + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨g, hg, Q, hQ, hg0, hgξ⟩ := happ ξ hδ
  obtain ⟨k, hk, R, hR, hk0, hkη⟩ := happ η hδ
  let g' : Lp ℂ 2 (haar : Measure G) := hg.toLp g
  let k' : Lp ℂ 2 (haar : Measure G) := hk.toLp k
  have hg'le : ‖g'‖ ≤ ‖ξ‖ + 1 := by
    have h1 := norm_sub_norm_le g' ξ
    rw [norm_sub_rev] at h1
    have h2 : ‖ξ - g'‖ ≤ δ := hgξ
    linarith
  have horth (x : G) (hx : x ∉ R * Q⁻¹) : ⟪L x g', k'⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have h1 : (L x g' : G → ℂ) =ᵐ[haar] fun y ↦ g (x⁻¹ * y) := by
      have h2 := Lp.coeFn_compMeasurePreserving g' (measurePreserving_mul_left haar x⁻¹)
      refine h2.trans ?_
      exact (measurePreserving_mul_left haar x⁻¹).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
    filter_upwards [h1, hk.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
    by_cases hy : y ∈ R
    · have h3 : x⁻¹ * y ∉ Q := fun h ↦ hx
        ⟨y, hy, (x⁻¹ * y)⁻¹, Set.inv_mem_inv.mpr h, by group⟩
      rw [hg0 _ h3]
      simp
    · rw [hk0 _ hy]
      simp
  refine ⟨R * Q⁻¹, hR.mul hQ.inv, fun x hx ↦ ?_⟩
  have h1 : ⟪L x ξ, η⟫_ℂ = ⟪L x (ξ - g'), η⟫_ℂ + ⟪L x g', η - k'⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right, horth x hx]
    ring
  have h2 : ‖⟪L x ξ, η⟫_ℂ‖ ≤ δ * ‖η‖ + (‖ξ‖ + 1) * δ := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hL]
      gcongr
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hL]
      gcongr
  refine h2.trans_lt ?_
  nlinarith [norm_nonneg ξ, norm_nonneg η, mul_pos hδ hδ]

/-- For [vectors ξ and η of the space of the regular representation λ](hyp:ξ,η) and [ε >
0](hyp:hε), [the coefficient ⟨λ(x)ξ, η⟩ is smaller than ε outside a compact set](goal). -/
theorem exists_isCompact_regular_coefficient_lt (ξ η : (regularRepresentation G).H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Q : Set G, IsCompact Q ∧ ∀ x ∉ Q, ‖⟪(regularRepresentation G).op x ξ, η⟫_ℂ‖ < ε :=
  exists_isCompact_haarLeftRegular_coefficient_lt ξ η hε

end Papers.PedersenFellMooreRanks
