module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionVariationRowUpper
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceObstruction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootPolish
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology BorelHierarchy
open scoped ENNReal
open CofinalSystem

variable {G : Type*} [NormedCommGroup G]

private def variationPrefix (g : G) (N : ℕ) (n : ℕ) : G := if n ≤ N then g else 1

private theorem incrementHom_variationPrefix (g : G) (N n : ℕ) :
    incrementHom (variationPrefix g N) n = if n = N then g else 1 := by
  change (variationPrefix g N (n + 1))⁻¹ * variationPrefix g N n = _
  rcases lt_trichotomy n N with h | rfl | h
  · simp [variationPrefix, Nat.succ_le_of_lt h, h.le, h.ne]
  · simp [variationPrefix]
  · have hNext : ¬ n + 1 ≤ N := by omega
    simp [variationPrefix, h.not_ge, h.ne', hNext]

private def variationPrefixBV (g : G) (N : ℕ) : BVRows G :=
  ⟨variationPrefix g N, by
    constructor
    · apply tendsto_const_nhds.congr'
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      exact (if_neg (by omega) : variationPrefix g N n = 1).symm
    · change (∑' n : ℕ, ENNReal.ofReal ‖incrementHom (variationPrefix g N) n‖) < ⊤
      have hSum : (∑' n : ℕ, ENNReal.ofReal ‖incrementHom (variationPrefix g N) n‖) =
          ∑ n ∈ ({N} : Finset ℕ), ENNReal.ofReal ‖incrementHom (variationPrefix g N) n‖ :=
        tsum_eq_sum fun n hn ↦ by
          rw [incrementHom_variationPrefix, if_neg (fun he ↦ hn (Finset.mem_singleton.mpr he)),
            norm_one', ENNReal.ofReal_zero]
      rw [hSum, Finset.sum_singleton, incrementHom_variationPrefix, if_pos rfl]
      exact ENNReal.ofReal_lt_top⟩

private theorem variationPrefixBV_norm [CompleteSpace G] (g : G) (N : ℕ) :
    ‖variationPrefixBV g N‖ = ‖g‖ := by
  rw [bv_norm_eq_variation, show bvRowVal G (variationPrefixBV g N) = variationPrefix g N from rfl]
  have hSum : (∑' n : ℕ, ‖incrementHom (variationPrefix g N) n‖) =
      ∑ n ∈ ({N} : Finset ℕ), ‖incrementHom (variationPrefix g N) n‖ :=
    tsum_eq_sum fun n hn ↦ by
      rw [incrementHom_variationPrefix, if_neg (fun he ↦ hn (Finset.mem_singleton.mpr he)), norm_one']
  rw [hSum, Finset.sum_singleton, incrementHom_variationPrefix, if_pos rfl]

private theorem tendsto_variationPrefix (g : G) :
    Tendsto (variationPrefix g) atTop (𝓝 (fun _ : ℕ ↦ g)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_const_nhds.congr'
  refine (eventually_ge_atTop n).mono fun N hN ↦ ?_
  exact (if_pos hN : variationPrefix g N n = g).symm

/-- The manuscript's Baire argument on the complete variation-norm space.
A small nonidentity constant is the product limit of bounded-norm prefixes,
which prevents ambient closed pieces from covering bv₀. -/
theorem not_isSigma_two_finiteVariationRows [CompleteSpace G]
    (hND : ¬ DiscreteTopology G) :
    ¬ IsSigma (ℕ → G) 2 (finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) := by
  intro hSigma
  let S := finiteVariationRows (normGroupNorm G)
  obtain ⟨F, hClosed, hCover⟩ := isSigma_two_iff_exists_closed.mp hSigma
  have hFS (i : ℕ) : F i ⊆ (S : Set (ℕ → G)) := by
    intro x hx
    change x ∈ (finiteVariationRows (normGroupNorm G) : Set (ℕ → G))
    rw [hCover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  let C (i : ℕ) : Set (BVRows G) := (bvRowHom G) ⁻¹' F i
  have hc : Continuous (bvRowHom G) := continuous_pi (continuous_bvRowHom_coordinate G)
  have hCClosed (i : ℕ) : IsClosed (C i) := (hClosed i).preimage hc
  have hCCover : ⋃ i, C i = univ := by
    apply eq_univ_of_forall
    intro w
    have hw : bvRowHom G w ∈ (finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) := w.property
    rw [hCover] at hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, w, hw⟩ := nonempty_interior_of_iUnion_of_closed hCClosed hCCover
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw)
  obtain ⟨g, hNe, hT⟩ := exists_nonidentity_sequence_tendsto_one_of_nondiscrete hND
  obtain ⟨k, hSmall⟩ := Metric.tendsto_atTop.mp hT ε hε
  let a := g k
  have ha : a ≠ 1 := hNe k
  have hNorm : ‖a‖ < ε := by
    have hd := hSmall k le_rfl
    rw [dist_one_right] at hd
    exact hd
  let z := bvRowHom G w
  have hz : z ∈ S := w.property
  have hPrefixes (N : ℕ) : z * variationPrefix a N ∈ F i := by
    let v := variationPrefixBV a N
    have hD : dist (w * v) w = ‖v‖ := by
      rw [dist_eq_norm_inv_mul', inv_mul_cancel_left]
    have hv : w * v ∈ Metric.ball w ε := by
      change dist (w * v) w < ε
      rw [hD, variationPrefixBV_norm]
      exact hNorm
    have hMem : w * v ∈ C i := interior_subset (hBall hv)
    change bvRowHom G (w * v) ∈ F i at hMem
    rw [map_mul] at hMem
    exact hMem
  let c : ℕ → G := fun _ ↦ a
  have hLim : Tendsto (fun N : ℕ ↦ z * variationPrefix a N) atTop (𝓝 (z * c)) :=
    tendsto_const_nhds.mul (tendsto_variationPrefix a)
  have hClosedMem : z * c ∈ F i :=
    (hClosed i).mem_of_tendsto hLim (Eventually.of_forall hPrefixes)
  have hConst : c ∈ S := by
    have h := S.mul_mem (S.inv_mem hz) (hFS i hClosedMem)
    rw [inv_mul_cancel_left] at h
    exact h
  have hOne : Tendsto c atTop (𝓝 (1 : G)) := hConst.1
  exact ha (tendsto_nhds_unique tendsto_const_nhds hOne)

/-- The literal bv₀ row subgroup has exactly the first difference class of Pi two. -/
theorem finiteVariationRows_exact_difference_pi_two [CompleteSpace G]
    (hND : ¬ DiscreteTopology G) :
    IsDifferencePi (ℕ → G) 2 (finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) ∧
      ¬ IsSigma (ℕ → G) 2 (finiteVariationRows (normGroupNorm G) : Set (ℕ → G)) :=
  ⟨isDifferencePi_two_finiteVariationRows, not_isSigma_two_finiteVariationRows hND⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
