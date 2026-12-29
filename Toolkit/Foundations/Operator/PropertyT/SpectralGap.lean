module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Invariant vectors from a spectral gap inequality

Let S be a finite symmetric set of generators of a group Γ, and let Γ act by unitaries on a Hilbert
space. Put D(v) = Σ (v - s v), where s runs over S. If ε Σ ‖s v - v‖² ≤ ‖D(v)‖² for all v, with ε >
0, then the iterates of v ↦ v - D(v) / (2 |S|) converge to an invariant vector, and the distance of
v from the limit is controlled by the numbers ‖s v - v‖. Therefore unit vectors which are almost
invariant give nonzero invariant vectors. This is the easy half of the characterization of property
(T) by sums of squares in the group ring (N. Ozawa, *Noncommutative real algebraic geometry of
Kazhdan's property (T)*, J. Inst. Math. Jussieu 15 (2016)). -/

@[expose] public section

namespace Toolkit.Foundations.Operator.PropertyT

open Filter
open scoped InnerProductSpace Topology

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Laplacian D(v) = Σ (v - s v) of [a finite set S](hyp:S) in [a unitary
representation](hyp:π). -/
def laplacian (S : Finset Γ) (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (v : E) : E := ∑ s ∈ S, (v - π s v)

/-- The energy Σ ‖s v - v‖² of [a vector](hyp:v). -/
def energy (S : Finset Γ) (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (v : E) : ℝ := ∑ s ∈ S, ‖π s v - v‖ ^ 2

variable {S : Finset Γ} {π : Γ →* (E ≃ₗᵢ[ℂ] E)}

lemma energy_nonneg (v : E) : 0 ≤ energy S π v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma laplacian_sub (v w : E) : laplacian S π (v - w) = laplacian S π v - laplacian S π w := by
  rw [laplacian, laplacian, laplacian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sub]
  abel

lemma laplacian_smul (c : ℂ) (v : E) : laplacian S π (c • v) = c • laplacian S π v := by
  rw [laplacian, laplacian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_sub]

/-- [The energy is twice the quadratic form of the Laplacian](goal). -/
lemma energy_eq (v : E) : energy S π v = 2 * (⟪laplacian S π v, v⟫_ℂ).re := by
  rw [energy, laplacian, sum_inner, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 := @norm_sub_sq ℂ E _ _ _ (π s v) v
  rw [(π s).norm_map] at h1
  rw [h1, inner_sub_left, Complex.sub_re]
  have h2 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [h2]
  change ‖v‖ ^ 2 - 2 * (⟪π s v, v⟫_ℂ).re + ‖v‖ ^ 2 = _
  ring

/-- For [a symmetric set](hyp:hS), [the Laplacian is symmetric](goal). -/
lemma inner_laplacian (hS : ∀ s ∈ S, s⁻¹ ∈ S) (v w : E) :
    ⟪laplacian S π v, w⟫_ℂ = ⟪v, laplacian S π w⟫_ℂ := by
  rw [laplacian, laplacian, sum_inner, inner_sum]
  simp only [inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_nbij' (fun s ↦ s⁻¹) (fun s ↦ s⁻¹) hS hS (fun s _ ↦ inv_inv s)
    (fun s _ ↦ inv_inv s) fun s _ ↦ ?_
  have h1 := (π s⁻¹).toLinearIsometry.inner_map_map (π s v) w
  have h2 : π s⁻¹ (π s v) = v := by
    change (π s⁻¹ * π s) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  change ⟪π s⁻¹ (π s v), π s⁻¹ w⟫_ℂ = ⟪π s v, w⟫_ℂ at h1
  rw [← h1, h2]

lemma norm_laplacian_sq_le (v : E) : ‖laplacian S π v‖ ^ 2 ≤ S.card * energy S π v := by
  have h1 : ‖laplacian S π v‖ ≤ ∑ s ∈ S, ‖π s v - v‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ norm_sub_rev _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq

lemma energy_le (v : E) : energy S π v ≤ 4 * S.card * ‖v‖ ^ 2 := by
  rw [energy]
  refine (Finset.sum_le_sum (g := fun _ ↦ 4 * ‖v‖ ^ 2) fun s _ ↦ ?_).trans_eq ?_
  · have h1 : ‖π s v - v‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans_eq (by rw [(π s).norm_map]; ring)
    nlinarith [norm_nonneg (π s v - v), norm_nonneg v]
  · rw [Finset.sum_const, nsmul_eq_mul]
    ring

lemma continuous_energy : Continuous (energy S π) :=
  continuous_finsetSum _ fun s _ ↦ (((π s).continuous.sub continuous_id).norm).pow 2

/-- The averaging step v ↦ v - D(v) / (2 |S|). -/
noncomputable def averagingStep (S : Finset Γ) (π : Γ →* (E ≃ₗᵢ[ℂ] E)) (v : E) : E :=
  v - ((2 * S.card : ℝ)⁻¹ : ℂ) • laplacian S π v

/-- **Decrease of the energy**: if [S is symmetric](hyp:hS), [not empty](hyp:h0) and [ε times the
energy is at most the square of the norm of the Laplacian](hyp:h), then [an averaging step decreases
the energy by the factor 1 - ε / |S|](goal). -/
lemma energy_averagingStep_le (hS : ∀ s ∈ S, s⁻¹ ∈ S) (h0 : S.Nonempty) {ε : ℝ}
    (h : ∀ v, ε * energy S π v ≤ ‖laplacian S π v‖ ^ 2) (v : E) :
    energy S π (averagingStep S π v) ≤ (1 - ε / S.card) * energy S π v := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast h0.card_pos
  let t : ℝ := (2 * S.card : ℝ)⁻¹
  let w := laplacian S π v
  have h1 : averagingStep S π v = v - (t : ℂ) • w := by
    have h2 : (t : ℂ) = ((2 * S.card : ℝ)⁻¹ : ℂ) := by
      change (((2 * S.card : ℝ)⁻¹ : ℝ) : ℂ) = _
      push_cast
      rfl
    rw [averagingStep, h2]
  have h2 : energy S π (v - (t : ℂ) • w) =
      energy S π v - 4 * t * ‖w‖ ^ 2 + t ^ 2 * energy S π w := by
    have h3 : (⟪laplacian S π w, v⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [inner_laplacian hS]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) w
    have h4 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [energy_eq, energy_eq v, energy_eq w, laplacian_sub, laplacian_smul, inner_sub_left,
      inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    rw [h3]
    change 2 * ((⟪w, v⟫_ℂ).re - t * (⟪w, w⟫_ℂ).re - _) = 2 * (⟪w, v⟫_ℂ).re - _ + _
    rw [h4]
    ring
  rw [h1, h2]
  have h5 : t ^ 2 * energy S π w ≤ 2 * t * ‖w‖ ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_left (energy_le (S := S) (π := π) w) (sq_nonneg t)
    refine h6.trans_eq ?_
    change ((2 * S.card : ℝ)⁻¹) ^ 2 * _ = 2 * (2 * S.card : ℝ)⁻¹ * _
    field_simp
    ring
  have h6 : 2 * t * ‖w‖ ^ 2 ≥ ε / S.card * energy S π v := by
    have h7 := mul_le_mul_of_nonneg_left (h v) (by positivity : (0 : ℝ) ≤ 2 * t)
    refine ge_iff_le.mpr (le_trans (le_of_eq ?_) h7)
    change _ = 2 * (2 * S.card : ℝ)⁻¹ * _
    field_simp
  linarith

lemma norm_averagingStep_sub_sq_le (h0 : S.Nonempty) (v : E) :
    ‖averagingStep S π v - v‖ ^ 2 ≤ energy S π v / (4 * S.card) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast h0.card_pos
  have h1 : averagingStep S π v - v = -(((2 * S.card : ℝ)⁻¹ : ℂ) • laplacian S π v) := by
    rw [averagingStep]
    abel
  have h2 : ‖((2 * S.card : ℝ)⁻¹ : ℂ)‖ = (2 * S.card : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, norm_neg, norm_smul, h2, mul_pow]
  refine (mul_le_mul_of_nonneg_left (norm_laplacian_sq_le v) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- A vector fixed by a generating set is invariant. -/
lemma invariant_of_energy_eq_zero (hgen : Subgroup.closure (S : Set Γ) = ⊤) {η : E}
    (h : energy S π η = 0) (g : Γ) : π g η = η := by
  have h1 : ∀ s ∈ S, π s η = η := fun s hs ↦ by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp h s hs
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
  have hg : g ∈ Subgroup.closure (S : Set Γ) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact h1 s hs
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb =>
    rw [map_mul]
    change π a (π b η) = η
    rw [hb, ha]
  | inv a _ ha =>
    have h3 : π a⁻¹ (π a η) = η := by
      change (π a⁻¹ * π a) η = η
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rwa [ha] at h3

/-- **Invariant vectors from a spectral gap**: let [S be a finite symmetric set of generators of
Γ](hyp:hS,hgen,h0). Suppose that [ε Σ ‖s v - v‖² ≤ ‖D(v)‖² for all v](hyp:h), with [0 < ε ≤
|S|](hyp:hε,hε'). If [ξ is a unit vector](hyp:hξ) with [‖s ξ - ξ‖ at most ε / (2 |S|) for all s ∈
S](hyp:hξS), then [there is a nonzero invariant vector](goal). -/
theorem exists_invariant_of_spectralGap [CompleteSpace E] (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) (h0 : S.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ S.card) (h : ∀ v, ε * energy S π v ≤ ‖laplacian S π v‖ ^ 2) {ξ : E} (hξ : ‖ξ‖ = 1)
    (hξS : ∀ s ∈ S, ‖π s ξ - ξ‖ ≤ ε / (2 * S.card)) : ∃ η : E, η ≠ 0 ∧ ∀ g, π g η = η := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast h0.card_pos
  let δ : ℝ := ε / (2 * S.card)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    change ε / (2 * S.card) ≤ 1 / 2
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  let ρ : ℝ := 1 - δ
  have hρ : 0 ≤ ρ := by change 0 ≤ 1 - δ; linarith
  have hρ1 : ρ < 1 := by change 1 - δ < 1; linarith
  let x : ℕ → E := fun n ↦ (averagingStep S π)^[n] ξ
  have hx : ∀ n, x (n + 1) = averagingStep S π (x n) := fun n ↦ Function.iterate_succ_apply' _ n ξ
  have he0 : energy S π ξ ≤ S.card * δ ^ 2 := by
    rw [energy, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _) (hξS s hs) 2
  have he : ∀ n, energy S π (x n) ≤ (ρ ^ n) ^ 2 * (S.card * δ ^ 2) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_pow, one_mul]; exact he0
    | succ n ih =>
      rw [hx]
      refine (energy_averagingStep_le hS h0 h _).trans ?_
      have h1 : 1 - ε / S.card ≤ ρ ^ 2 := by
        have h2 : ε / S.card = 2 * δ := by change _ = 2 * (ε / (2 * S.card)); field_simp
        change _ ≤ (1 - δ) ^ 2
        rw [h2]
        nlinarith [sq_nonneg δ]
      calc (1 - ε / S.card) * energy S π (x n) ≤ ρ ^ 2 * energy S π (x n) :=
            mul_le_mul_of_nonneg_right h1 (energy_nonneg _)
        _ ≤ ρ ^ 2 * ((ρ ^ n) ^ 2 * (S.card * δ ^ 2)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = _ := by ring
  have hd : ∀ n, dist (x n) (x (n + 1)) ≤ δ / 2 * ρ ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm, hx]
    refine le_of_sq_le_sq ((norm_averagingStep_sub_sq_le h0 _).trans ?_) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine (he n).trans_eq ?_
    ring
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ (δ / 2) hρ1 hd)
  have h1 : dist (x 0) η ≤ δ / 2 / (1 - ρ) := dist_le_of_le_geometric_of_tendsto₀ ρ _ hρ1 hd hη
  have h2 : δ / 2 / (1 - ρ) = 1 / 2 := by
    change δ / 2 / (1 - (1 - δ)) = _
    rw [sub_sub_cancel]
    field_simp
  refine ⟨η, fun h3 ↦ ?_, invariant_of_energy_eq_zero hgen ?_⟩
  · rw [h2, h3, dist_zero_right] at h1
    change ‖ξ‖ ≤ _ at h1
    rw [hξ] at h1
    norm_num at h1
  · refine le_antisymm (le_of_tendsto_of_tendsto ((continuous_energy.tendsto η).comp hη) ?_
      (Eventually.of_forall he)) (energy_nonneg _)
    have h4 := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).pow 2).mul_const (S.card * δ ^ 2))
    rwa [zero_pow two_ne_zero, zero_mul] at h4

end Toolkit.Foundations.Operator.PropertyT
