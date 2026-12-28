module

public import Papers.PedersenFellMooreRanks.Helpers.MooreConjugacyCounting
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Rigidity of unitary representations on commutator subgroups

Let S₀ and S be unitary representations of a group G on the same finite-dimensional space E, where
the operators S₀(g) span all operators on E. Suppose that S(q) and S₀(q) are close to each other
when q is a commutator and when q belongs to a suitable finite set. Then S(h) and S₀(h) are close to
each other for all elements h of the commutator subgroup, uniformly in h, however many commutators
are needed to write h.

Indeed W = S(h)S₀(h)⁻¹ nearly commutes with S₀(q) for the elements q of the finite set, and so W is
close to a scalar τ. When h is a product of commutators, the determinants of S(h) and of S₀(h) are
1, and so τ is close to a root of unity of order dim E. If S(h) is close to S₀(h) and κ is a
commutator, then the scalar for κh is not far from 1, and therefore it is very close to 1.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace commutatorElement

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- For [an operator W](hyp:W) and [an orthonormal basis (uᵢ)](hyp:u), [the distance of (dim E)W
from the trace of W is at most the sum of the norms of the commutators of W with the matrix
units](goal). -/
lemma norm_trace_smul_sub_le {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ E)
    (W : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E W.toLinearMap • (1 : E →L[ℂ] E) - (Module.finrank ℂ E : ℂ) • W‖ ≤
      ∑ i, ∑ j, ‖W * InnerProductSpace.rankOne ℂ (u j) (u i) -
        InnerProductSpace.rankOne ℂ (u j) (u i) * W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have h1 := sum_inner_smul_eq_trace_smul u W.toLinearMap v
  have h2 := sum_inner_smul_eq_trace_smul u (1 : E →ₗ[ℂ] E) (W v)
  rw [LinearMap.trace_one] at h2
  have h3 : (LinearMap.trace ℂ E W.toLinearMap • (1 : E →L[ℂ] E) -
      (Module.finrank ℂ E : ℂ) • W) v = ∑ i, ∑ j,
        ⟪u j, (W * InnerProductSpace.rankOne ℂ (u j) (u i) -
          InnerProductSpace.rankOne ℂ (u j) (u i) * W) v⟫_ℂ • u i := by
    rw [sub_apply, smul_apply, smul_apply, one_apply_eq_self, ← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, ← inner_sub_right]
    rfl
  rw [h3, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, u.norm_eq_one, mul_one]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [u.norm_eq_one, one_mul]
  exact ContinuousLinearMap.le_opNorm _ _

/-- [If a family of operators (Tₓ) spans all operators on E](hyp:hT), then [there are a finite set F
of indices and a constant C such that every operator W that commutes with Tₓ up to ε for x in F is
at distance at most Cε from a scalar](goal). -/
lemma exists_norm_sub_smul_one_le [Nontrivial E] {X : Type u} (T : X → E →L[ℂ] E)
    (hT : ∀ R : E →L[ℂ] E, R ∈ Submodule.span ℂ (range T)) :
    ∃ (F : Finset X) (C : ℝ), 0 ≤ C ∧ ∀ (W : E →L[ℂ] E) (ε : ℝ),
      (∀ x ∈ F, ‖W * T x - T x * W‖ ≤ ε) → ∃ τ : ℂ, ‖W - τ • (1 : E →L[ℂ] E)‖ ≤ C * ε := by
  classical
  let n := Module.finrank ℂ E
  have hn : (0 : ℝ) < n := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ E)
  let u : OrthonormalBasis (Fin n) ℂ E := stdOrthonormalBasis ℂ E
  choose c hc using fun i j ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hT (InnerProductSpace.rankOne ℂ (u j) (u i)))
  let F : Finset X := Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ (c i j).support
  let C : ℝ := ∑ i, ∑ j, ∑ x ∈ (c i j).support, ‖c i j x‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨F, C / n, by positivity, fun W ε h ↦ ?_⟩
  refine ⟨LinearMap.trace ℂ E W.toLinearMap / n, ?_⟩
  have h1 (i j) : ‖W * InnerProductSpace.rankOne ℂ (u j) (u i) -
      InnerProductSpace.rankOne ℂ (u j) (u i) * W‖ ≤ (∑ x ∈ (c i j).support, ‖c i j x‖) * ε := by
    have h2 : W * InnerProductSpace.rankOne ℂ (u j) (u i) -
        InnerProductSpace.rankOne ℂ (u j) (u i) * W =
        ∑ x ∈ (c i j).support, c i j x • (W * T x - T x * W) := by
      rw [← hc i j, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h2, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left (h x ?_) (norm_nonneg _)
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, j, hx⟩
  have h2 : ‖LinearMap.trace ℂ E W.toLinearMap • (1 : E →L[ℂ] E) - (n : ℂ) • W‖ ≤ C * ε := by
    refine (norm_trace_smul_sub_le u W).trans ?_
    simp only [C, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (h1 i j).trans_eq ?_
    rw [Finset.sum_mul]
  have h3 : W - (LinearMap.trace ℂ E W.toLinearMap / n) • (1 : E →L[ℂ] E) =
      -((n : ℂ)⁻¹ • (LinearMap.trace ℂ E W.toLinearMap • (1 : E →L[ℂ] E) - (n : ℂ) • W)) := by
    have h4 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h4, one_smul, neg_sub, div_eq_inv_mul]
  rw [h3, norm_neg, norm_smul, norm_inv, Complex.norm_natCast, div_mul_eq_mul_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h2 hn.le

/-- [For every n > 0](hyp:hn) [there is s > 0 such that |z − 1| ≤ 2|zⁿ − 1| for all complex numbers
z with |z − 1| < s](goal). -/
lemma exists_norm_sub_one_le (n : ℕ) (hn : 0 < n) :
    ∃ s : ℝ, 0 < s ∧ ∀ z : ℂ, ‖z - 1‖ < s → ‖z - 1‖ ≤ 2 * ‖z ^ n - 1‖ := by
  have hcont : Continuous fun z : ℂ ↦ ‖∑ k ∈ Finset.range n, z ^ k‖ := by fun_prop
  have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 1 / 2 < ‖∑ k ∈ Finset.range n, z ^ k‖ := by
    refine (hcont.tendsto 1).eventually (lt_mem_nhds ?_)
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    linarith
  obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨s, hs, fun z hz ↦ ?_⟩
  have h3 := h2 (show dist z 1 < s by rwa [dist_eq_norm])
  rw [← geom_sum_mul z n, norm_mul]
  nlinarith [norm_nonneg (z - 1)]

/-- [For every ω > 0](hyp:hω) [there is δ > 0 such that the determinants of two operators of norm at
most 2 whose distance is less than δ differ by less than ω](goal). -/
lemma exists_norm_det_sub_lt {ω : ℝ} (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : E →L[ℂ] E, ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → ‖A - B‖ < δ →
      ‖A.det - B.det‖ < ω := by
  have : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  have h1 := (isCompact_closedBall (0 : E →L[ℂ] E) 2).uniformContinuousOn_of_continuous
    (ContinuousLinearMap.continuous_det (𝕜 := ℂ) (E := E)).continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.mp h1 ω hω
  refine ⟨δ, hδ, fun A B hA hB hAB ↦ ?_⟩
  rw [← dist_eq_norm]
  exact h2 A (by simpa using hA) B (by simpa using hB) (by rwa [dist_eq_norm])

section Rigidity

variable {G : Type u} [Group G]

/-- Let [S₀ be a unitary representation of a group G on a finite-dimensional space E](hyp:hS₀)
[whose operators span all operators on E](hyp:hspan), and let [ρ > 0](hyp:hρ). [There are ε > 0 and
a finite subset F of G such that every unitary representation S on E that differs from S₀ by at most
ε on the commutators and on F differs from S₀ by at most ρ on the whole commutator
subgroup](goal). -/
theorem exists_commutator_rigidity [Nontrivial E] (S₀ : G →* (E →L[ℂ] E))
    (hS₀ : ∀ g v, ‖S₀ g v‖ = ‖v‖) (hspan : ∀ R : E →L[ℂ] E, R ∈ Submodule.span ℂ (range S₀))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Finset G, ∀ S : G →* (E →L[ℂ] E), (∀ g v, ‖S g v‖ = ‖v‖) →
      (∀ g x : G, ‖S ⁅g, x⁆ - S₀ ⁅g, x⁆‖ ≤ ε) → (∀ q ∈ F, ‖S q - S₀ q‖ ≤ ε) →
        ∀ h ∈ commutator G, ‖S h - S₀ h‖ ≤ ρ := by
  obtain ⟨F, C, hC, hF⟩ := exists_norm_sub_smul_one_le S₀ hspan
  obtain ⟨s, hs, hroot⟩ := exists_norm_sub_one_le (Module.finrank ℂ E) Module.finrank_pos
  let ρ' : ℝ := min ρ (s / 4)
  have hρ' : 0 < ρ' := by positivity
  obtain ⟨δ, hδ, hdet⟩ := exists_norm_det_sub_lt (E := E) (show 0 < ρ' / 4 by positivity)
  let η : ℝ := min (min (s / 4) (ρ' / 2)) (min (δ / 2) 1)
  have hη : 0 < η := by positivity
  have hηs : η ≤ s / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηρ : η ≤ ρ' / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηδ : η < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := η / (3 * C + 1)
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η := div_le_self hη.le (by linarith)
  have hCε : C * (3 * ε) ≤ η := by
    have h1 : (3 * C + 1) * ε = η := by simp only [ε]; field_simp
    nlinarith
  refine ⟨ε, hε, F, fun S hS hcomm hSF h hh ↦ ?_⟩
  have hnorm {R : G →* (E →L[ℂ] E)} (hR : ∀ g v, ‖R g v‖ = ‖v‖) (g : G) : ‖R g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hR, one_mul]
  have hmulL {R : G →* (E →L[ℂ] E)} (hR : ∀ g v, ‖R g v‖ = ‖v‖) (g : G) (T : E →L[ℂ] E) :
      ‖R g * T‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm hR g))
  have hmulR {R : G →* (E →L[ℂ] E)} (hR : ∀ g v, ‖R g v‖ = ‖v‖) (g : G) (T : E →L[ℂ] E) :
      ‖T * R g‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hnorm hR g))
  -- The operator S(h)S₀(h)⁻¹ is close to a scalar.
  have hscalar (h : G) : ∃ τ : ℂ, ‖S h * S₀ h⁻¹ - τ • (1 : E →L[ℂ] E)‖ ≤ η := by
    suffices h0 : ∀ q ∈ F, ‖S h * S₀ h⁻¹ * S₀ q - S₀ q * (S h * S₀ h⁻¹)‖ ≤ 3 * ε by
      obtain ⟨τ, hτ⟩ := hF _ _ h0
      exact ⟨τ, hτ.trans hCε⟩
    intro q hq
    have h1 : S h * S₀ h⁻¹ * S₀ q - S₀ q * (S h * S₀ h⁻¹) =
        S h * ((S₀ ⁅h⁻¹, q⁆ - S ⁅h⁻¹, q⁆) * S₀ q + S ⁅h⁻¹, q⁆ * (S₀ q - S q)) * S₀ h⁻¹ +
          (S q - S₀ q) * (S h * S₀ h⁻¹) := by
      have h2 : S₀ h⁻¹ * S₀ q = S₀ ⁅h⁻¹, q⁆ * S₀ q * S₀ h⁻¹ := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [commutatorElement_def]
        group
      have h3 : S h * (S ⁅h⁻¹, q⁆ * S q) = S q * S h := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [commutatorElement_def]
        group
      calc S h * S₀ h⁻¹ * S₀ q - S₀ q * (S h * S₀ h⁻¹)
          = S h * (S₀ h⁻¹ * S₀ q) - S₀ q * (S h * S₀ h⁻¹) := by noncomm_ring
        _ = S h * (S₀ ⁅h⁻¹, q⁆ * S₀ q * S₀ h⁻¹) - S₀ q * (S h * S₀ h⁻¹) +
            (S q * S h - S h * (S ⁅h⁻¹, q⁆ * S q)) * S₀ h⁻¹ := by
          rw [h2, h3, sub_self, zero_mul, add_zero]
        _ = _ := by noncomm_ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖S h * ((S₀ ⁅h⁻¹, q⁆ - S ⁅h⁻¹, q⁆) * S₀ q + S ⁅h⁻¹, q⁆ * (S₀ q - S q)) * S₀ h⁻¹‖ ≤
        ε + ε := by
      refine (hmulR hS₀ _ _).trans ((hmulL hS _ _).trans
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · refine (hmulR hS₀ _ _).trans ?_
        rw [norm_sub_rev]
        exact hcomm _ _
      · refine (hmulL hS _ _).trans ?_
        rw [norm_sub_rev]
        exact hSF q hq
    have h5 : ‖(S q - S₀ q) * (S h * S₀ h⁻¹)‖ ≤ ε := by
      rw [← mul_assoc]
      exact (hmulR hS₀ _ _).trans ((hmulR hS _ _).trans (hSF q hq))
    linarith
  -- On the commutator subgroup the determinants are equal to 1.
  have hdet1 {R : G →* (E →L[ℂ] E)} (h : G) (hh : h ∈ commutator G) : (R h).det = 1 := by
    let D : G →* ℂ := (LinearMap.det (M := E) (A := ℂ)).comp
      ((ContinuousLinearMap.toLinearMapRingHom (R₁ := ℂ) (M₁ := E)).toMonoidHom.comp R)
    let D' : G →* ℂˣ := D.toHomUnits
    have h1 : D' h = 1 := (Abelianization.commutator_subset_ker D') hh
    exact congrArg Units.val h1
  have hdiff (h : G) : S h - S₀ h = (S h * S₀ h⁻¹ - 1) * S₀ h := by
    rw [sub_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul]
  have hdiff' (h : G) : S h * S₀ h⁻¹ - 1 = (S h - S₀ h) * S₀ h⁻¹ := by
    rw [sub_mul, ← map_mul S₀, mul_inv_cancel, map_one]
  -- If S(h) is roughly close to S₀(h), then it is close to it.
  have hkey (h : G) (hh : h ∈ commutator G) (h1 : ‖S h - S₀ h‖ ≤ s / 2) : ‖S h - S₀ h‖ ≤ ρ' := by
    obtain ⟨τ, hτ⟩ := hscalar h
    set W := S h * S₀ h⁻¹ with hW
    have h2 : ‖W - 1‖ ≤ s / 2 := by
      rw [hdiff']
      exact (hmulR hS₀ _ _).trans h1
    have hsc (c : ℂ) : ‖c • (1 : E →L[ℂ] E)‖ = ‖c‖ := by rw [norm_smul, norm_one, mul_one]
    have h3 : ‖τ - 1‖ < s := by
      rw [← hsc, sub_smul, one_smul]
      have h4 : τ • (1 : E →L[ℂ] E) - 1 = (W - 1) - (W - τ • 1) := by abel
      rw [h4]
      refine (norm_sub_le _ _).trans_lt ?_
      linarith
    have hWn : ‖W‖ ≤ 1 := (hmulL hS _ _).trans (hnorm hS₀ _)
    have hτn : ‖τ • (1 : E →L[ℂ] E)‖ ≤ 2 := by
      have h4 : τ • (1 : E →L[ℂ] E) = W - (W - τ • 1) := by abel
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hWdet : W.det = 1 := by
      have h4 : W.det = (S h).det * (S₀ h⁻¹).det := by
        change LinearMap.det ((S h).toLinearMap * (S₀ h⁻¹).toLinearMap) = _
        rw [map_mul]
      rw [h4, hdet1 h hh, hdet1 h⁻¹ (inv_mem hh), one_mul]
    have hτdet : (τ • (1 : E →L[ℂ] E)).det = τ ^ Module.finrank ℂ E := by
      change LinearMap.det (τ • (1 : E →ₗ[ℂ] E)) = _
      rw [LinearMap.det_smul, map_one, mul_one]
    have h5 := hdet _ _ hτn (hWn.trans one_le_two) (by rw [norm_sub_rev]; exact hτ.trans_lt hηδ)
    rw [hτdet, hWdet] at h5
    have h6 := hroot τ h3
    rw [hdiff]
    refine (hmulR hS₀ _ _).trans ?_
    have h7 : W - 1 = (W - τ • 1) + (τ - 1) • (1 : E →L[ℂ] E) := by
      rw [sub_smul, one_smul]
      abel
    rw [← hW, h7]
    refine (norm_add_le _ _).trans ?_
    rw [hsc]
    linarith
  have hstep (κ h : G) (hκ : κ ∈ commutator G) (hκε : ‖S κ - S₀ κ‖ ≤ ε) (hh : h ∈ commutator G)
      (h1 : ‖S h - S₀ h‖ ≤ ρ') : ‖S (κ * h) - S₀ (κ * h)‖ ≤ ρ' := by
    refine hkey _ (mul_mem hκ hh) ?_
    have h2 : S (κ * h) - S₀ (κ * h) = (S κ - S₀ κ) * S h + S₀ κ * (S h - S₀ h) := by
      rw [map_mul, map_mul]
      noncomm_ring
    rw [h2]
    refine (norm_add_le _ _).trans
      ((add_le_add (hmulR hS _ _) (hmulL hS₀ _ _)).trans ?_)
    have h3 : ρ' ≤ s / 4 := min_le_right _ _
    linarith
  refine le_trans ?_ (min_le_left ρ (s / 4))
  have hgen : commutator G = Subgroup.closure (commutatorSet G) := commutator_eq_closure G
  have hmem (g x : G) : ⁅g, x⁆ ∈ commutator G := by
    rw [hgen]
    exact Subgroup.subset_closure ⟨g, x, rfl⟩
  have h1 : h ∈ Subgroup.closure (commutatorSet G) := hgen ▸ hh
  clear hh
  refine (Subgroup.closure_induction_left (p := fun h _ ↦ h ∈ commutator G ∧ ‖S h - S₀ h‖ ≤ ρ')
    ⟨one_mem _, ?_⟩ ?_ ?_ h1).2
  · rw [map_one, map_one, sub_self, norm_zero]
    exact hρ'.le
  · rintro _ ⟨g, x, rfl⟩ y _ hy
    exact ⟨mul_mem (hmem g x) hy.1, hstep _ y (hmem g x) (hcomm g x) hy.1 hy.2⟩
  · rintro _ ⟨g, x, rfl⟩ y _ hy
    rw [commutatorElement_inv]
    exact ⟨mul_mem (hmem x g) hy.1, hstep _ y (hmem x g) (hcomm x g) hy.1 hy.2⟩

end Rigidity

end Papers.PedersenFellMooreRanks
