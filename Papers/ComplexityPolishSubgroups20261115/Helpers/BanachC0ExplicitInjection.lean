module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0Target
public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearOperator
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Filter Topology TopologicalSpace BidualImages
open scoped ENNReal ZeroAtInfty

noncomputable section

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A separable real normed space has countably many dual unit-ball
functionals whose pointwise supremum of absolute values is the norm. -/
theorem exists_countable_unitBall_norming_family [SeparableSpace E] :
    ∃ h : ℕ → StrongDual ℝ E,
      (∀ n, ‖h n‖ ≤ 1) ∧
        ∀ x, IsLUB (range (fun n ↦ ‖h n x‖)) ‖x‖ := by
  let q := denseSeq E
  choose h hNorm hEval using fun n : ℕ ↦ exists_dual_vector'' ℝ (q n)
  refine ⟨h, hNorm, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact ((h n).le_opNorm x).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg x))
  · intro r hr
    have hClosed : IsClosed {y : E | ‖y‖ ≤ r + ‖y - x‖} :=
      isClosed_le continuous_norm (continuous_const.add (continuous_id.sub continuous_const).norm)
    have hSubset : range q ⊆ {y : E | ‖y‖ ≤ r + ‖y - x‖} := by
      rintro _ ⟨n, rfl⟩
      have hDist : ‖h n (q n - x)‖ ≤ ‖q n - x‖ := ((h n).le_opNorm (q n - x)).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg (q n - x)))
      change ‖q n‖ ≤ r + ‖q n - x‖
      calc
        ‖q n‖ = ‖h n (q n)‖ := by rw [hEval, norm_algebraMap', norm_norm]
        _ = ‖h n x + h n (q n - x)‖ := by rw [← map_add, add_comm x, sub_add_cancel]
        _ ≤ ‖h n x‖ + ‖h n (q n - x)‖ := norm_add_le _ _
        _ ≤ r + ‖q n - x‖ := add_le_add (hr (mem_range_self n)) hDist
    have hx := closure_minimal hSubset hClosed (denseRange_denseSeq E x)
    change ‖x‖ ≤ r + ‖x - x‖ at hx
    simpa only [sub_self, norm_zero, add_zero] using hx

private theorem tendsto_hilbertCoordinates_cofinite_zero (a : RealSequenceHilbert) :
    Tendsto (fun n ↦ a n) cofinite (𝓝 (0 : ℝ)) := by
  have hSq : Summable (fun n ↦ ‖a n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp a).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h := Metric.tendsto_nhds.mp hSq.tendsto_cofinite_zero (ε ^ 2) (by positivity)
  filter_upwards [h] with n hn
  rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hn
  rw [dist_zero_right]
  nlinarith [norm_nonneg (a n)]

/-- Map a real square-summable sequence to its scalar multiples of one fixed
target vector, now in the literal space of vanishing `Z`-valued sequences. -/
def hilbertToC0AlongLinear (z : Z) : RealSequenceHilbert →ₗ[ℝ] C₀(ℕ, Z) where
  toFun a :=
    { toFun := fun n ↦ a n • z
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite]
        have ht : Tendsto (fun n ↦ a n • z) cofinite (𝓝 ((0 : ℝ) • z)) :=
          (continuous_id.smul continuous_const).tendsto (0 : ℝ) |>.comp
            (tendsto_hilbertCoordinates_cofinite_zero a)
        simpa only [zero_smul] using ht }
  map_add' a b := by
    ext n
    change (a n + b n) • z = a n • z + b n • z
    exact add_smul _ _ _
  map_smul' r a := by
    ext n
    change (r * a n) • z = r • (a n • z)
    exact mul_smul _ _ _

def hilbertToC0Along (z : Z) : RealSequenceHilbert →L[ℝ] C₀(ℕ, Z) :=
  (hilbertToC0AlongLinear z).mkContinuous ‖z‖ fun a ↦ by
    apply (BoundedContinuousFunction.norm_le (f := (hilbertToC0AlongLinear z a).toBCF)
      (mul_nonneg (norm_nonneg z) (norm_nonneg a))).mpr
    intro n
    change ‖a n • z‖ ≤ ‖z‖ * ‖a‖
    rw [norm_smul, mul_comm ‖z‖]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) a n)
      (norm_nonneg z)

@[simp] theorem hilbertToC0Along_apply (z : Z) (a : RealSequenceHilbert) (n : ℕ) :
    hilbertToC0Along z a n = a n • z := rfl

/-- The manuscript's explicit map, obtained by postcomposing its geometric
rank-one series in real ℓ₂ with the bounded scalar-to-vector coordinate map. -/
def explicitC0Injection (h : ℕ → StrongDual ℝ E) (z : Z) : E →L[ℝ] C₀(ℕ, Z) :=
  (hilbertToC0Along z).comp (geometricNuclearOperator h)

theorem explicitC0Injection_apply (h : ℕ → StrongDual ℝ E) (hh : ∀ n, ‖h n‖ ≤ 1)
    (z : Z) (x : E) (n : ℕ) :
    explicitC0Injection h z x n = (((2 : ℝ) ^ (n + 1))⁻¹ * h n x) • z := by
  change geometricNuclearOperator h x n • z = _
  have hc : geometricNuclearOperator h x n = nuclearCoordinateWeight n * h n x :=
    DFunLike.congr_fun (nuclearCoordinateEval_comp_geometricNuclearOperator h hh n) x
  rw [hc, nuclearCoordinateWeight, one_div, inv_pow]

/-- The same operator is the norm-convergent series of the actual finite
coordinate rank-one operators in the target `c₀` space. -/
theorem explicitC0Injection_hasSum (h : ℕ → StrongDual ℝ E) (hh : ∀ n, ‖h n‖ ≤ 1) (z : Z) :
    HasSum (fun n ↦ (h n).smulRight (c0TargetSingle n (nuclearCoordinateWeight n • z)))
      (explicitC0Injection h z) := by
  let A : (E →L[ℝ] RealSequenceHilbert) →L[ℝ] E →L[ℝ] C₀(ℕ, Z) :=
    ContinuousLinearMap.compL ℝ E RealSequenceHilbert C₀(ℕ, Z) (hilbertToC0Along z)
  have hTerm (n : ℕ) : A ((h n).smulRight (nuclearCoordinateVector n)) =
      (h n).smulRight (c0TargetSingle n (nuclearCoordinateWeight n • z)) := by
    have hCoord : hilbertToC0Along z (nuclearCoordinateVector n) =
        c0TargetSingle n (nuclearCoordinateWeight n • z) := by
      ext j
      rw [hilbertToC0Along_apply, c0TargetSingle_apply, nuclearCoordinateVector]
      by_cases h : j = n
      · subst j
        rw [if_pos rfl, lp.single_apply_self]
      · rw [if_neg h, lp.single_apply_ne _ _ _ h, zero_smul]
    apply ContinuousLinearMap.ext
    intro x
    change hilbertToC0Along z (h n x • nuclearCoordinateVector n) =
      h n x • c0TargetSingle n (nuclearCoordinateWeight n • z)
    rw [map_smul, hCoord]
  have hSum := A.hasSum (geometricNuclearOperator_hasSum h hh)
  simp_rw [hTerm] at hSum
  exact hSum

theorem explicitC0Injection_compact (h : ℕ → StrongDual ℝ E) (hh : ∀ n, ‖h n‖ ≤ 1)
    (z : Z) : IsCompactOperator (explicitC0Injection h z) :=
  (geometricNuclearOperator_isCompactOperator h hh).clm_comp (hilbertToC0Along z)

theorem explicitC0Injection_injective (h : ℕ → StrongDual ℝ E) (hh : ∀ n, ‖h n‖ ≤ 1)
    (hNorming : ∀ x, IsLUB (range (fun n ↦ ‖h n x‖)) ‖x‖) {z : Z} (hz : z ≠ 0) :
    Function.Injective (explicitC0Injection h z) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply (hNorming (x - y)).2
  rintro _ ⟨n, rfl⟩
  have hZero : explicitC0Injection h z (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have heq := congrArg (fun f : C₀(ℕ, Z) ↦ f n) hZero
  change explicitC0Injection h z (x - y) n = 0 at heq
  rw [explicitC0Injection_apply h hh] at heq
  have hScalar : (((2 : ℝ) ^ (n + 1))⁻¹ * h n (x - y)) = 0 :=
    (smul_eq_zero.mp heq).resolve_right hz
  have hWeight : ((2 : ℝ) ^ (n + 1))⁻¹ ≠ 0 := by positivity
  change ‖h n (x - y)‖ ≤ 0
  rw [(mul_eq_zero.mp hScalar).resolve_left hWeight, norm_zero]

/-- The explicit compact injection into the literal `c₀(ℕ,Z)` target, for
the choice of a unit vector and a countable norming family in the manuscript. -/
theorem exists_explicitC0Injection [SeparableSpace E] [Nontrivial Z] :
    ∃ (h : ℕ → StrongDual ℝ E) (z : Z) (P : E →L[ℝ] C₀(ℕ, Z)),
      (∀ n, ‖h n‖ ≤ 1) ∧ (∀ x, IsLUB (range (fun n ↦ ‖h n x‖)) ‖x‖) ∧ ‖z‖ = 1 ∧
      Function.Injective P ∧ IsCompactOperator P ∧
      ∀ x n, P x n = (((2 : ℝ) ^ (n + 1))⁻¹ * h n x) • z := by
  obtain ⟨h, hh, hNorming⟩ := exists_countable_unitBall_norming_family (E := E)
  obtain ⟨w, hw⟩ := exists_ne (0 : Z)
  let z := ‖w‖⁻¹ • w
  have hz : ‖z‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact zero_ne_one hz
  exact ⟨h, z, explicitC0Injection h z, hh, hNorming, hz,
    explicitC0Injection_injective h hh hNorming hz₀,
    explicitC0Injection_compact h hh z, explicitC0Injection_apply h hh z⟩

end

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
