module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Category.LightProfinite.Sequence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergingSequencePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceObstruction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices

/-! The initial multiplicative compact realization on the Banach space of convergent sequences. -/

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.BanachConvergentSequenceRealization

open Set Filter Topology TopologicalSpace BorelHierarchy FractionalOrdinal BidualImages SequenceGroups
open scoped Ordinal ENNReal

/-- The Banach space of real convergent sequences, with the supremum norm. -/
abbrev ConvergentSequences := C(OnePoint ℕ, ℝ)

theorem separableSpace_convergentSequences : SeparableSpace ConvergentSequences := by
  let : MetricSpace (OnePoint ℕ) := metrizableSpaceMetric _
  infer_instance

theorem completeSpace_convergentSequences : CompleteSpace ConvergentSequences := inferInstance

/-- Evaluation at the positive finite coordinates of the convergent sequence. -/
def sequenceEval (n : ℕ) : StrongDual ℝ ConvergentSequences :=
  ContinuousMap.evalCLM ℝ (n : OnePoint ℕ)

private theorem norm_sequenceEval_le (n : ℕ) : ‖sequenceEval n‖ ≤ 1 := by
  apply (sequenceEval n).opNorm_le_bound zero_le_one
  intro x
  change ‖x (n : OnePoint ℕ)‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using x.norm_coe_le_norm (n : OnePoint ℕ)

/-- The initial diagonal construction, with the equivalent geometric weights and Hilbert target. -/
def convergentSequenceDiagonal : ConvergentSequences →L[ℝ] RealSequenceHilbert :=
  geometricNuclearOperator sequenceEval

theorem convergentSequenceDiagonal_compact : IsCompactOperator convergentSequenceDiagonal :=
  geometricNuclearOperator_isCompactOperator _ norm_sequenceEval_le

/-- Undo the geometric weights before reading the original real sequence. -/
def decoded (y : RealSequenceHilbert) (n : ℕ) : ℝ :=
  nuclearCoordinateEval n y / nuclearCoordinateWeight n

theorem continuous_decoded (n : ℕ) : Continuous (fun y : RealSequenceHilbert ↦ decoded y n) :=
  (nuclearCoordinateEval n).continuous.div_const _

private theorem decoded_convergentSequenceDiagonal (x : ConvergentSequences) (n : ℕ) :
    decoded (convergentSequenceDiagonal x) n = x (n : OnePoint ℕ) := by
  have hCoord := congrArg (fun T : ConvergentSequences →L[ℝ] ℝ ↦ T x)
    (nuclearCoordinateEval_comp_geometricNuclearOperator sequenceEval norm_sequenceEval_le n)
  change nuclearCoordinateEval n (convergentSequenceDiagonal x) =
    nuclearCoordinateWeight n * x (n : OnePoint ℕ) at hCoord
  rw [decoded, hCoord, mul_div_cancel_left₀ _ (nuclearCoordinateWeight_pos n).ne']

theorem convergentSequenceDiagonal_injective : Function.Injective convergentSequenceDiagonal := by
  intro x y h
  have hSeq : (fun n : ℕ ↦ x (n : OnePoint ℕ)) = (fun n : ℕ ↦ y (n : OnePoint ℕ)) := by
    funext n
    rw [← decoded_convergentSequenceDiagonal, h, decoded_convergentSequenceDiagonal]
  ext p
  refine OnePoint.rec ?_ (fun n ↦ congrFun hSeq n) p
  have hContX := (OnePoint.continuous_iff_from_nat x).mp x.continuous
  have hContY := (OnePoint.continuous_iff_from_nat y).mp y.continuous
  exact tendsto_nhds_unique hContX (hSeq.symm ▸ hContY)

theorem mem_range_convergentSequenceDiagonal_iff (y : RealSequenceHilbert) :
    y ∈ range convergentSequenceDiagonal ↔ ∃ l : ℝ, Tendsto (decoded y) atTop (𝓝 l) := by
  constructor
  · rintro ⟨x, rfl⟩
    have hEq : decoded (convergentSequenceDiagonal x) = (fun n : ℕ ↦ x (n : OnePoint ℕ)) :=
      funext (decoded_convergentSequenceDiagonal x)
    rw [hEq]
    exact ⟨x OnePoint.infty, (OnePoint.continuous_iff_from_nat x).mp x.continuous⟩
  · rintro ⟨l, hl⟩
    let x : ConvergentSequences := OnePoint.continuousMapMkNat (decoded y) l hl
    refine ⟨x, ?_⟩
    ext n
    have h := decoded_convergentSequenceDiagonal x n
    change decoded (convergentSequenceDiagonal x) n = decoded y n at h
    unfold decoded at h
    have h' := (div_left_inj' (nuclearCoordinateWeight_pos n).ne').1 h
    exact h'

theorem convergentSequenceDiagonal_isPi_three :
    IsPi RealSequenceHilbert 3 (range convergentSequenceDiagonal) := by
  rw [show range convergentSequenceDiagonal =
    {y | ∃ l : ℝ, Tendsto (decoded y) atTop (𝓝 l)} from
    Set.ext mem_range_convergentSequenceDiagonal_iff]
  exact isPi_three_convergent_sequence continuous_decoded

private def pulseAmplitudes (i : ℕ) : Multiplicative ℝ :=
  Multiplicative.ofAdd (1 / ((i : ℝ) + 1))

private def realPulse (b : ℕ → ℕ → Bool) (n : ℕ) : ℝ :=
  Multiplicative.toAdd (scaledBinaryPulse pulseAmplitudes b n)

private theorem norm_realPulse_le (b : ℕ → ℕ → Bool) (n : ℕ) : ‖realPulse b n‖ ≤ 1 := by
  unfold realPulse scaledBinaryPulse
  dsimp only
  split
  · change ‖1 / ((Nat.unpair (n / 2)).1 + 1 : ℝ)‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    simp only [one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.unpair (n / 2)).1]
  · change ‖(0 : ℝ)‖ ≤ 1
    simp

private theorem norm_weightedPulse_le (b : ℕ → ℕ → Bool) (n : ℕ) :
    ‖realPulse b n • nuclearCoordinateVector n‖ ≤ ((1 : ℝ) / 2) ^ n := by
  have hVector : ‖nuclearCoordinateVector n‖ = nuclearCoordinateWeight n := by
    rw [nuclearCoordinateVector, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
      Real.norm_of_nonneg (nuclearCoordinateWeight_pos n).le]
  rw [norm_smul, hVector]
  calc
    ‖realPulse b n‖ * nuclearCoordinateWeight n ≤ nuclearCoordinateWeight n :=
      mul_le_of_le_one_left (nuclearCoordinateWeight_pos n).le (norm_realPulse_le b n)
    _ ≤ ((1 : ℝ) / 2) ^ n := by
      rw [nuclearCoordinateWeight, pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)

private def weightedPulse (b : ℕ → ℕ → Bool) : RealSequenceHilbert :=
  ∑' n, realPulse b n • nuclearCoordinateVector n

private theorem continuous_weightedPulse : Continuous weightedPulse := by
  apply continuous_tsum _ summable_geometric_two (fun n b ↦ norm_weightedPulse_le b n)
  intro n
  have hPulse : Continuous (fun b : ℕ → ℕ → Bool ↦ realPulse b n) :=
    (continuous_apply n).comp (continuous_scaledBinaryPulse pulseAmplitudes)
  exact hPulse.smul continuous_const

private theorem decoded_weightedPulse (b : ℕ → ℕ → Bool) (n : ℕ) :
    decoded (weightedPulse b) n = realPulse b n := by
  have hSum : Summable (fun m ↦ realPulse b m • nuclearCoordinateVector m) :=
    summable_geometric_two.of_norm_bounded (norm_weightedPulse_le b)
  rw [decoded, weightedPulse, ContinuousLinearMap.map_tsum _ hSum, tsum_eq_single n]
  · rw [map_smul]
    change (realPulse b n * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (nuclearCoordinateWeight n)) n)
      / nuclearCoordinateWeight n = realPulse b n
    rw [lp.coeFn_single, Pi.single_eq_same, mul_div_cancel_right₀ _ (nuclearCoordinateWeight_pos n).ne']
  · intro m hm
    rw [map_smul]
    change realPulse b m • (lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (nuclearCoordinateWeight m)) n = 0
    rw [lp.coeFn_single, Pi.single_eq_of_ne hm.symm, smul_zero]

/-- The binary-row obstruction gives the strict lower bound for the actual diagonal range. -/
theorem convergentSequenceDiagonal_not_isSigma_three :
    ¬ IsSigma RealSequenceHilbert 3 (range convergentSequenceDiagonal) := by
  have hAmplitude : Tendsto pulseAmplitudes atTop (𝓝 1) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hNontrivial (i : ℕ) : pulseAmplitudes i ≠ 1 := by
    change (1 / ((i : ℝ) + 1)) ≠ 0
    positivity
  have hPreimage : weightedPulse ⁻¹' range convergentSequenceDiagonal = eventuallyZeroBoolRows := by
    ext b
    change weightedPulse b ∈ range convergentSequenceDiagonal ↔ b ∈ eventuallyZeroBoolRows
    rw [mem_range_convergentSequenceDiagonal_iff]
    simp only [show decoded (weightedPulse b) = realPulse b from funext (decoded_weightedPulse b)]
    exact scaledBinaryPulse_converges_iff pulseAmplitudes hAmplitude hNontrivial b
  intro hSigma
  exact not_isSigma_three_eventuallyZeroBoolRows
    (hPreimage ▸ hSigma.preimage continuous_weightedPulse)

/-- The proper compact range realizes the first successor whole index. -/
theorem convergentSequenceDiagonal_borelIndex [MeasurableSpace RealSequenceHilbert]
    [BorelSpace RealSequenceHilbert] :
    range convergentSequenceDiagonal ≠ univ ∧
      ∃ hBorel : MeasurableSet (range convergentSequenceDiagonal),
        borelIndex RealSequenceHilbert (range convergentSequenceDiagonal) hBorel =
          whole CountableOrdinal.one := by
  have hSucc : ∃ a : Ordinal.{0}, CountableOrdinal.one.val = a + 1 := ⟨0, by simp [CountableOrdinal.one]⟩
  have hRank : wholeRank CountableOrdinal.one = 3 := by
    simp only [wholeRank, if_pos hSucc, successorRank]
    change (1 : Ordinal) + 1 + 1 = 3
    norm_num
  have hBorel := IsPi.measurable RealSequenceHilbert convergentSequenceDiagonal_isPi_three
  refine ⟨fun he ↦ convergentSequenceDiagonal_not_isSigma_three ?_, hBorel,
    borelIndex_eq_whole_of_exact_pi hBorel CountableOrdinal.one ?_ ?_⟩
  · rw [he]
    exact IsSigma.univ_of_pos (by norm_num)
  · rw [hRank]
    exact convergentSequenceDiagonal_isPi_three
  · rw [hRank]
    exact convergentSequenceDiagonal_not_isSigma_three

end Papers.ComplexityPolishSubgroups20261115.BanachConvergentSequenceRealization
