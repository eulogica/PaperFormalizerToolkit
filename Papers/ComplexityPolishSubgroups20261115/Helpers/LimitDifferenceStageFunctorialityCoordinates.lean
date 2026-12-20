module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctoriality
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStabilization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Set Topology TopologicalSpace
open scoped ENNReal

noncomputable section

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance (n : ℕ) : PolishSpace (Multiplicative (A.targetBlock n)) :=
  inferInstanceAs (PolishSpace (A.targetBlock n))

local instance (n : ℕ) : PolishSpace (Multiplicative (A.sourceBlock n)) :=
  inferInstanceAs (PolishSpace (A.sourceBlock n))

/-- The unweighted Polish block range. The insertion and projection absorb the
weight of the coordinate in the global operator. -/
abbrev blockPolishRange (n : ℕ) := (A.block n).densePolishRange

abbrev blockStage (n : ℕ) (γ : CountableOrdinal) := soleckiStage (A.blockPolishRange n) γ

/-- Embed an unweighted block as its corresponding weighted coordinate. -/
def insertCoordinate (n : ℕ) : A.targetBlock n →L[ℝ] A.Ambient :=
  weight n • lp.singleContinuousLinearMap ℝ A.targetBlock 2 n

/-- Project to one coordinate and remove its global weight. -/
def projectCoordinate (n : ℕ) : A.Ambient →L[ℝ] A.targetBlock n :=
  (weight n)⁻¹ • lp.evalCLM ℝ A.targetBlock 2 n

theorem insertCoordinate_apply (n : ℕ) (y : A.targetBlock n) :
    A.insertCoordinate n y = lp.single 2 n (weight n • y) := by
  change weight n • lp.single 2 n y = _
  exact ((lp.singleContinuousLinearMap ℝ A.targetBlock 2 n).map_smul (weight n) y).symm

theorem projectCoordinate_apply (n : ℕ) (y : A.Ambient) :
    A.projectCoordinate n y = (weight n)⁻¹ • y n := rfl

theorem insertCoordinate_operator (n : ℕ) (x : A.sourceBlock n) :
    A.insertCoordinate n (A.blockOperator n x) = A.operator (lp.single 1 n x) := by
  rw [A.insertCoordinate_apply]
  exact (weightedOperator_single A.blockOperator A.norm_blockOperator_le n x).symm

theorem projectCoordinate_operator (n : ℕ) (x : A.Domain) :
    A.projectCoordinate n (A.operator x) = A.blockOperator n (x n) := by
  rw [A.projectCoordinate_apply, A.operator_apply, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (weight_pos n)), one_smul]

theorem insertCoordinate_mapsTo (n : ℕ) :
    MapsTo (A.insertCoordinate n).toLinearMap.toAddMonoidHom.toMultiplicative
      ((A.blockPolishRange n).subgroup : Set (Multiplicative (A.targetBlock n)))
      (A.polishRange.subgroup : Set (Multiplicative A.Ambient)) := by
  rw [(A.block n).densePolishRange_carrier, A.polishRange_carrier]
  rintro _ ⟨x, rfl⟩
  exact ⟨lp.single 1 n x, (A.insertCoordinate_operator n x).symm⟩

theorem projectCoordinate_mapsTo (n : ℕ) :
    MapsTo (A.projectCoordinate n).toLinearMap.toAddMonoidHom.toMultiplicative
      (A.polishRange.subgroup : Set (Multiplicative A.Ambient))
      ((A.blockPolishRange n).subgroup : Set (Multiplicative (A.targetBlock n))) := by
  rw [(A.block n).densePolishRange_carrier, A.polishRange_carrier]
  rintro _ ⟨x, rfl⟩
  exact ⟨x n, (A.projectCoordinate_operator n x).symm⟩

/-- Single-coordinate insertion between the actual stages. -/
def insertStage (n : ℕ) (γ : CountableOrdinal) :
    (A.blockStage n γ).subgroup →* (A.stage γ).subgroup :=
  soleckiStageHom (A.blockPolishRange n) A.polishRange
    (A.insertCoordinate n).toLinearMap.toAddMonoidHom.toMultiplicative
    (A.insertCoordinate n).continuous (A.insertCoordinate_mapsTo n) γ

/-- Normalized single-coordinate projection between the actual stages. -/
def projectStage (n : ℕ) (γ : CountableOrdinal) :
    (A.stage γ).subgroup →* (A.blockStage n γ).subgroup :=
  soleckiStageHom A.polishRange (A.blockPolishRange n)
    (A.projectCoordinate n).toLinearMap.toAddMonoidHom.toMultiplicative
    (A.projectCoordinate n).continuous (A.projectCoordinate_mapsTo n) γ

@[simp] theorem insertStage_apply (n : ℕ) (γ : CountableOrdinal) (y : (A.blockStage n γ).subgroup) :
    Multiplicative.toAdd (A.insertStage n γ y).val =
      A.insertCoordinate n (Multiplicative.toAdd y.val) := rfl

@[simp] theorem projectStage_apply (n : ℕ) (γ : CountableOrdinal) (y : (A.stage γ).subgroup) :
    Multiplicative.toAdd (A.projectStage n γ y).val =
      A.projectCoordinate n (Multiplicative.toAdd y.val) := rfl

theorem continuous_insertStage (n : ℕ) (γ : CountableOrdinal) :
    @Continuous (A.blockStage n γ).subgroup (A.stage γ).subgroup
      (A.blockStage n γ).topology (A.stage γ).topology (A.insertStage n γ) :=
  continuous_soleckiStageHom (A.blockPolishRange n) A.polishRange _
    (A.insertCoordinate n).continuous (A.insertCoordinate_mapsTo n) γ

theorem continuous_projectStage (n : ℕ) (γ : CountableOrdinal) :
    @Continuous (A.stage γ).subgroup (A.blockStage n γ).subgroup
      (A.stage γ).topology (A.blockStage n γ).topology (A.projectStage n γ) :=
  continuous_soleckiStageHom A.polishRange (A.blockPolishRange n) _
    (A.projectCoordinate n).continuous (A.projectCoordinate_mapsTo n) γ

/-- At the terminal limit, each block has passed the ordinal at which it reaches
its original Polish range. This equality includes its intrinsic topology. -/
theorem blockStage_limit_eq_range (n : ℕ) : A.blockStage n limit = A.blockPolishRange n := by
  obtain ⟨b, hb, hEq⟩ := exists_soleckiRank_stage_eq (A.blockPolishRange n)
  apply soleckiStage_eq_source_of_le_of_eq _ b limit _ (congrArg PolishSubgroup.subgroup hEq)
  exact (hb ▸ A.soleckiRank_block n).trans_lt (A.belowLimit n) |>.le

theorem blockStage_limit_le_range (n : ℕ) :
    (A.blockStage n limit).subgroup ≤ (A.blockPolishRange n).subgroup := by
  rw [A.blockStage_limit_eq_range]

/-- The block Banach space presents its operator range with the intrinsic topology. -/
def blockRangeHomeomorph (n : ℕ) :
    @Homeomorph (Multiplicative (A.sourceBlock n)) (A.blockPolishRange n).subgroup
      inferInstance (A.blockPolishRange n).topology :=
  PolishSubgroup.rangeHomeomorph (A.blockOperator n).toLinearMap.toAddMonoidHom.toMultiplicative
    (A.blockOperator n).continuous (A.block n).denseOperator_injective

/-- The coordinate in the original Banach block, recovered by the inverse of its
range homeomorphism after restricting normalized projection to the terminal stage. -/
def terminalCoordinate (n : ℕ) (y : (A.stage limit).subgroup) : A.sourceBlock n :=
  let : TopologicalSpace (A.blockPolishRange n).subgroup := (A.blockPolishRange n).topology
  Multiplicative.toAdd ((A.blockRangeHomeomorph n).symm
    (PolishSubgroup.inclusion (A.blockStage_limit_le_range n) (A.projectStage n limit y)))

theorem continuous_terminalCoordinate (n : ℕ) :
    @Continuous (A.stage limit).subgroup (A.sourceBlock n) (A.stage limit).topology
      inferInstance (A.terminalCoordinate n) := by
  let : TopologicalSpace (A.stage limit).subgroup := (A.stage limit).topology
  let : TopologicalSpace (A.blockStage n limit).subgroup := (A.blockStage n limit).topology
  let : TopologicalSpace (A.blockPolishRange n).subgroup := (A.blockPolishRange n).topology
  exact ((A.blockRangeHomeomorph n).symm.continuous.comp
    (PolishSubgroup.continuous_subgroup_inclusion (A.blockStage_limit_le_range n))).comp
    (A.continuous_projectStage n limit)

theorem blockOperator_terminalCoordinate (n : ℕ) (y : (A.stage limit).subgroup) :
    A.blockOperator n (A.terminalCoordinate n y) =
      A.projectCoordinate n (Multiplicative.toAdd y.val) := by
  let : TopologicalSpace (A.blockPolishRange n).subgroup := (A.blockPolishRange n).topology
  let z := PolishSubgroup.inclusion (A.blockStage_limit_le_range n) (A.projectStage n limit y)
  let e := A.blockRangeHomeomorph n
  have h := PolishSubgroup.coe_rangeHomeomorph_apply
    (A.blockOperator n).toLinearMap.toAddMonoidHom.toMultiplicative
    (A.blockOperator n).continuous (A.block n).denseOperator_injective (e.symm z)
  change (e (e.symm z)).val = Multiplicative.ofAdd (A.blockOperator n (A.terminalCoordinate n y)) at h
  rw [e.apply_symm_apply z] at h
  exact congrArg Multiplicative.toAdd h.symm

theorem terminalCoordinate_operator (n : ℕ) (x : A.Domain) :
    A.terminalCoordinate n (PolishSubgroup.inclusion (soleckiStage_contains A.polishRange limit)
      ⟨Multiplicative.ofAdd (A.operator x), ⟨Multiplicative.ofAdd x, rfl⟩⟩) = x n := by
  apply (A.block n).denseOperator_injective
  exact (A.blockOperator_terminalCoordinate n _).trans (A.projectCoordinate_operator n x)

theorem terminalCoordinate_ambient (n : ℕ) (y : (A.stage limit).subgroup) :
    Multiplicative.toAdd y.val n = weight n • A.blockOperator n (A.terminalCoordinate n y) := by
  rw [A.blockOperator_terminalCoordinate, A.projectCoordinate_apply, smul_smul,
    mul_inv_cancel₀ (ne_of_gt (weight_pos n)), one_smul]

/-- In the actual terminal stage, membership in the global operator's range is
exactly absolute summability of the recovered Banach coordinates. -/
theorem terminal_mem_range_iff (y : (A.stage limit).subgroup) :
    y.val ∈ A.polishRange.subgroup ↔ Summable (fun n ↦ ‖A.terminalCoordinate n y‖) := by
  change Multiplicative.toAdd y.val ∈ range (weightedOperator A.blockOperator) ↔ _
  rw [mem_range_weightedOperator_iff A.blockOperator A.norm_blockOperator_le]
  constructor
  · rintro ⟨x, hsum, hx⟩
    have hEq (n : ℕ) : A.terminalCoordinate n y = x n := by
      apply (A.block n).denseOperator_injective
      change A.blockOperator n (A.terminalCoordinate n y) = A.blockOperator n (x n)
      rw [A.blockOperator_terminalCoordinate, A.projectCoordinate_apply, hx n,
        smul_smul, inv_mul_cancel₀ (ne_of_gt (weight_pos n)), one_smul]
    simpa only [hEq] using hsum
  · intro hsum
    exact ⟨fun n ↦ A.terminalCoordinate n y, hsum, fun n ↦ A.terminalCoordinate_ambient n y⟩

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
