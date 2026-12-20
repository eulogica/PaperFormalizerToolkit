module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugePair
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Topology TopologicalSpace
open scoped Pointwise

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H] [T1Space H]
  [ContinuousSMul ℝ H] (R : A →L[ℝ] H)

/-- The linear first-stage formula using ambient closures of positive
dilates of the source closed unit ball. -/
-- @node: def:linear-first-solecki-formula
def linearFirstStage : Set H :=
  ⋂ (r : ℝ) (_ : 0 < r), range R + closure (r • (R '' Metric.closedBall 0 1))

theorem mem_linearFirstStage_iff (z : H) :
    z ∈ linearFirstStage R ↔
      ∀ r : ℝ, 0 < r → ∃ a : A, z - R a ∈ closure (R '' Metric.closedBall 0 r) := by
  constructor
  · intro hz r hr
    have h : z ∈ range R + closure (r • (R '' Metric.closedBall 0 1)) :=
      mem_iInter.mp (mem_iInter.mp hz r) hr
    obtain ⟨_, ⟨a, rfl⟩, w, hw, rfl⟩ := h
    rw [← image_closedBall_eq_smul_unitBall R hr] at hw
    exact ⟨a, by simpa only [add_sub_cancel_left] using hw⟩
  · intro hz
    apply mem_iInter.mpr
    intro r
    apply mem_iInter.mpr
    intro hr
    obtain ⟨a, ha⟩ := hz r hr
    rw [← image_closedBall_eq_smul_unitBall R hr]
    refine ⟨R a, mem_range_self a, z - R a, ha, ?_⟩
    change R a + (z - R a) = z
    rw [add_comm, sub_add_cancel]

/-- Closure of the given Banach range in the norm on the finite-gauge submodule. -/
noncomputable def operatorGaugeClosure : Submodule ℝ (operatorGaugeSubmodule R) := by
  letI := operatorGaugeNormedAddCommGroup R
  letI := operatorGaugeNormedSpace R
  letI := operatorGaugeTopology R
  exact (operatorIntoGauge R).toLinearMap.range.topologicalClosure

theorem operatorGaugeClosure_completeSpace [CompleteSpace H] :
    letI := operatorGaugeUniformSpace R
    CompleteSpace (operatorGaugeClosure R) := by
  let := operatorGaugeUniformSpace R
  let := operatorGaugeTopology R
  let := operatorGauge_completeSpace R
  exact isClosed_closure.isComplete.completeSpace_coe

theorem operatorGaugeClosure_separableSpace [SeparableSpace A] :
    letI := operatorGaugeTopology R
    SeparableSpace (operatorGaugeClosure R) := by
  let := operatorGaugeNormedAddCommGroup R
  let := operatorGaugeTopology R
  exact (isSeparable_range (operatorIntoGauge R).continuous).closure.separableSpace

noncomputable def operatorGaugeClosureInclusion :
    letI := operatorGaugeTopology R
    operatorGaugeClosure R →L[ℝ] H :=
  letI := operatorGaugeNormedAddCommGroup R
  letI := operatorGaugeNormedSpace R
  letI := operatorGaugeTopology R
  (operatorGaugeInclusion R).comp (operatorGaugeClosure R).subtypeL

theorem operatorGaugeClosureInclusion_apply (z : operatorGaugeClosure R) :
    operatorGaugeClosureInclusion R z = z.val.val := rfl

theorem operatorGaugeClosureInclusion_injective : Function.Injective (operatorGaugeClosureInclusion R) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- The image of the gauge closure is given by the linear translate formula
using the ambient closures of the closed source balls. -/
theorem mem_operatorGaugeClosureInclusion_iff (z : H) :
    z ∈ range (operatorGaugeClosureInclusion R) ↔
      ∀ r : ℝ, 0 < r → ∃ a : A, z - R a ∈ closure (R '' Metric.closedBall 0 r) := by
  let := operatorGaugeNormedAddCommGroup R
  let := operatorGaugeTopology R
  constructor
  · rintro ⟨x, rfl⟩ r hr
    have hx : x.val ∈ closure (range (operatorIntoGauge R)) := x.property
    obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp hx r hr
    have hnorm : ‖x.val - operatorIntoGauge R a‖ ≤ r := by
      simpa only [dist_eq_norm] using ha.le
    refine ⟨a, ?_⟩
    rw [closure_image_closedBall_eq_dilate R hr]
    exact (operatorGauge_norm_le_iff_mem_dilate R hr (x.val - operatorIntoGauge R a)).mp hnorm
  · intro hz
    obtain ⟨a₀, ha₀⟩ := hz 1 one_pos
    have hDiff : z - R a₀ ∈ operatorGaugeSubmodule R := by
      refine ⟨1, one_pos, ?_⟩
      rwa [← closure_image_closedBall_eq_dilate R one_pos]
    have hSub : z ∈ operatorGaugeSubmodule R := by
      simpa only [sub_add_cancel] using (operatorGaugeSubmodule R).add_mem
        hDiff (operator_mem_gauge R a₀)
    let x : operatorGaugeSubmodule R := ⟨z, hSub⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    change x ∈ closure (range (operatorIntoGauge R))
    apply Metric.mem_closure_range_iff.mpr
    intro ε hε
    have hr : 0 < ε / 2 := by positivity
    obtain ⟨a, ha⟩ := hz (ε / 2) hr
    rw [closure_image_closedBall_eq_dilate R hr] at ha
    refine ⟨a, ?_⟩
    rw [dist_eq_norm]
    exact ((operatorGauge_norm_le_iff_mem_dilate R hr (x - operatorIntoGauge R a)).mpr ha).trans_lt (by linarith)

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
