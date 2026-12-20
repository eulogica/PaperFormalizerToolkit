module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctorialityCoordinates
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitHyperplaneFunctional
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitTerminalDifferencePointclass

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Set BorelHierarchy
open scoped ENNReal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- Trace on the canonical limit stage of the image of the literal kernel
of the coordinate series functional. -/
def terminalHyperplane (f : ∀ n, StrongDual ℝ (A.sourceBlock n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : Set (A.stage limit).subgroup :=
  {y | Multiplicative.toAdd y.val ∈
    range (A.operator.comp (limitHyperplaneSeriesFunctional f hf).ker.subtypeL)}

theorem terminalCoordinate_of_operator_eq (x : A.Domain) (y : (A.stage limit).subgroup)
    (hxy : A.operator x = Multiplicative.toAdd y.val) (n : ℕ) :
    A.terminalCoordinate n y = x n := by
  let x₀ : A.polishRange.subgroup := ⟨Multiplicative.ofAdd (A.operator x), by
    change Multiplicative.ofAdd (A.operator x) ∈ (A.polishRange.subgroup : Set _)
    rw [A.polishRange_carrier]
    exact mem_range_self x⟩
  have hy : PolishSubgroup.inclusion (soleckiStage_contains A.polishRange limit) x₀ = y :=
    Subtype.ext hxy
  rw [← hy]
  exact A.terminalCoordinate_operator n x

theorem mem_terminalHyperplane_iff (f : ∀ n, StrongDual ℝ (A.sourceBlock n))
    (hf : ∀ n, ‖f n‖ ≤ 1) (y : (A.stage limit).subgroup) :
    y ∈ A.terminalHyperplane f hf ↔
      (Summable fun n ↦ ‖A.terminalCoordinate n y‖) ∧
      (∑' n, f n (A.terminalCoordinate n y)) = 0 := by
  let F := limitHyperplaneSeriesFunctional f hf
  change Multiplicative.toAdd y.val ∈ range (A.operator.comp F.ker.subtypeL) ↔ _
  constructor
  · rintro ⟨x, hxy⟩
    have hxy' : A.operator (x : A.Domain) = Multiplicative.toAdd y.val := hxy
    have hy : y.val ∈ A.polishRange.subgroup := by
      change y.val ∈ (A.polishRange.subgroup : Set _)
      rw [A.polishRange_carrier]
      exact ⟨(x : A.Domain), hxy'⟩
    have hx : F (x : A.Domain) = 0 := x.property
    exact ⟨(A.terminal_mem_range_iff y).mp hy, by
      simpa only [F, limitHyperplaneSeriesFunctional_apply, A.terminalCoordinate_of_operator_eq
        (x : A.Domain) y hxy'] using hx⟩
  · rintro ⟨hy, hZero⟩
    have hr := (A.terminal_mem_range_iff y).mpr hy
    change y.val ∈ (A.polishRange.subgroup : Set _) at hr
    rw [A.polishRange_carrier] at hr
    obtain ⟨x, hxy⟩ := hr
    have hKer : F x = 0 := by
      simpa only [F, limitHyperplaneSeriesFunctional_apply,
        A.terminalCoordinate_of_operator_eq x y hxy] using hZero
    exact ⟨⟨x, hKer⟩, hxy⟩

/-- The original hyperplane image is in the second multiplicative difference
class in the actual canonical terminal topology. -/
theorem isDifferencePi_two_terminalHyperplane (f : ∀ n, StrongDual ℝ (A.sourceBlock n))
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    @IsDifferencePi (A.stage limit).subgroup (A.stage limit).topology 2
      (A.terminalHyperplane f hf) := by
  let : TopologicalSpace (A.stage limit).subgroup := (A.stage limit).topology
  have hSet : A.terminalHyperplane f hf = {y |
      (Summable fun n ↦ ‖A.terminalCoordinate n y‖) ∧
      (∑' n, f n (A.terminalCoordinate n y)) = 0} :=
    Set.ext (A.mem_terminalHyperplane_iff f hf)
  rw [hSet]
  exact isDifferencePi_two_terminal_coordinate_kernel A.terminalCoordinate
    A.continuous_terminalCoordinate f hf

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
