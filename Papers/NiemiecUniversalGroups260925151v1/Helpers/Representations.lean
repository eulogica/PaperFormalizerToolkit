module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! Representation rigidity with the strong and weak operator continuity specified explicitly. -/

@[expose] public section

set_option linter.unusedVariables false

set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v

-- @env: S5
variable (G : Type u) [AddGroup G] [TopologicalSpace G]

-- @node: def:exotic-group
/-- [A group G with a topology](hyp:G) is [exotic](goal) when
[every unitary representation on any complex Hilbert space that acts continuously on
each vector sends every group element to the identity operator](step:1). -/
structure Exotic : Prop where
  trivial_unitary : ∀ (H : Type v) -- @realizes H(arbitrary Hilbert-space carrier)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] -- @realizes H(complex complete inner-product space)
    (ρ : Multiplicative G →* (H ≃ₗᵢ[ℂ] H)),
    (∀ x : H, Continuous (fun g : G ↦ ρ (Multiplicative.ofAdd g) x)) →
      ∀ g, ρ g = 1

-- @node: def:strongly-exotic-group
/-- [A group G with a topology](hyp:G) is [strongly exotic](goal) when
[every representation by bounded invertible complex linear operators on any complex
Hilbert space that is continuous in the weak operator topology sends every group element
to the identity operator](step:1). -/
structure StronglyExotic : Prop where
  trivial_weak : ∀ (H : Type v) -- @realizes H(arbitrary Hilbert-space carrier)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] -- @realizes H(complex complete inner-product space)
    (ρ : Multiplicative G →* (H ≃L[ℂ] H)),
    Continuous (fun g : G ↦
      ContinuousLinearMapWOT.ofCLM (ρ (Multiplicative.ofAdd g)).toContinuousLinearMap) →
      ∀ g, ρ g = 1

end Papers.NiemiecUniversalGroups260925151v1
