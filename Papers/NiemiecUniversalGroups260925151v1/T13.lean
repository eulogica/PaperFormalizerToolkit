module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.ExactHalves

/-! Iterated finite-order exact roots and their exact value scaling. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

variable (U : ℝ≥0∞ → ℕ → Type u) [∀ r N, AddCommGroup (U r N)]
  (v : ∀ r N, AddGroupNorm (U r N))

-- @node: thm:dyadic-roots
/-- Assume [the Niemiec characterization](hyp:niemiecCharacterization_of_gate) and
[the Niemiec extension property](hyp:niemiecExtensionProperty_of_gate).
For [a diameter parameter](hyp:r) [equal to one or infinity](hyp:hr) and
[a finite-order element a](hyp:ha),
[for every nonnegative integer n there is a finite-order element whose sum with itself
two to the power n times is a, and whose value is the value of a divided by two to the power
n](goal). -/
theorem dyadicRoots
    (niemiecCharacterization_of_gate : niemiecCharacterization U v)
    (niemiecExtensionProperty_of_gate :
      niemiecExtensionProperty U v niemiecCharacterization_of_gate)
    (r : ℝ≥0∞) (hr : ExactHalvesDiameterParameter r)
    (n : ℕ) -- @realizes n(nonnegative number of half iterations)
    (a : rootGroup U v niemiecCharacterization_of_gate r) (ha : IsOfFinAddOrder a) :
    ∃ b : rootGroup U v niemiecCharacterization_of_gate r,
      -- @realizes b(finite-order root depending on both n and a)
      IsOfFinAddOrder b ∧ (2 ^ n : ℕ) • b = a ∧
      v r 0 b = v r 0 a / (2 : ℝ) ^ n := by
  induction n generalizing a with
  | zero =>
      exact ⟨a, ha, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨b, hb, hba, hval⟩ := ih a ha
      obtain ⟨c, hc, hcb, hcval⟩ := exactHalves U v
        niemiecCharacterization_of_gate niemiecExtensionProperty_of_gate r hr b hb
      refine ⟨c, hc, ?_, ?_⟩
      · calc
          (2 ^ (n + 1) : ℕ) • c = (2 ^ n : ℕ) • (2 • c) := by
            rw [pow_succ, mul_nsmul]
            exact smul_comm 2 (2 ^ n) c
          _ = a := by rw [hcb, hba]
      · rw [hcval, hval, pow_succ, div_div]

end Papers.NiemiecUniversalGroups260925151v1
