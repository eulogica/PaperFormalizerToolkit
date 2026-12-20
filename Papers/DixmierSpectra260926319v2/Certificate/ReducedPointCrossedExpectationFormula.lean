module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedExpectation

/-!
# The identity coefficient of a finite crossed-product sum
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped BigOperators ENNReal

variable {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X]
  [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

/-- The expectation retains precisely the monomials at the group identity. -/
theorem reducedPointCrossedExpectation_monomial (f : C(X, ℂ)) (g : Γ) :
    reducedPointCrossedExpectation
      (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g) =
        if g = 1 then f else 0 := by
  apply ContinuousMap.ext
  intro x
  rw [reducedPointCrossedExpectation_apply, map_mul]
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  change reducedPointCrossedRepresentation Γ X x (reducedPointCrossedCoefficient Γ X f)
      (reducedPointCrossedRepresentation Γ X x (reducedPointCrossedGenerator Γ X g) δ) 1 =
    (if g = 1 then f else 0) x
  rw [reducedPointCrossedRepresentation_coefficient, one_smul,
    reducedPointCrossedRepresentation_generator, mul_one]
  by_cases hg : g = 1
  · subst g
    simp only [if_true, inv_one, δ, lp.single_apply_self (E := fun _ : Γ => ℂ), mul_one]
  · have hInv : g⁻¹ ≠ 1 := by simpa using hg
    simp only [if_neg hg, δ, lp.single_apply_ne (E := fun _ : Γ => ℂ) 2
      (1 : Γ) (1 : ℂ) hInv, mul_zero, ContinuousMap.zero_apply]

/-- On finite sums, the expectation is the identity Fourier coefficient. -/
theorem reducedPointCrossedExpectation_finiteSum (s : Finset Γ) (f : Γ → C(X, ℂ)) :
    reducedPointCrossedExpectation
      (∑ g ∈ s, reducedPointCrossedCoefficient Γ X (f g) * reducedPointCrossedGenerator Γ X g) =
        if (1 : Γ) ∈ s then f 1 else 0 := by
  simp only [map_sum, reducedPointCrossedExpectation_monomial, Finset.sum_ite_eq']

end Papers.DixmierSpectra260926319v2.Certificate
