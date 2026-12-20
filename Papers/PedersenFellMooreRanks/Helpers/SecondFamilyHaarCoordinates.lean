module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyProjection
public import Papers.PedersenFellMooreRanks.Helpers.FiniteOrderHaarAutomorphism

/-!
# Actual product-Haar invariance in second-family coordinates
The extra-coordinate phase has period k. Its automorphism therefore preserves every
chosen Haar measure on the complex line. Product left translations in the proved
split coordinates preserve the actual product Haar measure, without a normalization axiom.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open MeasureTheory MeasureTheory.Measure
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
local notation "HG" => firstFamilyGroup m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
local notation "GG" => secondFamilyGroup m h k hk hmk p hp hpk r hr
local notation "phase" => secondFamilyExtraPhase m h k hk hmk p hp hpk r hr
local notation "E" => secondFamilyExtraCoordinateHomeomorph m h k hk hmk p hp hpk r hr

/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k, then
[the extra-coordinate phase of every finite-group element f has k-th power one](goal). -/
lemma secondFamilyExtraPhase_pow (f : FF) : (phase f)^k = 1 := by
  change (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) ^ f.right.toAdd.val)^k = 1
  rw [← pow_mul, Nat.mul_comm f.right.toAdd.val k, pow_mul,
    phaseRoot_pow k hk.pos, one_pow]

/-- For [a positive integer m](hyp:m,h), [a prime k](hyp:k,hk) with
[m less than k](hyp:hmk), [a prime p](hyp:p,hp) [congruent to one modulo k](hyp:hpk),
[an invertible residue r modulo p](hyp:r) [of order k](hyp:hr), and
[a finite-group element f in the second family](hyp:f), the
[continuous automorphism of the additive complex line](goal) multiplies each scalar
by the extra-coordinate phase of f, with addition written multiplicatively. -/
noncomputable def secondFamilyExtraPhaseAutomorphism (f : FF) :
    Multiplicative ℂ ≃ₜ* Multiplicative ℂ := by
  have hη : phase f ≠ 0 := by
    intro hz
    have hn := secondFamilyExtraPhase_norm m h k hk hmk p hp hpk r hr f
    rw [hz, norm_zero] at hn
    norm_num at hn
  exact {
    toFun := fun z ↦ Multiplicative.ofAdd (phase f * z.toAdd)
    invFun := fun z ↦ Multiplicative.ofAdd ((phase f)⁻¹ * z.toAdd)
    left_inv := fun z ↦ by
      apply Multiplicative.toAdd.injective
      change (phase f)⁻¹ * (phase f * z.toAdd) = z.toAdd
      rw [← mul_assoc, inv_mul_cancel₀ hη, one_mul]
    right_inv := fun z ↦ by
      apply Multiplicative.toAdd.injective
      change phase f * ((phase f)⁻¹ * z.toAdd) = z.toAdd
      rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
    map_mul' := fun z t ↦ by
      apply Multiplicative.toAdd.injective
      exact mul_add _ _ _
    continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
    continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }

/-- Under positivity of m, primality of k, m less than k,
primality of p, p congruent to one modulo k, and order k for r,
[applying the extra-phase automorphism for f exactly j times to a complex scalar z
multiplies z by the j-th power of the phase of f](goal). -/
lemma secondFamilyExtraPhaseAutomorphism_iterate (f : FF) (j : ℕ) (z : Multiplicative ℂ) :
    (secondFamilyExtraPhaseAutomorphism m h k hk hmk p hp hpk r hr f :
      Multiplicative ℂ → Multiplicative ℂ)^[j] z =
      Multiplicative.ofAdd ((phase f)^j * z.toAdd) := by
  induction j with
  | zero => simp
  | succ j hj =>
    rw [Function.iterate_succ_apply', hj]
    change phase f * ((phase f)^j * z.toAdd) = (phase f)^(j + 1) * z.toAdd
    rw [pow_succ', mul_assoc]

variable [MeasurableSpace (Multiplicative ℂ)] [BorelSpace (Multiplicative ℂ)]

/-- Suppose m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k.
[Multiplication of complex scalars by the extra-coordinate phase of f preserves any
chosen Haar measure on the additive complex line](goal). -/
lemma secondFamilyExtraPhase_measurePreserving (f : FF)
    (μ : Measure (Multiplicative ℂ)) [μ.IsHaarMeasure] :
    MeasurePreserving
      (fun z : Multiplicative ℂ ↦ Multiplicative.ofAdd (phase f * z.toAdd)) μ μ := by
  have hi : (secondFamilyExtraPhaseAutomorphism m h k hk hmk p hp hpk r hr f :
      Multiplicative ℂ → Multiplicative ℂ)^[k] = id := by
    funext z
    rw [secondFamilyExtraPhaseAutomorphism_iterate, secondFamilyExtraPhase_pow, one_mul]
    rfl
  exact finiteOrderAutomorphism_measurePreserving μ
    (secondFamilyExtraPhaseAutomorphism m h k hk hmk p hp hpk r hr f) k hk.pos hi



/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k, then
[left translation by any second-family group element g, expressed in the split
complex-line and first-family coordinates, preserves the product of any chosen Haar
measures on those two factors](goal). -/
lemma secondFamilyExtraCoordinates_left_measurePreserving
    [MeasurableSpace HG] [BorelSpace HG]
    (μ : Measure (Multiplicative ℂ)) [μ.IsHaarMeasure]
    (ν : Measure HG) [ν.IsHaarMeasure] (g : GG) :
    MeasurePreserving (fun x : Multiplicative ℂ × HG ↦ (E).symm (g * E x))
      (μ.prod ν) (μ.prod ν) := by
  obtain ⟨⟨w, j⟩, rfl⟩ := (E).surjective g
  have hN := (measurePreserving_mul_left μ w).comp
    (secondFamilyExtraPhase_measurePreserving m h k hk hmk p hp hpk r hr j.right μ)
  have hK := measurePreserving_mul_left ν j
  convert hN.prod hK using 1
  funext x
  exact secondFamilyExtraCoordinate_mul m h k hk hmk p hp hpk r hr w x.1 j x.2

end Papers.PedersenFellMooreRanks



