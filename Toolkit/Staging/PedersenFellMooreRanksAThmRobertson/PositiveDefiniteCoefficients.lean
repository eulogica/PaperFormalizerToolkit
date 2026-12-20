module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Continuous positive definite coefficients

Normalized continuous positive definite functions are expressed using Mathlib's positive
semidefinite matrices, with no countability assumption on the group. Unitary coefficients
provide the elementary input to the later extreme-point and cyclic-representation arguments.
This module does not assert that a unitary representation contains an irreducible summand.
-/

@[expose] public section

universe u

open scoped ComplexOrder

namespace Toolkit.Tricks.Topology

/-- For [a group equipped with a topology](hyp:G,hGroup,hTop),
[the set of normalized continuous positive definite functions](goal) consists of functions
that [are continuous](step:1), [equal one at the identity](step:2), and
[give a positive semidefinite matrix when evaluated at inverse products](step:3). -/
def normalizedContinuousPositiveDefiniteFunctions (G : Type u) [hGroup : Group G]
    [hTop : TopologicalSpace G] : Set (G → ℂ) :=
  {φ | Continuous φ ∧ φ 1 = 1 ∧ Matrix.PosSemidef (fun x y : G ↦ φ (x⁻¹ * y))}

/-- For [a group](hyp:G,hGroup) acting on
[a complex inner product space](hyp:E,hNorm,hInner) by
[a norm preserving representation](hyp:ρ,hUnitary),
[the coefficient of any vector](hyp:v) gives
[a positive semidefinite matrix of inverse products](goal).

Use preservation of inner products to identify the kernel with the Gram kernel of
x ↦ ρ x v. The group need not be finite: Matrix.PosSemidef tests finitely supported
families. Matrix.posSemidef_gram is reusable on each finite support, or the double
Finsupp sum can be rewritten as the squared norm of a finite linear combination.
The existing Gram theorem requires a finite index type: do not try to synthesize
finiteness of the group. LinearMap.norm_map_iff_inner_map_map identifies the kernel
with the Gram entries after applying the operator at x to both inner-product arguments.
-/
theorem posSemidef_unitary_coefficient
    {G : Type u} [hGroup : Group G] {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖) (v : E) :
    Matrix.PosSemidef (fun x y : G ↦ inner ℂ v (ρ (x⁻¹ * y) v)) := by
  classical
  have hkernel (x y : G) :
      inner ℂ v (ρ (x⁻¹ * y) v) = inner ℂ (ρ x v) (ρ y v) := by
    have h := (LinearMap.norm_map_iff_inner_map_map (ρ x)).mp (hUnitary x)
      v (ρ (x⁻¹ * y) v)
    simpa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using h.symm
  simp_rw [hkernel]
  refine ⟨Matrix.isHermitian_gram ℂ (fun x ↦ ρ x v), fun c ↦ ?_⟩
  have hnonneg : 0 ≤ inner ℂ (∑ x ∈ c.support, c x • ρ x v)
      (∑ x ∈ c.support, c x • ρ x v) := by
    rw [RCLike.le_iff_re_im]
    exact ⟨inner_self_nonneg, (inner_self_im _).symm⟩
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum] at hnonneg
  rw [Finset.sum_comm] at hnonneg
  simpa only [Finsupp.sum, mul_assoc, mul_comm, mul_left_comm, RCLike.star_def] using hnonneg

/-- Given [a group equipped with a topology](hyp:G,hGroup,hTop) acting on
[a complex inner product space](hyp:E,hNorm,hInner) by
[a representation](hyp:ρ) that [preserves norms](hyp:hUnitary) and
[has continuous orbit maps](hyp:hContinuous),
[a vector moved by a group element](hyp:g,v,hMoved) yields
[a normalized continuous positive definite function whose value at that element is not one](goal).

The moved vector is nonzero. Normalize it to norm one and take its diagonal coefficient.
The preceding Gram-kernel lemma proves positivity; norm preservation and the squared norm
of the displacement prove detection. No local compactness, completeness, pure-state theorem,
or irreducible-representation theorem is needed for this step.
For detection, equality of the normalized coefficient with one would give zero squared
norm for the displacement, since the operator preserves the normalized vector's norm.
-/
theorem exists_normalized_positiveDefinite_detecting_of_unitary_moved
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    {E : Type u} [hNorm : NormedAddCommGroup E] [hInner : InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖)
    (hContinuous : ∀ w : E, Continuous (fun x : G ↦ ρ x w))
    (g : G) (v : E) (hMoved : ρ g v ≠ v) :
    ∃ φ ∈ normalizedContinuousPositiveDefiniteFunctions G, φ g ≠ 1 := by
  have hv : v ≠ 0 := by
    intro hv
    apply hMoved
    simp [hv]
  let w : E := (‖v‖⁻¹ : ℂ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hwMoved : ρ g w ≠ w := by
    intro heq
    apply hMoved
    have hc : (‖v‖⁻¹ : ℂ) ≠ 0 := by simpa using hv
    exact (smul_right_injective E hc) (by simpa [w] using heq)
  refine ⟨fun x ↦ inner ℂ w (ρ x w), ?_, ?_⟩
  · refine ⟨continuous_const.inner (hContinuous w), ?_,
      posSemidef_unitary_coefficient ρ hUnitary w⟩
    simp [inner_self_eq_norm_sq_to_K, hw]
  · intro heq
    change inner ℂ w (ρ g w) = 1 at heq
    have hnorm := norm_sub_sq (𝕜 := ℂ) w (ρ g w)
    rw [hw, hUnitary g w, hw, heq] at hnorm
    have hzero : w - ρ g w = 0 := by
      norm_num at hnorm
      exact hnorm
    exact hwMoved (sub_eq_zero.mp hzero).symm

end Toolkit.Tricks.Topology
