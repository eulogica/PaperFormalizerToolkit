module

public import Mathlib.Analysis.Convex.Basic
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteCoefficients
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteKernel

/-!
# Convexity and bounds for normalized positive definite functions

These are elementary prerequisites for selecting extreme continuous coefficients. The
pointwise bounds do not assert compactness of the whole set of continuous coefficients:
pointwise limits can lose continuity. The difference estimate is the quantitative input
for continuity on families with a common bound near the identity.
-/

public section

universe u

open scoped ComplexOrder

namespace Toolkit.Tricks.Topology

/-- For [a group equipped with a topology](hyp:G,hGroup,hTop),
[the normalized continuous positive definite functions form a real convex set](goal).

For a real convex combination, continuity and normalization are immediate. Use
Matrix.PosSemidef.smul and Matrix.PosSemidef.add for the kernel. Neither finiteness of
the group nor a topology on its multiplication is needed.
-/
theorem convex_normalizedContinuousPositiveDefiniteFunctions
    (G : Type u) [hGroup : Group G] [hTop : TopologicalSpace G] :
    Convex ℝ (normalizedContinuousPositiveDefiniteFunctions G) := by
  intro φ hφ ψ hψ a b ha hb hab
  refine ⟨(hφ.1.const_smul a).add (hψ.1.const_smul b), ?_, ?_⟩
  · change a • φ 1 + b • ψ 1 = 1
    rw [hφ.2.1, hψ.2.1, ← add_smul, hab, one_smul]
  · exact (hφ.2.2.smul ha).add (hψ.2.2.smul hb)

/-- On [a group equipped with a topology](hyp:G,hGroup,hTop),
[a normalized continuous positive definite function](hyp:φ,hφ) at [each element](hyp:g)
[has absolute value at most one](goal).

Realize the positive kernel with exists_hilbertSpace_of_posSemidef_kernel. Its diagonal
entries are one, so all realizing vectors have norm one. Apply Cauchy–Schwarz to the
vectors indexed by the identity and g. This avoids duplicating the two-by-two matrix
positivity argument and does not require cyclic unitary realization.
-/
theorem norm_le_one_of_normalized_positiveDefinite
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G) (g : G) :
    ‖φ g‖ ≤ 1 := by
  obtain ⟨E, hNorm, hInner, hComplete, b, hGram, _⟩ :=
    exists_hilbertSpace_of_posSemidef_kernel _ hφ.2.2
  have hn (x : G) : ‖b x‖ = 1 := by
    have hs : ‖b x‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, hGram, inv_mul_cancel, hφ.2.1]
      rfl
    nlinarith [norm_nonneg (b x)]
  have h := norm_inner_le_norm (𝕜 := ℂ) (b 1) (b g)
  simpa [hGram, hn] using h

/-- On [a group equipped with a topology](hyp:G,hGroup,hTop),
[a normalized continuous positive definite function](hyp:φ,hφ) at [two elements](hyp:x,y)
[has squared difference bounded by twice one minus the real part
of its value at their inverse product](goal).

Use the same positive-kernel realization. Express the coefficient difference as the
inner product of the identity vector with the difference of the two indexed vectors.
Cauchy–Schwarz and norm_sub_sq yield the bound. This is a continuity estimate, not an
extreme-point existence theorem; no local compactness is required.
-/
theorem norm_sub_sq_le_of_normalized_positiveDefinite
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G) (x y : G) :
    ‖φ x - φ y‖ ^ 2 ≤ 2 * (1 - (φ (x⁻¹ * y)).re) := by
  obtain ⟨E, hNorm, hInner, hComplete, b, hGram, _⟩ :=
    exists_hilbertSpace_of_posSemidef_kernel _ hφ.2.2
  have hn (z : G) : ‖b z‖ = 1 := by
    have hs : ‖b z‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, hGram, inv_mul_cancel, hφ.2.1]
      rfl
    nlinarith [norm_nonneg (b z)]
  have hbound : ‖φ x - φ y‖ ≤ ‖b x - b y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (b 1) (b x - b y)
    simpa [inner_sub_right, hGram, hn] using h
  have hs := norm_sub_sq (𝕜 := ℂ) (b x) (b y)
  rw [hn x, hn y, hGram] at hs
  have hsq := sq_le_sq₀ (norm_nonneg (φ x - φ y)) (norm_nonneg (b x - b y))
  have hle := hsq.mpr hbound
  change ‖b x - b y‖ ^ 2 = 1 ^ 2 - 2 * (φ (x⁻¹ * y)).re + 1 ^ 2 at hs
  nlinarith

end Toolkit.Tricks.Topology
