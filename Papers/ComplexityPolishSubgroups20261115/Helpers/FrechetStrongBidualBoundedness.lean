module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetStrongBidualEmbedding

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Bornology Set

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
  [BanachTree.FrechetSpace N]

/-- Pulling back a bounded subset of the strong bidual along canonical evaluation gives
a bounded subset of the original Fréchet space. -/
theorem isVonNBounded_preimage_canonicalStrongBidual {B : Set (StrongBidual N)}
    (hB : IsVonNBounded ℝ B) : IsVonNBounded ℝ (canonicalStrongBidual N ⁻¹' B) := by
  apply (PolynormableSpace.withSeminorms ℝ N).isVonNBounded_iff_seminorm_bddAbove.mpr
  intro p
  have hPolar := isVonNBounded_dual_seminorm_polar p.1 p.2
  have hEval := ContinuousLinearMap.isVonNBounded_image2_apply
    (R := ℝ) (σ := RingHom.id ℝ) hB hPolar
  obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp hEval
  refine ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ, hAt⟩ := exists_dual_eq_seminorm p.1 p.2 x
  have h := hr (canonicalStrongBidual N x φ) ⟨canonicalStrongBidual N x, hx, φ, hφ, rfl⟩
  change ‖φ x‖ ≤ r at h
  change p.1 x ≤ r
  rwa [hAt, Real.norm_of_nonneg (apply_nonneg p.1 x)] at h

end Papers.ComplexityPolishSubgroups20261115.BidualImages
