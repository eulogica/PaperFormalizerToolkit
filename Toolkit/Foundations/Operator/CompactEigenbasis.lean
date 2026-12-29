module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A Hilbert basis of eigenvectors of a compact self-adjoint operator

Mathlib proves that the eigenspaces of a compact self-adjoint operator have no common orthogonal
vector. Hilbert bases of the eigenspaces then form a Hilbert basis of the whole space.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped InnerProductSpace

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Spectral theorem**: for [a compact self-adjoint operator](hyp:hT,hs) there is [a Hilbert basis
of eigenvectors with real eigenvalues](goal). -/
theorem exists_hilbertBasis_eigenvectors {T : H →L[𝕜] H} (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (ι : Type (max v u)) (b : HilbertBasis ι 𝕜 H) (l : ι → ℝ),
      ∀ i, T (b i) = (l i : 𝕜) • b i := by
  let E (μ : 𝕜) : Submodule 𝕜 H := Module.End.eigenspace T.toLinearMap μ
  have hEc (μ : 𝕜) : IsClosed (E μ : Set H) := by
    have h1 : (E μ : Set H) = {x | T x = μ • x} := by
      ext x
      exact Module.End.mem_eigenspace_iff
    rw [h1]
    exact isClosed_eq T.continuous (continuous_const_smul μ)
  have (μ : 𝕜) : CompleteSpace (E μ) := (hEc μ).completeSpace_coe
  choose w b hb using fun μ ↦ exists_hilbertBasis 𝕜 (E μ)
  let v (p : Σ μ, w μ) : H := (b p.1 p.2 : H)
  have hv : Orthonormal 𝕜 v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ ↦ (b μ).orthonormal
  have hspan : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs]
    intro x hx
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ y hy
    -- Orthogonality to a Hilbert basis of the eigenspace gives orthogonality to the eigenspace.
    have h1 : ∀ z ∈ (Submodule.span 𝕜 (Set.range (b μ))).topologicalClosure,
        ⟪(z : H), x⟫_𝕜 = 0 := by
      intro z hz
      have hcl : IsClosed {z : E μ | ⟪(z : H), x⟫_𝕜 = 0} :=
        isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
      refine closure_minimal ?_ hcl hz
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact hx _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
      | zero => exact inner_zero_left x
      | add y z _ _ hy hz =>
        change ⟪(y : H) + z, x⟫_𝕜 = 0
        rw [inner_add_left, hy, hz, add_zero]
      | smul c z _ hz =>
        change ⟪c • (z : H), x⟫_𝕜 = 0
        rw [inner_smul_left, hz, mul_zero]
    exact h1 ⟨y, hy⟩ (by rw [(b μ).dense_span]; trivial)
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot hv hspan, fun p ↦ RCLike.re p.1, fun p ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have h2 : T (v p) = p.1 • v p := Module.End.mem_eigenspace_iff.mp (b p.1 p.2).2
  have h3 : v p ≠ 0 := hv.ne_zero p
  have h4 := hs (v p) (v p)
  change ⟪T (v p), v p⟫_𝕜 = ⟪v p, T (v p)⟫_𝕜 at h4
  rw [h2, inner_smul_left, inner_smul_right] at h4
  have h5 : (starRingEnd 𝕜) p.1 = p.1 := mul_right_cancel₀ (inner_self_ne_zero.mpr h3) h4
  rw [h2, RCLike.conj_eq_iff_re.mp h5]

end Toolkit.Foundations.Operator
