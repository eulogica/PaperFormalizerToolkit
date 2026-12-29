module
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults

/-!
PF-039: the normalized-intertwiner uniqueness step in arXiv:2609.26319v2, §2.2, Lemma 2.6.

The space of intertwiners of equivalent irreducible representations is one-dimensional by Schur's
lemma, which is proved in the toolkit. The proof below derives uniqueness after fixing the phase of
a nonzero matrix coefficient; it does not assume the paper's representation-code space or its Borel
graph. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphIntertwinerUnique

open Papers.DixmierSpectra260926319v2.Certificate
open Toolkit.Tricks.Analysis.Normed

universe u

/-- Two unitary intertwiners between fixed irreducible representations agree if the same nonzero
matrix coefficient is normalized to be positive real. This is the fiber-uniqueness step for the
normalized graph in §2.2, Lemma 2.6. -/
theorem normalizedUnitaryIntertwiner_unique
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π ρ : IrreducibleRepresentation A)
    (T S : π.val.H ≃ₗᵢ[ℂ] ρ.val.H)
    (hTintertwines : ∀ a x, T (π.val.hom a x) = ρ.val.hom a (T x))
    (hSintertwines : ∀ a x, S (π.val.hom a x) = ρ.val.hom a (S x))
    (ξ : ρ.val.H) (η : π.val.H)
    (hTreal : 0 < (inner ℂ ξ (T η)).re)
    (hTimag : (inner ℂ ξ (T η)).im = 0)
    (hSreal : 0 < (inner ℂ ξ (S η)).re)
    (hSimag : (inner ℂ ξ (S η)).im = 0) : T = S := by
  have hη : η ≠ 0 := by
    intro hzero
    simp [hzero] at hSreal
  have hTη : T η ≠ 0 := by
    intro hzero
    apply hη
    apply T.injective
    simp [hzero]
  have hSη : S η ≠ 0 := by
    intro hzero
    apply hη
    apply S.injective
    simp [hzero]
  have hTmap : T.toContinuousLinearEquiv.toContinuousLinearMap ≠ 0 := by
    intro hzero
    have hzeroη := congrArg (fun f : π.val.H →L[ℂ] ρ.val.H => f η) hzero
    exact hTη (by simpa using hzeroη)
  have hSmap : S.toContinuousLinearEquiv.toContinuousLinearMap ≠ 0 := by
    intro hzero
    have hzeroη := congrArg (fun f : π.val.H →L[ℂ] ρ.val.H => f η) hzero
    exact hSη (by simpa using hzeroη)
  obtain ⟨c, hTS⟩ := derezinskiGerard_theorem_6_29_intertwiners_scalar_multiple
    π ρ T.toContinuousLinearEquiv.toContinuousLinearMap
    S.toContinuousLinearEquiv.toContinuousLinearMap hTmap hSmap
    hTintertwines hSintertwines
  have hPoint (x : π.val.H) : T x = c • S x := by
    have hx := congrArg (fun f : π.val.H →L[ℂ] ρ.val.H => f x) hTS
    simpa using hx
  have hcNorm : ‖c‖ = 1 := by
    have hNorm : ‖η‖ = ‖c‖ * ‖η‖ := by
      calc
        ‖η‖ = ‖T η‖ := (T.norm_map η).symm
        _ = ‖c • S η‖ := by rw [hPoint]
        _ = ‖c‖ * ‖S η‖ := norm_smul _ _
        _ = ‖c‖ * ‖η‖ := by rw [S.norm_map]
    have hηNorm : 0 < ‖η‖ := norm_pos_iff.mpr hη
    nlinarith
  let aT : ℂ := inner ℂ ξ (T η)
  let aS : ℂ := inner ℂ ξ (S η)
  have hCoeff : aT = c * aS := by
    dsimp [aT, aS]
    rw [hPoint, inner_smul_right]
  have hCoeffNorm : ‖aT‖ = ‖aS‖ := by
    rw [hCoeff, norm_mul, hcNorm, one_mul]
  have hTrealNorm : ‖aT‖ = aT.re := by
    have haTreal : aT = (aT.re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa [aT] using hTimag
    calc
      ‖aT‖ = ‖(aT.re : ℂ)‖ := congrArg norm haTreal
      _ = |aT.re| := RCLike.norm_ofReal _
      _ = aT.re := abs_of_pos (by simpa [aT] using hTreal)
  have hSrealNorm : ‖aS‖ = aS.re := by
    have haSreal : aS = (aS.re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa [aS] using hSimag
    calc
      ‖aS‖ = ‖(aS.re : ℂ)‖ := congrArg norm haSreal
      _ = |aS.re| := RCLike.norm_ofReal _
      _ = aS.re := abs_of_pos (by simpa [aS] using hSreal)
  have hRe : aT.re = aS.re := by
    calc
      aT.re = ‖aT‖ := hTrealNorm.symm
      _ = ‖aS‖ := hCoeffNorm
      _ = aS.re := hSrealNorm
  have hCoeffEq : aT = aS := by
    apply Complex.ext
    · exact hRe
    · change (inner ℂ ξ (T η)).im = (inner ℂ ξ (S η)).im
      rw [hTimag, hSimag]
  have haS : aS ≠ 0 := by
    intro hzero
    have hzeroRe : aS.re = 0 := by simp [hzero]
    have : 0 < aS.re := by simpa [aS] using hSreal
    linarith
  have hcMul : c * aS = aS := hCoeff.symm.trans hCoeffEq
  have hcOne : c = 1 := by
    have hprod : (c - 1) * aS = 0 := by
      calc
        (c - 1) * aS = c * aS - 1 * aS := by ring
        _ = aS - aS := by rw [hcMul]; ring
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with hc | hzero
    · exact sub_eq_zero.mp hc
    · exact False.elim (haS hzero)
  ext x
  have hx := hPoint x
  rw [hcOne] at hx
  simpa using hx

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphIntertwinerUnique

end
