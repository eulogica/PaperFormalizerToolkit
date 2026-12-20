module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupIrreducibility

/-! # Unitary Schur normalization

A nonzero intertwiner between finite-dimensional irreducible unitary representations
is bijective. Its adjoint square is scalar, and positive scalar normalization yields
an actual intertwining linear isometry equivalence.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open scoped InnerProductSpace
open Set
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- If two finite-dimensional unitary representations [have irreducible source](hyp:hπ)
and [irreducible target](hyp:hσ), and a continuous linear map between them
[is nonzero](hyp:hT) and [commutes with their group actions](hyp:hTi),
[the representations are unitarily equivalent](goal). -/
lemma groupUnitaryEquivalent_of_nonzero_intertwiner
    (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hπ : π.IsIrreducible) (hσ : σ.IsIrreducible)
    (T : π.H →L[ℂ] σ.H) (hT : T ≠ 0)
    (hTi : ∀ g ξ, T (π.op g ξ) = σ.op g (T ξ)) :
    GroupRepresentationUnitaryEquivalent G π σ := by
  classical
  let : Nontrivial π.H := hπ.1
  let : (unitaryToCont π).toRepresentation.IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible π hπ
  let : (unitaryToCont σ).toRepresentation.IsIrreducible :=
    toAlgebraicRepresentation_isIrreducible σ hσ
  have hmem : T ∈ intertwinerSpace π σ :=
    (Classical.choose_spec (intertwinerSpace_exists π σ) T).mpr hTi
  let a := intertwinerSpaceAlgebraicEquiv π σ ⟨T, hmem⟩
  have ha : a ≠ 0 := by
    intro hz
    have hz' := (intertwinerSpaceAlgebraicEquiv π σ).injective
      (hz.trans (map_zero (intertwinerSpaceAlgebraicEquiv π σ)).symm)
    exact hT (congrArg Subtype.val hz')
  have hbij : Function.Bijective T :=
    (Representation.IsIrreducible.bijective_or_eq_zero a).resolve_right ha
  have hAd := (Classical.choose_spec (intertwinerSpace_exists σ π) T.adjoint).mp
    (intertwiner_adjoint_mem π σ T hmem)
  let b : intertwinerSpace π π := ⟨T.adjoint.comp T,
    (Classical.choose_spec (intertwinerSpace_exists π π) (T.adjoint.comp T)).mpr
      (fun g ξ ↦ by change T.adjoint (T (π.op g ξ)) = _; rw [hTi, hAd]; rfl)⟩
  let idEnd : intertwinerSpace π π := ⟨1,
    (Classical.choose_spec (intertwinerSpace_exists π π) 1).mpr (fun _ _ ↦ rfl)⟩
  have hid : idEnd ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
    intro h
    exact hξ (congrArg (fun S : intertwinerSpace π π ↦ S.1 ξ) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' idEnd hid).mp
    (unitary_irreducible_finrank_end_eq_one π hπ) b
  have hscalar : T.adjoint.comp T = c • (1 : π.H →L[ℂ] π.H) :=
    (congrArg (fun S : intertwinerSpace π π ↦ S.1) hc).symm
  have hnorm2 (ξ : π.H) : ‖T ξ‖ ^ 2 = c.re * ‖ξ‖ ^ 2 := by
    have hs : T.adjoint (T ξ) = c • ξ :=
      congrArg (fun S : π.H →L[ℂ] π.H ↦ S ξ) hscalar
    have hi := congrArg (fun η : π.H ↦ inner ℂ ξ η) hs
    rw [T.adjoint_inner_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at hi
    have hre := congrArg Complex.re hi
    change ((‖T ξ‖ : ℂ) ^ 2).re = (c * (‖ξ‖ : ℂ) ^ 2).re at hre
    simpa only [Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hre
  have hcpos : 0 < c.re := by
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
    have hTx : T ξ ≠ 0 := fun h ↦ hξ (hbij.1 (h.trans (map_zero T).symm))
    have hpos := sq_pos_of_pos (norm_pos_iff.mpr hTx)
    rw [hnorm2] at hpos
    exact (mul_pos_iff.mp hpos).resolve_right (fun h ↦ (sq_nonneg ‖ξ‖).not_gt h.2) |>.1
  let r := Real.sqrt c.re
  have hr : 0 < r := Real.sqrt_pos.2 hcpos
  have hnorm (ξ : π.H) : ‖T ξ‖ = r * ‖ξ‖ := by
    have hs : r ^ 2 = c.re := Real.sq_sqrt hcpos.le
    have hn := hnorm2 ξ
    have hn' : 0 ≤ r * ‖ξ‖ := mul_nonneg hr.le (norm_nonneg _)
    nlinarith [norm_nonneg (T ξ)]
  let S : π.H →ₗᵢ[ℂ] σ.H := {
    toLinearMap := ((r : ℂ)⁻¹ • T).toLinearMap
    norm_map' ξ := by
      change ‖(r : ℂ)⁻¹ • T ξ‖ = ‖ξ‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hnorm,
        ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] }
  have hSsur : Function.Surjective S := by
    intro η
    obtain ⟨ξ, hξ⟩ := hbij.2 ((r : ℂ) • η)
    refine ⟨ξ, ?_⟩
    change (r : ℂ)⁻¹ • T ξ = η
    rw [hξ, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  refine ⟨LinearIsometryEquiv.ofSurjective S hSsur, ?_⟩
  intro g ξ
  change (r : ℂ)⁻¹ • T (π.op g ξ) = σ.op g ((r : ℂ)⁻¹ • T ξ)
  rw [hTi, map_smul]





end Papers.PedersenFellMooreRanks

