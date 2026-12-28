module
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Schur's lemma for unitary representations of arbitrary dimension

A bounded operator commuting with a self-adjoint family of operators that has no proper closed
invariant subspace is a scalar. For unitary representations of a group this gives Schur's lemma,
the description of intertwiners between irreducible representations, and the one-dimensionality of
the irreducible representations of commutative groups.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open Set
open scoped InnerProductSpace ComplexOrder

/-- [A self-adjoint bounded operator](hyp:hT) [that commutes with a family of
operators](hyp:hcomm) [without proper closed invariant subspaces](hyp:hirr) [is a scalar multiple
of the identity](goal). -/
theorem exists_eq_smul_one_of_isSelfAdjoint {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {ι : Type w} (ρ : ι → H →L[ℂ] H)
    (hirr : ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ i, ∀ ξ ∈ V, ρ i ξ ∈ V) →
      V = ⊥ ∨ V = ⊤)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hcomm : ∀ i, Commute T (ρ i)) :
    ∃ c : ℝ, T = (c : ℂ) • (1 : H →L[ℂ] H) := by
  have hker (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x * g x = 0) :
      cfc f T = 0 ∨ cfc g T = 0 := by
    have hc (i : ι) : Commute (cfc f T) (ρ i) := hT.commute_cfc (hcomm i) f
    have hmul : cfc f T * cfc g T = 0 := by
      rw [← cfc_mul f g T hf.continuousOn hg.continuousOn]
      simp [hfg]
    have hinv := hirr (cfc f T).ker (cfc f T).isClosed_ker (by
      intro i x hx
      have h1 : cfc f T (ρ i x) = ρ i (cfc f T x) := DFunLike.congr_fun (hc i).eq x
      rw [LinearMap.mem_ker] at hx ⊢
      exact h1.trans (by rw [show cfc f T x = 0 from hx, map_zero]))
    rcases hinv with hbot | htop
    · right
      ext x
      have hx : cfc g T x ∈ (cfc f T).ker := DFunLike.congr_fun hmul x
      rw [hbot] at hx
      simpa using hx
    · left
      ext x
      have hx : x ∈ (cfc f T).ker := htop ▸ Submodule.mem_top
      exact hx
  obtain ⟨c, hc⟩ : (spectrum ℝ T).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty T hT
  have hall : ∀ d ∈ spectrum ℝ T, d = c := by
    intro d hd
    by_contra hdc
    let r : ℝ := |d - c| / 2
    have hr : 0 < r := by have := abs_pos.mpr (sub_ne_zero.mpr hdc); positivity
    let f : ℝ → ℝ := fun x ↦ max (r - |x - c|) 0
    let g : ℝ → ℝ := fun x ↦ max (r - |x - d|) 0
    have hf : Continuous f := by fun_prop
    have hg : Continuous g := by fun_prop
    have hfg (x : ℝ) : f x * g x = 0 := by
      by_cases h1 : r ≤ |x - c|
      · simp [f, max_eq_right (sub_nonpos.mpr h1)]
      · have h2 : r ≤ |x - d| := by
          have h3 : |d - c| ≤ |d - x| + |x - c| := abs_sub_le d x c
          rw [abs_sub_comm d x] at h3
          have : |d - c| = 2 * r := by simp only [r]; ring
          push Not at h1
          linarith
        simp [g, max_eq_right (sub_nonpos.mpr h2)]
    have hzero (h : ℝ → ℝ) (hh : Continuous h) (e : ℝ) (he : e ∈ spectrum ℝ T)
        (hT0 : cfc h T = 0) : h e = 0 := by
      have h1 : h e ∈ spectrum ℝ (cfc h T) := by
        rw [cfc_map_spectrum h T hT hh.continuousOn]
        exact ⟨e, he, rfl⟩
      rw [hT0, spectrum.zero_eq] at h1
      exact h1
    rcases hker f g hf hg hfg with h0 | h0
    · have := hzero f hf c hc h0
      simp only [f, sub_self, abs_zero, sub_zero] at this
      exact absurd (max_eq_right_iff.mp this) (not_le.mpr hr)
    · have := hzero g hg d hd h0
      simp only [g, sub_self, abs_zero, sub_zero] at this
      exact absurd (max_eq_right_iff.mp this) (not_le.mpr hr)
  refine ⟨c, ?_⟩
  calc
    T = cfc (fun x : ℝ ↦ x) T := (cfc_id' ℝ T hT).symm
    _ = cfc (fun _ : ℝ ↦ c) T := cfc_congr fun x hx ↦ hall x hx
    _ = (c : ℂ) • (1 : H →L[ℂ] H) := by
      rw [cfc_const c T hT, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

/-- [A bounded operator that commutes with a self-adjoint family of operators](hyp:hstar,hcomm)
[without proper closed invariant subspaces](hyp:hirr) [is a scalar multiple of the
identity](goal). -/
theorem exists_eq_smul_one_of_commute {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {ι : Type w} (ρ : ι → H →L[ℂ] H)
    (hirr : ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ i, ∀ ξ ∈ V, ρ i ξ ∈ V) →
      V = ⊥ ∨ V = ⊤)
    (hstar : ∀ i, ∃ j, star (ρ i) = ρ j)
    (T : H →L[ℂ] H) (hcomm : ∀ i, Commute T (ρ i)) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  have h1 (i : ι) : Commute (star T) (ρ i) := by
    obtain ⟨j, hj⟩ := hstar i
    have h2 := (hcomm j).star_star
    rwa [← hj, star_star] at h2
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_isSelfAdjoint ρ hirr (realPart T : H →L[ℂ] H)
    (realPart T).2 fun i ↦ by
      rw [realPart_apply_coe]
      exact ((hcomm i).add_left (h1 i)).smul_left _
  obtain ⟨b, hb⟩ := exists_eq_smul_one_of_isSelfAdjoint ρ hirr (imaginaryPart T : H →L[ℂ] H)
    (imaginaryPart T).2 fun i ↦ by
      rw [imaginaryPart_apply_coe]
      exact (((hcomm i).sub_left (h1 i)).smul_left _).smul_left _
  refine ⟨a + Complex.I * b, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T, ha, hb]
  rw [smul_smul, ← add_smul]

namespace StronglyContinuousUnitaryRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- [In a unitary representation](hyp:π), [the operator of a group element preserves inner
products](goal). -/
theorem inner_op_op (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (x : G) (ξ η : π.H) :
    ⟪π.op x ξ, π.op x η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  exact congrArg (fun A : π.H →L[ℂ] π.H ↦ ⟪ξ, A η⟫_ℂ) (π.isUnitary x).1

/-- [In a unitary representation](hyp:π), [the operator of a group element preserves the
norm](goal). -/
theorem norm_op (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (x : G) (ξ : π.H) :
    ‖π.op x ξ‖ = ‖ξ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), π.inner_op_op]

/-- [In a unitary representation](hyp:π), [the operator of an inverse undoes the operator of the
group element](goal). -/
theorem op_inv_op (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (x : G) (ξ : π.H) :
    π.op x⁻¹ (π.op x ξ) = ξ := by
  rw [← mul_apply_eq_comp, ← π.map_mul, inv_mul_cancel, π.map_one]
  rfl

/-- [In a unitary representation](hyp:π), [the operator of a group element undoes the operator of
its inverse](goal). -/
theorem op_op_inv (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (x : G) (ξ : π.H) :
    π.op x (π.op x⁻¹ ξ) = ξ := by
  rw [← mul_apply_eq_comp, ← π.map_mul, mul_inv_cancel, π.map_one]
  rfl

/-- [In a unitary representation](hyp:π), [the operator of a group element moves across the inner
product to the operator of its inverse](goal). -/
theorem inner_op_left (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (x : G)
    (ξ η : π.H) : ⟪π.op x ξ, η⟫_ℂ = ⟪ξ, π.op x⁻¹ η⟫_ℂ := by
  rw [← π.inner_op_op x ξ (π.op x⁻¹ η), op_op_inv]

/-- **Schur's lemma**: [a bounded operator that commutes with an irreducible unitary
representation](hyp:hπ,hT) [is a scalar](goal). -/
theorem IsIrreducible.exists_eq_smul_one {π : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hπ : π.IsIrreducible) (T : π.H →L[ℂ] π.H) (hT : ∀ x ξ, T (π.op x ξ) = π.op x (T ξ)) :
    ∃ c : ℂ, ∀ ξ, T ξ = c • ξ := by
  have := hπ.1
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute π.op hπ.2 (fun x ↦ ⟨x⁻¹, π.star_op x⟩) T
    fun x ↦ by ext ξ; exact hT x ξ
  exact ⟨c, fun ξ ↦ by rw [hc]; rfl⟩

/-- [A nonzero bounded operator that intertwines two irreducible unitary
representations](hyp:hπ,hσ,hT,h0) [gives a unitary equivalence between them](goal). -/
theorem IsIrreducible.unitaryEquivalent {π : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hπ : π.IsIrreducible) {σ : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hσ : σ.IsIrreducible) (T : π.H →L[ℂ] σ.H) (hT : ∀ x ξ, T (π.op x ξ) = σ.op x (T ξ))
    (h0 : T ≠ 0) : GroupRepresentationUnitaryEquivalent G π σ := by
  have h1 (x : G) (η : σ.H) : T.adjoint (σ.op x η) = π.op x (T.adjoint η) := by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, σ.inner_op_left, ← hT, π.inner_op_left,
      ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (T.adjoint.comp T) fun x ξ ↦ by
    rw [ContinuousLinearMap.comp_apply, hT, h1]
    rfl
  have h2 (ξ η : π.H) : ⟪T ξ, T η⟫_ℂ = c * ⟪ξ, η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right, ← hc]
    rfl
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ, T ξ ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (ContinuousLinearMap.ext h)
  have h3 : ξ₀ ≠ 0 := fun h ↦ hξ₀ (by rw [h, map_zero])
  let s : ℝ := ‖T ξ₀‖ / ‖ξ₀‖
  have hs : 0 < s := div_pos (norm_pos_iff.mpr hξ₀) (norm_pos_iff.mpr h3)
  have h4 : c = (s : ℂ) ^ 2 := by
    have h5 := h2 ξ₀ ξ₀
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
    have h6 : (‖ξ₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h3).ne'
    simp only [s, Complex.ofReal_div]
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h6)]
    exact h5.symm
  let U : π.H →ₗᵢ[ℂ] σ.H := LinearMap.isometryOfInner (((s : ℂ)⁻¹ • T : π.H →L[ℂ] σ.H) :
      π.H →ₗ[ℂ] σ.H) fun ξ η ↦ by
    change ⟪(s : ℂ)⁻¹ • T ξ, (s : ℂ)⁻¹ • T η⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, h2, h4, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
  have hU (x : G) (ξ : π.H) : U (π.op x ξ) = σ.op x (U ξ) := by
    change (s : ℂ)⁻¹ • T (π.op x ξ) = σ.op x ((s : ℂ)⁻¹ • T ξ)
    rw [hT, map_smul]
  have h5 : LinearMap.range U.toLinearMap = ⊤ := by
    refine (hσ.2 _ U.isometry.isClosedEmbedding.isClosed_range ?_).resolve_left fun h ↦ ?_
    · rintro x _ ⟨ξ, rfl⟩
      exact ⟨π.op x ξ, hU x ξ⟩
    · have h6 : U ξ₀ = 0 := (Submodule.mem_bot ℂ).mp (h ▸ ⟨ξ₀, rfl⟩)
      exact h3 (U.injective (h6.trans U.map_zero.symm))
  exact ⟨LinearIsometryEquiv.ofSurjective U (LinearMap.range_eq_top.mp h5), fun x ξ ↦ hU x ξ⟩

/-- [An irreducible unitary representation](hyp:hπ) [in which every operator is a
scalar](hyp:hscal) [is one-dimensional](goal). -/
theorem IsIrreducible.finrank_eq_one {π : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hπ : π.IsIrreducible) (hscal : ∀ x, ∃ c : ℂ, ∀ ξ, π.op x ξ = c • ξ) :
    Module.finrank ℂ π.H = 1 := by
  have := hπ.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : π.H)
  have h1 : (ℂ ∙ ξ) = ⊤ := by
    refine (hπ.2 _ (Submodule.closed_of_finiteDimensional _) fun x η hη ↦ ?_).resolve_left
      fun h ↦ hξ (Submodule.span_singleton_eq_bot.mp h)
    obtain ⟨c, hc⟩ := hscal x
    rw [hc]
    exact Submodule.smul_mem _ c hη
  rw [← finrank_top, ← h1, finrank_span_singleton hξ]

/-- [Every irreducible unitary representation](hyp:hπ) [of a commutative group](hyp:hG) [is
one-dimensional](goal). -/
theorem IsIrreducible.finrank_eq_one_of_commute
    {π : StronglyContinuousUnitaryRepresentation.{u, v} G} (hπ : π.IsIrreducible)
    (hG : ∀ x y : G, x * y = y * x) : Module.finrank ℂ π.H = 1 :=
  hπ.finrank_eq_one fun x ↦ hπ.exists_eq_smul_one (π.op x) fun y ξ ↦ by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← π.map_mul, ← π.map_mul, hG]

end StronglyContinuousUnitaryRepresentation

end Papers.PedersenFellMooreRanks
