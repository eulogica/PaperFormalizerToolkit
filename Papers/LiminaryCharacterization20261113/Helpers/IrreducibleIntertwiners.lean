module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePositivity

/-!
# Intertwiners of irreducible representations

Schur's lemma for irreducible Hilbert-space representations of C*-algebras of any dimension, and
two consequences: a nonzero bounded intertwiner between irreducible representations gives a
unitary equivalence, and the vector states of an irreducible representation are extreme points of
the quasi-state space.
-/

@[expose] public section

open Set Filter
open scoped CStarAlgebra NNReal Topology ComplexOrder InnerProductSpace

universe u v w

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

namespace HilbertRepresentation

/-- **Schur's lemma**, self-adjoint case: [a self-adjoint bounded operator that commutes with an
irreducible representation](hyp:hT,hcomm) [is a real multiple of the identity](goal). -/
theorem exists_eq_smul_one_of_commute (π : HilbertRepresentation.{u, v} A)
    (T : π.H →L[ℂ] π.H) (hT : IsSelfAdjoint T) (hcomm : ∀ a : A, Commute T (π.ρ a)) :
    ∃ c : ℝ, T = (c : ℂ) • (1 : π.H →L[ℂ] π.H) := by
  have := π.nontrivial
  have hker (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x * g x = 0) :
      cfc f T = 0 ∨ cfc g T = 0 := by
    have hc (a : A) : Commute (cfc f T) (π.ρ a) := hT.commute_cfc (hcomm a) f
    have hmul : cfc f T * cfc g T = 0 := by
      rw [← cfc_mul f g T hf.continuousOn hg.continuousOn]
      simp [hfg]
    have hinv := π.irreducible (cfc f T).ker (cfc f T).isClosed_ker (by
      intro a x hx
      have h1 : cfc f T (π.ρ a x) = π.ρ a (cfc f T x) := DFunLike.congr_fun (hc a).eq x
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
  have hne : (spectrum ℝ T).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty T hT
  obtain ⟨c, hc⟩ := hne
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
          have h3 : |d - c| ≤ |x - c| + |x - d| := by
            have := abs_sub_abs_le_abs_sub (d - c) (x - c)
            have h4 : |d - c| ≤ |d - x| + |x - c| := abs_sub_le d x c
            rw [abs_sub_comm d x] at h4
            linarith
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
    _ = (c : ℂ) • (1 : π.H →L[ℂ] π.H) := by
      rw [cfc_const c T hT, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

/-- [A bounded operator that intertwines an irreducible representation with any
star representation](hyp:hV) [multiplies inner products by a fixed nonnegative number](goal). -/
theorem exists_inner_map_eq_mul_inner (π : HilbertRepresentation.{u, v} A)
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : π.H →L[ℂ] K)
    (hV : ∀ (a : A) (x : π.H), V (π.ρ a x) = ρ a (V x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : π.H, ⟪V x, V y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
  have := π.nontrivial
  let T : π.H →L[ℂ] π.H := V.adjoint.comp V
  have hinner (x y : π.H) : ⟪x, T y⟫_ℂ = ⟪V x, V y⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right V x (V y)
  have hT : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    rw [hinner, ← inner_conj_symm, hinner, inner_conj_symm]
  have hcomm (a : A) : Commute T (π.ρ a) := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, T (π.ρ a x)⟫_ℂ = ⟪y, π.ρ a (T x)⟫_ℂ
    have h1 : ⟪y, π.ρ a (T x)⟫_ℂ = ⟪π.ρ (star a) y, T x⟫_ℂ := by
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [h1, hinner, hinner, hV, hV, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨c, hc⟩ := π.exists_eq_smul_one_of_commute T hT hcomm
  have hmain (x y : π.H) : ⟪V x, V y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    rw [← hinner, hc]
    simp
  refine ⟨c, ?_, hmain⟩
  obtain ⟨x, hx⟩ := exists_norm_eq π.H zero_le_one
  have h1 := hmain x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hx] at h1
  have h2 : (‖V x‖ ^ 2 : ℝ) = c := by
    have := congrArg Complex.re h1
    norm_num at this
    exact_mod_cast this
  rw [← h2]
  positivity

/-- [A bounded intertwiner between two irreducible representations](hyp:hV) [that are not
unitarily equivalent](hyp:hne) [is zero](goal). -/
theorem eq_zero_of_intertwines (π : HilbertRepresentation.{u, v} A)
    (σ : HilbertRepresentation.{u, w} A) (V : π.H →L[ℂ] σ.H)
    (hV : ∀ (a : A) (x : π.H), V (π.ρ a x) = σ.ρ a (V x))
    (hne : ¬ ∃ U : π.H ≃ₗᵢ[ℂ] σ.H, ∀ (a : A) (x : π.H), U (π.ρ a x) = σ.ρ a (U x)) : V = 0 := by
  obtain ⟨c, hc0, hc⟩ := π.exists_inner_map_eq_mul_inner σ.ρ V hV
  rcases hc0.eq_or_lt with h0 | hpos
  · ext x
    have := hc x x
    rw [← h0] at this
    simpa using this
  exfalso
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hpos
  let W : π.H →L[ℂ] σ.H := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • V
  have hW (x : π.H) : ‖W x‖ = ‖x‖ := by
    have h1 : ‖V x‖ ^ 2 = c * ‖x‖ ^ 2 := by
      have := congrArg Complex.re (hc x x)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      rw [← Complex.ofReal_re (‖V x‖ ^ 2), ← Complex.ofReal_re (c * ‖x‖ ^ 2)]
      push_cast
      exact this
    have h2 : ‖V x‖ = Real.sqrt c * ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (V x)), h1, Real.sqrt_mul hpos.le,
        Real.sqrt_sq (norm_nonneg x)]
    change ‖(((Real.sqrt c)⁻¹ : ℝ) : ℂ) • V x‖ = ‖x‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), h2]
    field_simp
  let W' : π.H →ₗᵢ[ℂ] σ.H := ⟨W.toLinearMap, hW⟩
  have hWint (a : A) (x : π.H) : W' (π.ρ a x) = σ.ρ a (W' x) := by
    change (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • V (π.ρ a x) = σ.ρ a ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • V x)
    rw [hV, map_smul]
  have hrange := σ.irreducible (LinearMap.range W'.toLinearMap)
    W'.isometry.isClosedEmbedding.isClosed_range (by
      rintro a _ ⟨x, rfl⟩
      exact ⟨π.ρ a x, hWint a x⟩)
  have := π.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π.H)
  rcases hrange with hbot | htop
  · have h1 : W' x ∈ LinearMap.range W'.toLinearMap := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact hx (W'.injective (h1.trans (map_zero W').symm))
  · exact hne ⟨LinearIsometryEquiv.ofSurjective W' (LinearMap.range_eq_top.mp htop), hWint⟩

lemma norm_inner_apply_le (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) :
    ‖⟪ξ, π.ρ a ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 * ‖a‖ := by
  calc
    ‖⟪ξ, π.ρ a ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π.ρ a ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖π.ρ a‖ * ‖ξ‖) := by gcongr; exact (π.ρ a).le_opNorm ξ
    _ ≤ ‖ξ‖ * (‖a‖ * ‖ξ‖) := by gcongr; exact NonUnitalStarAlgHom.norm_apply_le π.ρ a
    _ = ‖ξ‖ ^ 2 * ‖a‖ := by ring

/-- For [a representation](hyp:π) and [a vector](hyp:ξ), [the vector functional](goal) sends an
algebra element to the diagonal inner product of its operator at that vector. -/
noncomputable def vectorFunctional (π : HilbertRepresentation.{u, v} A) (ξ : π.H) :
    WeakDual ℂ A :=
  StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun a ↦ ⟪ξ, π.ρ a ξ⟫_ℂ
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp } (‖ξ‖ ^ 2)
    (π.norm_inner_apply_le ξ))

@[simp]
lemma vectorFunctional_apply (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) :
    π.vectorFunctional ξ a = ⟪ξ, π.ρ a ξ⟫_ℂ := rfl

lemma vectorFunctional_star_mul (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a b : A) :
    π.vectorFunctional ξ (star a * b) = ⟪π.ρ a ξ, π.ρ b ξ⟫_ℂ := by
  rw [vectorFunctional_apply, map_mul, map_star, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma vectorFunctional_star_mul_self (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) :
    π.vectorFunctional ξ (star a * a) = ((‖π.ρ a ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [vectorFunctional_star_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- [The vector functional of a vector of norm at most one](hyp:hξ) [is a quasi-state](goal). -/
lemma vectorFunctional_mem_quasiStateSpace (π : HilbertRepresentation.{u, v} A) {ξ : π.H}
    (hξ : ‖ξ‖ ≤ 1) :
    π.vectorFunctional ξ ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace A := by
  constructor
  · intro a
    rw [vectorFunctional_star_mul_self]
    exact ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, Complex.ofReal_im _⟩
  · have h1 : ‖(π.vectorFunctional ξ).toStrongDual‖ ≤ ‖ξ‖ ^ 2 :=
      LinearMap.mkContinuous_norm_le _ (sq_nonneg ‖ξ‖) (π.norm_inner_apply_le ξ)
    exact h1.trans (pow_le_one₀ (norm_nonneg _) hξ)

/-- If [a quasi-state g](hyp:hg) [is dominated on squares by a multiple of a vector functional of a
unit vector of an irreducible representation](hyp:hξ,hs,hle), then [g is a multiple of that vector
functional by a number between zero and one](goal). -/
theorem exists_eq_mul_vectorFunctional (π : HilbertRepresentation.{u, v} A) {ξ : π.H}
    (hξ : ‖ξ‖ = 1) (g : WeakDual ℂ A)
    (hg : g ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace A) {s : ℝ} (hs : 0 < s)
    (hle : ∀ a : A, s * (g (star a * a)).re ≤ ‖π.ρ a ξ‖ ^ 2) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ a : A, g a = c * π.vectorFunctional ξ a := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let p : A →ₗ[ℂ] π.H := KernelModelPrototype.orbitLinearMap π ξ
  have hp : DenseRange p :=
    (Submodule.dense_iff_topologicalClosure_eq_top).2
      (KernelModelPrototype.orbitRange_topologicalClosure_eq_top π ξ hξ0)
  obtain ⟨ρ, w, hwnorm, hw, -⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState g hg
  let q : A →ₗ[ℂ] ρ.H :=
    { toFun := fun a ↦ ρ.hom a w
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hq (a b : A) : ⟪q a, q b⟫_ℂ = g (star a * b) := by
    rw [← hw, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hsq (a : A) : s * ‖q a‖ ^ 2 ≤ ‖p a‖ ^ 2 := by
    have h1 : (g (star a * a)).re = ‖q a‖ ^ 2 := by
      rw [← hq, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h1]
    exact hle a
  have hbound : ∃ C : ℝ, ∀ a, ‖q a‖ ≤ C * ‖p a‖ := by
    refine ⟨(Real.sqrt s)⁻¹, fun a ↦ ?_⟩
    have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    rw [← div_eq_inv_mul, le_div_iff₀ hs']
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [mul_pow, Real.sq_sqrt hs.le, mul_comm]
    exact hsq a
  let V : π.H →L[ℂ] ρ.H := q.extendOfNorm p
  have hV (a : A) : V (p a) = q a := LinearMap.extendOfNorm_eq hp hbound a
  have hVint (a : A) (x : π.H) : V (π.ρ a x) = ρ.hom a (V x) := by
    refine hp.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_
    have h1 : π.ρ a (p b) = p (a * b) := by
      simp [p, KernelModelPrototype.orbitLinearMap]
    rw [h1, hV, hV]
    simp [q]
  obtain ⟨c, hc0, hc⟩ := π.exists_inner_map_eq_mul_inner ρ.hom V hVint
  have hgc (a b : A) : g (star a * b) = c * π.vectorFunctional ξ (star a * b) := by
    rw [← hq, ← hV, ← hV, hc, vectorFunctional_star_mul]
    rfl
  have hgeq (a : A) : g a = c * π.vectorFunctional ξ a := by
    have hpos (a : A) (ha : 0 ≤ a) : g a = c * π.vectorFunctional ξ a := by
      have h1 : star (CFC.sqrt a) * CFC.sqrt a = a := by
        rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
      rw [← h1]
      exact hgc _ _
    let D : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual g).toLinearMap -
      (c : ℂ) • (WeakDual.toStrongDual (π.vectorFunctional ξ)).toLinearMap
    have hspan : Submodule.span ℂ {a : A | 0 ≤ a} ≤ D.ker :=
      Submodule.span_le.2 fun a ha ↦ by
        change g a - c * π.vectorFunctional ξ a = 0
        rw [hpos a ha, sub_self]
    rw [CStarAlgebra.span_nonneg] at hspan
    have h1 : g a - c * π.vectorFunctional ξ a = 0 := hspan (Submodule.mem_top (x := a))
    exact sub_eq_zero.mp h1
  refine ⟨c, hc0, ?_, hgeq⟩
  -- Compare the two functionals along elements that move the vector close to itself.
  have hw1 : ‖w‖ ≤ 1 := by
    have h1 : ‖w‖ ^ 2 ≤ 1 := hwnorm.trans_le hg.2
    exact (sq_le_one_iff₀ (norm_nonneg w)).mp h1
  have hqnorm (a : A) : ‖q a‖ = Real.sqrt c * ‖p a‖ := by
    have h1 : ‖q a‖ ^ 2 = c * ‖p a‖ ^ 2 := by
      have := congrArg Complex.re (hc (p a) (p a))
      rw [hV, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      rw [← Complex.ofReal_re (‖q a‖ ^ 2), ← Complex.ofReal_re (c * ‖p a‖ ^ 2)]
      push_cast
      exact this
    rw [← Real.sqrt_sq (norm_nonneg (q a)), h1, Real.sqrt_mul hc0, Real.sqrt_sq (norm_nonneg _)]
  have hineq (x : π.H) : c * ‖⟪ξ, x⟫_ℂ‖ ≤ Real.sqrt c * ‖x‖ := by
    refine hp.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a ↦ ?_
    have h1 : ‖g a‖ = c * ‖⟪ξ, p a⟫_ℂ‖ := by
      rw [hgeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      rfl
    rw [← h1, ← hw, ← hqnorm]
    calc
      ‖⟪w, ρ.hom a w⟫_ℂ‖ ≤ ‖w‖ * ‖q a‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖q a‖ := by gcongr
      _ = ‖q a‖ := one_mul _
  have h1 := hineq ξ
  rw [inner_self_eq_norm_sq_to_K, hξ] at h1
  norm_num at h1
  have h2 := Real.sq_sqrt hc0
  have h3 := Real.sqrt_nonneg c
  nlinarith

/-- [The vector functional of a nonzero vector of an irreducible representation](hyp:hξ0)
[is not zero](goal). -/
theorem exists_vectorFunctional_ne_zero (π : HilbertRepresentation.{u, v} A) {ξ : π.H}
    (hξ0 : ξ ≠ 0) : ∃ a : A, π.vectorFunctional ξ a ≠ 0 := by
  by_contra! hzero
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hp : DenseRange (KernelModelPrototype.orbitLinearMap π ξ) :=
    (Submodule.dense_iff_topologicalClosure_eq_top).2
      (KernelModelPrototype.orbitRange_topologicalClosure_eq_top π ξ hξ0)
  have h0 : ⟪ξ, ξ⟫_ℂ = 0 :=
    hp.induction_on (p := fun x ↦ ⟪ξ, x⟫_ℂ = 0) ξ (isClosed_eq (by fun_prop) (by fun_prop)) hzero
  exact hξ0 (inner_self_eq_zero.mp h0)

/-- [The vector functionals of the unit vectors](hyp:hξ) [of an irreducible representation are
extreme points of the quasi-state space](goal). -/
theorem vectorFunctional_mem_extremePoints (π : HilbertRepresentation.{u, v} A) {ξ : π.H}
    (hξ : ‖ξ‖ = 1) :
    π.vectorFunctional ξ ∈
      (Toolkit.Tricks.Analysis.Normed.quasiStateSpace A).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr
    ⟨π.vectorFunctional_mem_quasiStateSpace hξ.le, fun g hg h hh hgh ↦ ?_⟩
  obtain ⟨s, t, hs, ht, hst, hsum⟩ := hgh
  have hsumapply (a : A) : (s : ℂ) * g a + (t : ℂ) * h a = π.vectorFunctional ξ a := by
    rw [← hsum]
    change _ = s • g a + t • h a
    rw [Complex.real_smul, Complex.real_smul]
  have hsq (a : A) : s * (g (star a * a)).re + t * (h (star a * a)).re = ‖π.ρ a ξ‖ ^ 2 := by
    have h1 := congrArg Complex.re (hsumapply (star a * a))
    rwa [vectorFunctional_star_mul_self, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.ofReal_re] at h1
  obtain ⟨c, hc0, hc1, hc⟩ := π.exists_eq_mul_vectorFunctional hξ g hg hs fun a ↦ by
    have := mul_nonneg ht.le (hh.1 a).1
    linarith [hsq a]
  obtain ⟨d, hd0, hd1, hd⟩ := π.exists_eq_mul_vectorFunctional hξ h hh ht fun a ↦ by
    have := mul_nonneg hs.le (hg.1 a).1
    linarith [hsq a]
  -- The vector functional is not zero, so the coefficients add up to one.
  obtain ⟨a, ha⟩ := π.exists_vectorFunctional_ne_zero
    (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))
  have hcd : s * c + t * d = 1 := by
    have h1 := hsumapply a
    rw [hc, hd] at h1
    have h2 : ((s * c + t * d : ℝ) : ℂ) * π.vectorFunctional ξ a =
        1 * π.vectorFunctional ξ a := by
      push_cast
      rw [one_mul]
      linear_combination h1
    exact_mod_cast mul_right_cancel₀ ha h2
  have hc' : c = 1 := by nlinarith
  refine DFunLike.ext _ _ fun b ↦ ?_
  rw [hc, hc', Complex.ofReal_one, one_mul]

end HilbertRepresentation

end Papers.LiminaryCharacterization20261113.Helpers
