module
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Schur's lemma for families of operators

A bounded operator on a complex Hilbert space that commutes with a self-adjoint family of operators
without proper closed invariant subspaces is a scalar multiple of the identity. The Hilbert space
may have any dimension: the proof uses the continuous functional calculus.
-/

@[expose] public section

universe v w

namespace Toolkit.Foundations.Operator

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

end Toolkit.Foundations.Operator
