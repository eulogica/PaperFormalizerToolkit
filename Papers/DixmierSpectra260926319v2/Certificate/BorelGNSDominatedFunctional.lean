module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSVectorFunctional
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# A normalized quasi-state dominated on a strongly dense vector orbit

The positive bound factors the functional through the vector orbit.
Its Riesz vector satisfies an adjoint identity that holds for every
bounded operator by strong density. Rank-one operators then give back
the original vector state.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrredCountableDensityBridge

universe u v

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_apply_eq_of_strongOperatorDenseImage
    (π : RepOn A H) (hdense : StrongOperatorDenseImage π) (w z : H)
    (hAdjoint : ∀ a : A, inner ℂ z (π a w) = inner ℂ w (π a z))
    (T : H →L[ℂ] H) : inner ℂ z (T w) = inner ℂ w (T z) := by
  classical
  let S : Set (H × H) := {xy | inner ℂ z xy.1 = inner ℂ w xy.2}
  have hClosed : IsClosed S := isClosed_eq
    ((innerSL ℂ z).continuous.comp continuous_fst)
    ((innerSL ℂ w).continuous.comp continuous_snd)
  have hSubset : Set.range (fun a : A => (π a w, π a z)) ⊆ S := by
    rintro _ ⟨a, rfl⟩
    exact hAdjoint a
  change (T w, T z) ∈ S
  apply closure_minimal hSubset hClosed
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let F : Finset H := insert w {z}
  have hwF : w ∈ F := Finset.mem_insert_self w {z}
  have hzF : z ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  obtain ⟨a, ha⟩ := hdense T F ε hε
  have hW : dist (T w) (π a w) < ε := by
    rw [dist_comm (T w) (π a w)]
    exact ha w hwF
  have hZ : dist (T z) (π a z) < ε := by
    rw [dist_comm (T z) (π a z)]
    exact ha z hzF
  refine ⟨(π a w, π a z), ⟨a, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hW, hZ⟩

/-- A normalized quasi-state dominated by a positive multiple of the
vector-state bound on adjoint squares equals the vector state. -/
theorem normalizedQuasiState_eq_repOnVectorState_of_domination
    (π : RepOn A H) (hdense : StrongOperatorDenseImage π) (w : H) (hw : ‖w‖ = 1)
    (g : WeakDual ℂ A) (hg : g ∈ normalizedQuasiStateSpace A)
    (c : ℝ) (hc : 0 < c)
    (hDom : ∀ a : A, c * (g (star a * a)).re ≤ ((repOnVectorState π w hw).val (star a * a)).re) :
    g = (repOnVectorState π w hw).val := by
  classical
  let E : A →ₗ[ℂ] H :=
    { toFun := fun a => π a w
      map_add' := by intro a b; rw [map_add, add_apply]
      map_smul' := by intro z a; simp only [RingHom.id_apply, map_smul, smul_apply] }
  have hUnitInner : inner ℂ w w = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw] <;> simp
  have hE : DenseRange E := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha⟩ := hdense (rankOne ℂ x w) {w} ε hε
    have hAt := ha w (Finset.mem_singleton_self w)
    rw [rankOne_apply, hUnitInner, one_smul] at hAt
    refine ⟨E a, ⟨a, rfl⟩, ?_⟩
    change dist x (π a w) < ε
    rw [dist_comm]
    exact hAt
  have hSquare (a : A) :
      ((repOnVectorState π w hw).val (star a * a)).re = ‖π a w‖ ^ 2 := by
    rw [repOnVectorState_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← RCLike.re_eq_complex_re]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (π a w)
  have hApply (a : A) : ‖g a‖ ≤ Real.sqrt ((g (star a * a)).re) := by
    let := CStarAlgebra.spectralOrder A
    let := CStarAlgebra.spectralOrderedRing A
    let p := quasiStatePositiveLinearMap g hg.1
    calc
      ‖g a‖ ≤ Real.sqrt ‖g.toStrongDual‖ * ‖p.toPreGNS a‖ :=
        quasiState_le_preGNS_norm g hg.1 a
      _ ≤ 1 * ‖p.toPreGNS a‖ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg.1.2) (norm_nonneg _)
      _ = Real.sqrt ((g (star a * a)).re) := by rw [one_mul, p.preGNS_norm_def] <;> rfl
  have hBound : ∃ K : ℝ, ∀ a, ‖g.toStrongDual.toLinearMap a‖ ≤ K * ‖E a‖ := by
    refine ⟨(Real.sqrt c)⁻¹, fun a => ?_⟩
    change ‖g a‖ ≤ (Real.sqrt c)⁻¹ * ‖π a w‖
    have hLe : (g (star a * a)).re ≤ ‖π a w‖ ^ 2 / c := (le_div_iff₀ hc).mpr (by
      simpa only [hSquare a, mul_comm] using hDom a)
    have hSqrt := Real.sqrt_le_sqrt hLe
    rw [Real.sqrt_div (sq_nonneg _) c, Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul] at hSqrt
    exact (hApply a).trans hSqrt
  let L := g.toStrongDual.toLinearMap.extendOfNorm E
  let z := (InnerProductSpace.toDual ℂ H).symm L
  have hRiesz (a : A) : inner ℂ z (π a w) = g a := by
    change inner ℂ ((InnerProductSpace.toDual ℂ H).symm L) (E a) = g a
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq (f := g.toStrongDual.toLinearMap) (e := E) hE hBound a
  have hAdjoint (a : A) : inner ℂ z (π a w) = inner ℂ w (π a z) := by
    calc
      _ = g a := hRiesz a
      _ = star (g (star a)) := by rw [quasiState_apply_star g hg.1 a, star_star]
      _ = inner ℂ w (π a z) := by
        rw [← hRiesz (star a), map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
        exact inner_conj_symm _ _
  have hAll (T : H →L[ℂ] H) : inner ℂ z (T w) = inner ℂ w (T z) :=
    inner_apply_eq_of_strongOperatorDenseImage π hdense w z hAdjoint T
  have hZw : inner ℂ z w = 1 := by
    have hb := hRiesz (1 : A)
    rwa [map_one, one_apply_eq_self, hg.2] at hb
  have hWz : inner ℂ w z = 1 := by
    calc
      inner ℂ w z = starRingEnd ℂ (inner ℂ z w) := (inner_conj_symm w z).symm
      _ = 1 := (congrArg (starRingEnd ℂ) hZw).trans (map_one (starRingEnd ℂ))
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro a
  change g a = (repOnVectorState π w hw).val a
  rw [repOnVectorState_apply, ← hRiesz a]
  have h := hAll (rankOne ℂ (π a w) w)
  simpa only [rankOne_apply, hUnitInner, hWz, one_smul] using h

end Papers.DixmierSpectra260926319v2.Certificate
