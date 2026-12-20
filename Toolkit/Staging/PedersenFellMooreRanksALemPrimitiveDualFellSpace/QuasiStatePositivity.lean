module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic

/-!
# Positivity and null vectors for quasi-states

The canonical order allows square positivity to use the positive-map and GNS APIs.
An approximate unit recovers vanishing on an element from vanishing on its adjoint square.
-/

@[expose] public section

universe u

open scoped ComplexOrder

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a complex C*-algebra](hyp:A,hA) with [a partial order](hyp:horder)
[whose nonnegative elements are precisely adjoint squares](hyp:hstarOrder),
[a quasi-state](hyp:f,hf) determines [its associated positive linear map](goal), which
[has the same linear action](step:1) and
[preserves the order](step:2). -/
noncomputable def quasiStatePositiveLinearMap [horder : PartialOrder A]
    [hstarOrder : StarOrderedRing A]
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) : A →ₚ[ℂ] ℂ where
  toLinearMap := f.toStrongDual.toLinearMap
  monotone' := by
    intro a b hab
    change f a ≤ f b
    rw [← sub_nonneg, ← map_sub f]
    obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
    rw [hc]
    exact ⟨(hf.1 c).1, (hf.1 c).2.symm⟩

/-- A [quasi-state on a complex C*-algebra](hyp:A,hA,f,hf), evaluated at
[the adjoint of an algebra element](hyp:a), [equals the complex conjugate of its
value at that element](goal). -/
theorem quasiState_apply_star (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) (a : A) :
    f (star a) = star (f a) := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  exact map_star (quasiStatePositiveLinearMap f hf) a

/-- For [a quasi-state on a complex C*-algebra](hyp:A,hA,f,hf), if
[an element's adjoint square has value zero](hyp:x,hx), then
[multiplying that element by the adjoint of any other element](hyp:y)
[also has value zero](goal). -/
theorem quasiState_star_mul_eq_zero_of_square_eq_zero
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) {x : A}
    (hx : f (star x * x) = 0) (y : A) : f (star y * x) = 0 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let p := quasiStatePositiveLinearMap f hf
  have hn : ‖p.toPreGNS x‖ = 0 := by
    rw [p.preGNS_norm_def]
    change Real.sqrt (f (star x * x)).re = 0
    simp [hx]
  have h := norm_inner_le_norm (𝕜 := ℂ) (p.toPreGNS y) (p.toPreGNS x)
  rw [hn, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- For [a quasi-state on a complex C*-algebra](hyp:A,hA,f,hf), if
[an element's adjoint square has value zero](hyp:x,hx), then
[the element itself has value zero](goal). -/
theorem quasiState_apply_eq_zero_of_square_eq_zero
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) {x : A}
    (hx : f (star x * x) = 0) : f x = 0 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hz (y : A) : f (y * x) = 0 := by
    simpa using quasiState_star_mul_eq_zero_of_square_eq_zero f hf hx (star y)
  have ht := f.toStrongDual.continuous.continuousAt.tendsto.comp
    ((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_right x)
  have ht0 : Filter.Tendsto (fun y : A ↦ f (y * x))
      (CStarAlgebra.approximateUnit A) (nhds 0) := by
    simpa only [hz] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : A ↦ (0 : ℂ))
        (CStarAlgebra.approximateUnit A) (nhds 0))
  exact tendsto_nhds_unique ht ht0

end Toolkit.Tricks.Analysis.Normed
