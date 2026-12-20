module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBounds
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePositivity

/-!
# Bounded functionals on the pre-GNS space

The contractive approximate unit gives the bound needed to apply Riesz representation
on the completed GNS space, without adjoining an identity to the algebra.
-/

public section

universe u

open scoped ComplexOrder InnerProductSpace
open UniformSpace Filter

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]
  [horder : PartialOrder A] [hstarOrder : StarOrderedRing A]

/-- For [a complex C*-algebra](hyp:A,hA) with [a partial order](hyp:horder)
[whose nonnegative elements are precisely adjoint squares](hyp:hstarOrder) and
[a quasi-state](hyp:f,hf),
[the absolute value at an algebra element](hyp:a) [is bounded by the square root of
the functional's norm times the length of that element's canonical Hilbert vector](goal). -/
theorem quasiState_le_preGNS_norm (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A)
    (a : A) :
    ‖f a‖ ≤ Real.sqrt ‖f.toStrongDual‖ *
      ‖(quasiStatePositiveLinearMap f hf).toPreGNS a‖ := by
  let p := quasiStatePositiveLinearMap f hf
  have hbound (e : A) (he : ‖e‖ ≤ 1) :
      ‖p.toPreGNS (star e)‖ ≤ Real.sqrt ‖f.toStrongDual‖ := by
    rw [p.preGNS_norm_def]
    apply Real.sqrt_le_sqrt
    change (f (star (star e) * star e)).re ≤ ‖f.toStrongDual‖
    calc
      _ ≤ ‖f (star (star e) * star e)‖ := Complex.re_le_norm _
      _ ≤ ‖f.toStrongDual‖ * ‖star (star e) * star e‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f.toStrongDual‖ * (‖e‖ * ‖e‖) := by
        gcongr
        simpa only [norm_star] using norm_mul_le (star (star e)) (star e)
      _ ≤ ‖f.toStrongDual‖ * (1 * 1) := by gcongr
      _ = ‖f.toStrongDual‖ := by ring
  have hev : ∀ᶠ e in CStarAlgebra.approximateUnit A,
      ‖f (e * a)‖ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖p.toPreGNS a‖ := by
    filter_upwards [(CStarAlgebra.increasingApproximateUnit A).eventually_norm] with e he
    calc
      ‖f (e * a)‖ = ‖inner ℂ (p.toPreGNS (star e)) (p.toPreGNS a)‖ := by
        rw [p.preGNS_inner_def]
        change ‖f (e * a)‖ = ‖f (star (star e) * a)‖
        rw [star_star]
      _ ≤ ‖p.toPreGNS (star e)‖ * ‖p.toPreGNS a‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖p.toPreGNS a‖ := by
        exact mul_le_mul_of_nonneg_right (hbound e he) (norm_nonneg _)
  exact le_of_tendsto
    ((f.toStrongDual.continuous.continuousAt.tendsto.comp
      ((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_right a)).norm) hev

/-- For [a complex C*-algebra](hyp:A,hA) with [a partial order](hyp:horder)
[whose nonnegative elements are precisely adjoint squares](hyp:hstarOrder) and
[a quasi-state](hyp:f,hf),
[there is a vector in its completed Hilbert representation whose length is at most the
square root of the functional's norm and whose inner products with the canonical
algebra vectors recover the functional](goal). -/
theorem exists_quasiState_rieszVector (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) :
    ∃ v : (quasiStatePositiveLinearMap f hf).GNS,
      ‖v‖ ≤ Real.sqrt ‖f.toStrongDual‖ ∧
      ∀ a : A, inner ℂ v ((quasiStatePositiveLinearMap f hf).toPreGNS a) = f a := by
  let p := quasiStatePositiveLinearMap f hf
  let l : p.PreGNS →ₗ[ℂ] ℂ := f.toStrongDual.toLinearMap.comp p.ofPreGNS.toLinearMap
  let L : p.PreGNS →L[ℂ] ℂ := l.mkContinuous (Real.sqrt ‖f.toStrongDual‖) (by
    intro a
    exact quasiState_le_preGNS_norm f hf (p.ofPreGNS a))
  let F : p.GNS →L[ℂ] ℂ := L.fromCompletion
  have hF (x : p.GNS) : ‖F x‖ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖x‖ := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x =>
      change ‖L.fromCompletion (x : p.GNS)‖ ≤ _
      rw [ContinuousLinearMap.fromCompletion_apply_coe, Completion.norm_coe]
      change ‖f (p.ofPreGNS x)‖ ≤ _
      exact quasiState_le_preGNS_norm f hf (p.ofPreGNS x)
  refine ⟨(InnerProductSpace.toDual ℂ p.GNS).symm F, ?_, ?_⟩
  · rw [(InnerProductSpace.toDual ℂ p.GNS).symm.norm_map]
    exact F.opNorm_le_bound (Real.sqrt_nonneg _) hF
  · intro a
    rw [InnerProductSpace.toDual_symm_apply]
    change L.fromCompletion (p.toPreGNS a : p.GNS) = f a
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl

/-- For [a complex C*-algebra](hyp:A,hA) with [a partial order](hyp:horder)
[whose nonnegative elements are precisely adjoint squares](hyp:hstarOrder) and
[a quasi-state](hyp:f,hf),
let [a vector represent the functional by inner products with the canonical algebra
vectors](hyp:v,hv). Acting on this vector by [an algebra element](hyp:a)
[gives that element's canonical vector in the completed Hilbert representation](goal). -/
theorem quasiState_rieszVector_orbit (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A)
    (v : (quasiStatePositiveLinearMap f hf).GNS)
    (hv : ∀ a : A,
      inner ℂ v ((quasiStatePositiveLinearMap f hf).toPreGNS a) = f a) (a : A) :
    (quasiStatePositiveLinearMap f hf).gnsNonUnitalStarAlgHom a v =
      ((quasiStatePositiveLinearMap f hf).toPreGNS a :
        (quasiStatePositiveLinearMap f hf).GNS) := by
  let p := quasiStatePositiveLinearMap f hf
  apply ext_inner_right ℂ
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih b =>
    rw [← (p.gnsNonUnitalStarAlgHom a).adjoint_inner_right]
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      p.gnsNonUnitalStarAlgHom_apply_coe]
    change inner ℂ v (p.toPreGNS (star a * p.ofPreGNS b) : p.GNS) = _
    rw [hv, Completion.inner_coe, p.preGNS_inner_def]
    rfl

/-- For [a complex C*-algebra](hyp:A,hA) with [a partial order](hyp:horder)
[whose nonnegative elements are precisely adjoint squares](hyp:hstarOrder) and
[a quasi-state](hyp:f,hf),
if [a vector represents the functional by inner products with the canonical algebra
vectors](hyp:v,hv), then [the vectors obtained by acting on it with algebra elements
have dense complex linear span in the completed Hilbert representation](goal). -/
theorem quasiState_rieszVector_dense_span (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A)
    (v : (quasiStatePositiveLinearMap f hf).GNS)
    (hv : ∀ a : A,
      inner ℂ v ((quasiStatePositiveLinearMap f hf).toPreGNS a) = f a) :
    Dense (Submodule.span ℂ (Set.range (fun a : A ↦
      (quasiStatePositiveLinearMap f hf).gnsNonUnitalStarAlgHom a v)) :
        Set (quasiStatePositiveLinearMap f hf).GNS) := by
  let p := quasiStatePositiveLinearMap f hf
  apply (Completion.denseRange_coe (α := p.PreGNS)).mono
  rintro _ ⟨b, rfl⟩
  apply Submodule.subset_span
  exact ⟨p.ofPreGNS b, quasiState_rieszVector_orbit f hf v hv _⟩

end Toolkit.Tricks.Analysis.Normed
