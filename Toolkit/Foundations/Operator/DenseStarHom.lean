module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# *-homomorphisms defined on dense subspaces and on quotients

A contractive linear map between dense subspaces of C*-algebras, which respects products and
adjoints, extends to a *-homomorphism. A *-homomorphism which vanishes on the kernel of a surjective
*-homomorphism factors through it, so it is dominated by it in norm. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

variable {E F G : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra F]
  [NonUnitalCStarAlgebra G] {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Let [e be a linear map with dense range](hyp:he) and [f a linear map dominated by it](hyp:hf).
If [products](hyp:hmul) and [adjoints](hyp:hstar) are respected by the pair, then [there is a
*-homomorphism which takes each e x to f x](goal). -/
theorem exists_starHom_of_denseRange {e : X →ₗ[ℂ] E} {f : X →ₗ[ℂ] F} (he : DenseRange e)
    (hf : ∀ x, ‖f x‖ ≤ ‖e x‖) (hmul : ∀ x y, ∃ z, e z = e x * e y ∧ f z = f x * f y)
    (hstar : ∀ x, ∃ z, e z = star (e x) ∧ f z = star (f x)) :
    ∃ Φ : E →⋆ₙₐ[ℂ] F, ∀ x, Φ (e x) = f x := by
  let T : E →L[ℂ] F := f.extendOfNorm e
  have hT (x : X) : T (e x) = f x :=
    LinearMap.extendOfNorm_eq he ⟨1, fun x ↦ (hf x).trans (one_mul _).ge⟩ x
  have h1 (x y : E) : T (x * y) = T x * T y := by
    refine DenseRange.induction_on₂ (p := fun x y ↦ T (x * y) = T x * T y) he ?_ ?_ x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro x y
      obtain ⟨z, h2, h3⟩ := hmul x y
      rw [← h2, hT, hT, hT, h3]
  have h2 (x : E) : T (star x) = star (T x) := by
    refine DenseRange.induction_on (p := fun x ↦ T (star x) = star (T x)) he x ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro x
      obtain ⟨z, h2, h3⟩ := hstar x
      rw [← h2, hT, hT, h3]
  let Φ : E →⋆ₙₐ[ℂ] F :=
    { toFun := T
      map_smul' := map_smul T
      map_zero' := map_zero T
      map_add' := map_add T
      map_mul' := h1
      map_star' := h2 }
  exact ⟨Φ, hT⟩

/-- If [a surjective *-homomorphism q](hyp:hq) has its kernel in the kernel of a
[*-homomorphism](hyp:Ψ,h), then [the latter is dominated by q in norm](goal). -/
theorem norm_apply_le_of_ker_le {q : E →⋆ₙₐ[ℂ] F} (hq : Function.Surjective q) (Ψ : E →⋆ₙₐ[ℂ] G)
    (h : ∀ x, q x = 0 → Ψ x = 0) (x : E) : ‖Ψ x‖ ≤ ‖q x‖ := by
  have h1 {x y : E} (hxy : q x = q y) : Ψ x = Ψ y := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, hxy, sub_self])
  let g := Function.surjInv hq
  have hg (y : F) : q (g y) = y := Function.surjInv_eq hq y
  let Φ : F →⋆ₙₐ[ℂ] G :=
    { toFun := fun y ↦ Ψ (g y)
      map_smul' := fun c y ↦ by
        rw [← map_smul]
        exact h1 (by rw [hg, map_smul, hg]; rfl)
      map_zero' := h _ (hg 0)
      map_add' := fun y z ↦ by
        rw [← map_add]
        exact h1 (by rw [hg, map_add, hg, hg])
      map_mul' := fun y z ↦ by
        rw [← map_mul]
        exact h1 (by rw [hg, map_mul, hg, hg])
      map_star' := fun y ↦ by
        rw [← map_star]
        exact h1 (by rw [hg, map_star, hg]) }
  have h2 : Φ (q x) = Ψ x := h1 (hg _)
  rw [← h2]
  exact NonUnitalStarAlgHom.norm_apply_le Φ _

end Toolkit.Foundations.Operator
