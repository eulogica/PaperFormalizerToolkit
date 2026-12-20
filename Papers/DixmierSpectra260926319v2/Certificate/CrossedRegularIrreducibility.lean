module

public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularCommutant
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct

/-!
# Irreducibility of the reduced regular point representation

A closed invariant subspace is also invariant under the adjoint action.
Its orthogonal projection therefore commutes with all representation operators.
Freeness at the point makes this projection scalar, and idempotence forces
the scalar to be zero or one.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra
open CollapseS2IrreducibleRepresentationGDelta

/-- An invariant subspace for a star representation has a commuting orthogonal projection. -/
theorem starProjection_commutes_of_starAlgHom_invariant
    {D H : Type*} [Semiring D] [Algebra ℂ D] [Star D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : D →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hInvariant : ∀ (a : D) (v : H), v ∈ K → π a v ∈ K) (a : D) :
    Commute K.starProjection (π a) := by
  change K.starProjection * π a = π a * K.starProjection
  apply ContinuousLinearMap.ext
  intro v
  change K.starProjection (π a v) = π a (K.starProjection v)
  apply Submodule.eq_starProjection_of_mem_orthogonal (K := K)
  · exact hInvariant a _ (K.starProjection_apply_mem v)
  · have hOrthogonal (w : H) (hw : w ∈ Kᗮ) : π a w ∈ Kᗮ := by
      apply (K.mem_orthogonal' _).2
      intro u hu
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star π a]
      exact (K.mem_orthogonal' w).1 hw _ (hInvariant (star a) u hu)
    simpa only [map_sub] using
      hOrthogonal (v - K.starProjection v) (Submodule.sub_starProjection_mem_orthogonal (K := K) v)

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

/-- A closed invariant subspace of the regular point representation is trivial at a free point. -/
theorem reducedPointCrossed_closedInvariant_eq_bot_or_top [T1Space X] [NormalSpace X]
    (x : X) (hfree : ∀ g : Γ, g • x = x → g = 1)
    (K : Submodule ℂ (CrossedPointL2 Γ)) (hClosed : IsClosed (K : Set (CrossedPointL2 Γ)))
    (hInvariant : ∀ (a : ReducedPointCrossedProduct Γ X) (v : CrossedPointL2 Γ),
      v ∈ K → reducedPointCrossedRepresentation Γ X x a v ∈ K) :
    K = ⊥ ∨ K = ⊤ := by
  classical
  letI : CompleteSpace K := hClosed.isComplete.completeSpace_coe
  let π := reducedPointCrossedRepresentation Γ X x
  have hCommute (a : ReducedPointCrossedProduct Γ X) : Commute K.starProjection (π a) :=
    starProjection_commutes_of_starAlgHom_invariant π K hInvariant a
  have hCoefficient (f : C(X, ℂ)) :
      π (reducedPointCrossedCoefficient Γ X f) = regularPointDiagonal x f := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext t
    exact (reducedPointCrossedRepresentation_coefficient Γ X x f v t).trans
      (regularPointDiagonal_apply x f v t).symm
  have hGenerator (g : Γ) : π (reducedPointCrossedGenerator Γ X g) =
      (regularPointLeftShift Γ g).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext t
    exact (reducedPointCrossedRepresentation_generator Γ X x g v t).trans
      (regularPointLeftShift_apply g t v).symm
  have hDiagonals (f : C(X, ℂ)) : Commute K.starProjection (regularPointDiagonal x f) := by
    rw [← hCoefficient f]
    exact hCommute _
  have hShifts (g : Γ) :
      Commute K.starProjection
        (regularPointLeftShift Γ g).toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← hGenerator g]
    exact hCommute _
  obtain ⟨c, hc⟩ := exists_scalar_of_regularPoint_commutes x hfree K.starProjection
    hDiagonals hShifts
  have hPointwise (v : CrossedPointL2 Γ) : K.starProjection v = c • v := by
    change K.starProjection v = (c • (1 : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)) v
    exact congrArg (fun T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ ↦ T v) hc
  have hIdempotent : IsIdempotentElem c := by
    let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
    have hδ : δ (1 : Γ) = 1 := lp.single_apply_self (E := fun _ : Γ => ℂ) 2 (1 : Γ) (1 : ℂ)
    have hProj : K.starProjection * K.starProjection = K.starProjection :=
      K.isIdempotentElem_starProjection
    have hEval := congrArg (fun T : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ ↦ T δ (1 : Γ))
      hProj
    change K.starProjection (K.starProjection δ) (1 : Γ) = K.starProjection δ (1 : Γ) at hEval
    simp only [hPointwise, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hδ, mul_one] at hEval
    exact hEval
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hIdempotent with hZero | hOne
  · left
    apply bot_unique
    intro v hv
    apply (Submodule.mem_bot ℂ).mpr
    have hFix := (Submodule.starProjection_eq_self_iff (K := K)).mpr hv
    rw [hPointwise, hZero, zero_smul] at hFix
    exact hFix.symm
  · right
    apply top_unique
    intro v _
    apply (Submodule.starProjection_eq_self_iff (K := K)).mp
    rw [hPointwise, hOne, one_smul]

/-- The reduced regular point representation at a free point is irreducible. -/
theorem isIrreducibleRep_reducedPointCrossedRepresentation [T1Space X] [NormalSpace X]
    (x : X) (hfree : ∀ g : Γ, g • x = x → g = 1) :
    letI : Nontrivial (CrossedPointL2 Γ) := crossedPointL2_nontrivial Γ
    IsIrreducibleRep (reducedPointCrossedRepresentation Γ X x) := by
  exact reducedPointCrossed_closedInvariant_eq_bot_or_top x hfree

end Papers.DixmierSpectra260926319v2.Certificate
