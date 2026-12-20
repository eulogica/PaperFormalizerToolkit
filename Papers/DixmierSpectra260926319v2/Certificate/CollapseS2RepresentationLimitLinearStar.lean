module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Basic
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2DenseCoordinateTopology

/-!
PF-046 continuation: linear, unit, and star laws pass to all-coordinate strong limits.

Assuming pointwise strong convergence at every algebra element and vector, additive and scalar
compatibility follow from continuity of addition and scalar multiplication. The unit law follows
from the constant sequence of identity operators. The star law follows by passing the Hilbert
inner-product identity for adjoints to the limit. These are the corresponding paper-owned closure
steps; no result is assumed as an axiom.

This module does not include the separate multiplication-limit argument or assemble a
`StarAlgHom`; those remain distinct obligations.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitLinearStar

open Filter
open scoped Topology ComplexInnerProductSpace
open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pointwise limit of fixed-H representations is additive in the algebra variable. -/
theorem pointwise_limit_map_add
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (a b : D) (x : H) :
    T (a + b) x = T a x + T b x := by
  have hLeft := hT (a + b) x
  have hRight := (hT a x).add (hT b x)
  have hSeq : (fun n => π n (a + b) x) = fun n => π n a x + π n b x := by
    funext n
    simp only [map_add, add_apply]
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

/-- The pointwise limit commutes with complex scalar multiplication in the algebra variable. -/
theorem pointwise_limit_map_smul
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (c : ℂ) (a : D) (x : H) :
    T (c • a) x = c • T a x := by
  have hLeft := hT (c • a) x
  have hRight := (hT a x).const_smul c
  have hSeq : (fun n => π n (c • a) x) = fun n => c • (π n a x) := by
    funext n
    simp only [map_smul, smul_apply]
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

/-- The pointwise limit preserves zero. -/
theorem pointwise_limit_map_zero
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (x : H) : T 0 x = 0 := by
  have hLeft := hT 0 x
  have hRight : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0) := tendsto_const_nhds
  have hSeq : (fun n => π n 0 x) = fun _ : ℕ => (0 : H) := by
    funext n
    simp
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

/-- The pointwise limit preserves the identity operator. -/
theorem pointwise_limit_map_one
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (x : H) : T 1 x = x := by
  have hLeft := hT 1 x
  have hRight : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hSeq : (fun n => π n 1 x) = fun _ : ℕ => x := by
    funext n
    simp
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

/-- The pointwise limit preserves the involution, using the adjoint inner-product identity. -/
theorem pointwise_limit_map_star
    (π : ℕ → RepOn D H) (T : D → H →L[ℂ] H)
    (hT : ∀ a x, Tendsto (fun n => π n a x) atTop (𝓝 (T a x)))
    (a : D) : T (star a) = star (T a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff (T (star a)) (T a)).mpr ?_
  intro x y
  have hLeft : Tendsto (fun n => ⟪π n (star a) x, y⟫) atTop
      (𝓝 ⟪T (star a) x, y⟫) := (hT (star a) x).inner tendsto_const_nhds
  have hRight : Tendsto (fun n => ⟪x, π n a y⟫) atTop
      (𝓝 ⟪x, T a y⟫) := tendsto_const_nhds.inner (hT a y)
  have hSeq : (fun n => ⟪π n (star a) x, y⟫) = fun n => ⟪x, π n a y⟫ := by
    funext n
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (π n a) y x
  rw [hSeq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2RepresentationLimitLinearStar

end
