module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseMatrixStageCoalescence

/-!
# Density of the unitary groups of full matrix stages

Near an ambient unitary, a matrix approximant has invertible
`star a * a` in its own stage. Its polar factor is a stage unitary.
The square root of `star a * a` controls the change in norm.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped CStarAlgebra Matrix.Norms.L2Operator MatrixOrder Ring

universe u v

variable {A : Type u} {D : Type v} [CStarAlgebra A] [CStarAlgebra D]

private theorem stageMap_sqrt [PartialOrder A] [StarOrderedRing A]
    [PartialOrder D] [StarOrderedRing D] (φ : A →⋆ₐ[ℂ] D) {a : A} (ha : 0 ≤ a) :
    φ (CFC.sqrt a) = CFC.sqrt (φ a) := by
  have hNonneg : 0 ≤ φ (CFC.sqrt a) := by
    let b := CFC.sqrt (CFC.sqrt a)
    have hb : IsSelfAdjoint b := (CFC.sqrt_nonneg (CFC.sqrt a)).isSelfAdjoint
    calc
      0 ≤ star (φ b) * φ b := star_mul_self_nonneg _
      _ = φ (CFC.sqrt a) := by
        rw [← map_star, ← map_mul, hb.star_eq]
        exact congrArg φ (CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg a))
  refine (CFC.sqrt_unique ?_ hNonneg).symm
  rw [← map_mul, CFC.sqrt_mul_sqrt_self a ha]

private theorem exists_unitary_mul_sqrt_eq [PartialOrder A] [StarOrderedRing A]
    [IsDedekindFiniteMonoid A]
    {a : A} (ha : IsUnit (star a * a)) :
    ∃ v : unitary A, (v : A) * CFC.sqrt (star a * a) = a := by
  let p := CFC.sqrt (star a * a)
  let v := a * p⁻¹ʳ
  have hp : IsUnit p := (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg a)).mpr ha
  have hpInv : IsUnit p⁻¹ʳ := by
    obtain ⟨q, hq⟩ := hp
    rw [← hq, Ring.inverse_unit]
    exact (q⁻¹).isUnit
  have hAdj : star (p⁻¹ʳ) = p⁻¹ʳ :=
    (CFC.sqrt_nonneg (star a * a)).isSelfAdjoint.ringInverse.star_eq
  have hSquare : p * p = star a * a := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg a)
  have hv : star v * v = 1 := by
    calc
      star v * v = p⁻¹ʳ * ((star a * a) * p⁻¹ʳ) := by
        simp only [v, star_mul, hAdj, mul_assoc]
      _ = 1 := by
        rw [← hSquare, mul_assoc p p, Ring.mul_inverse_cancel _ hp, mul_one,
          Ring.inverse_mul_cancel _ hp]
  refine ⟨⟨v, ((isUnit_of_mul_isUnit_right ha).mul hpInv).mem_unitary_of_star_mul_self hv⟩, ?_⟩
  change (a * p⁻¹ʳ) * p = a
  rw [mul_assoc, Ring.inverse_mul_cancel _ hp, mul_one]

/-- Compatibility of the connecting maps makes the stage unitary sets nested. -/
theorem matrixStageUnitaries_mono_of_factor
    (d : ℕ → ℕ) (ι : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ →⋆ₐ[ℂ] D)
    (κ : ∀ {m n}, m ≤ n →
      Matrix (Fin (d m)) (Fin (d m)) ℂ →⋆ₐ[ℂ] Matrix (Fin (d n)) (Fin (d n)) ℂ)
    (hκ : ∀ m n (h : m ≤ n), (ι n).comp (κ h) = ι m) :
    Monotone (fun n => matrixStageUnitaries (ι n)) := by
  intro m n h U hU
  obtain ⟨v, hv⟩ := hU
  refine ⟨⟨κ h v, Unitary.map_mem (κ h) v.property⟩, ?_⟩
  calc
    ι n (κ h v) = ((ι n).comp (κ h)) v := rfl
    _ = ι m v := congrArg
      (fun f : Matrix (Fin (d m)) (Fin (d m)) ℂ →⋆ₐ[ℂ] D =>
        f (v : Matrix (Fin (d m)) (Fin (d m)) ℂ)) (hκ m n h)
    _ = (U : D) := hv

/-- A norm-dense union of injectively embedded full matrix algebras has a
norm-dense union of stage unitary groups. -/
theorem dense_iUnion_matrixStageUnitaries
    (d : ℕ → ℕ) (ι : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ →⋆ₐ[ℂ] D)
    (hInj : ∀ n, Function.Injective (ι n))
    (hDense : Dense (⋃ n, Set.range (ι n))) :
    Dense (⋃ n, matrixStageUnitaries (ι n)) := by
  letI : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  apply Metric.dense_iff.mpr
  intro U ε hε
  let u := (U : D)
  have hu : star u * u = 1 := Unitary.coe_star_mul_self U
  have hProd : Continuous (fun a : D => star a * a) := continuous_star.mul continuous_id
  have hSqrt : Continuous (fun a : D => CFC.sqrt (star a * a)) :=
    CFC.continuousOn_sqrt.comp_continuous hProd (fun a => star_mul_self_nonneg a)
  have hProdAt : ContinuousAt (fun a : D => star a * a) u := hProd.continuousAt
  have hSqrtAt : ContinuousAt (fun a : D => CFC.sqrt (star a * a)) u := hSqrt.continuousAt
  have hHalf : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hProdAt 1 zero_lt_one
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.mp hSqrtAt (ε / 2) hHalf
  obtain ⟨a, ha, haStage⟩ := Metric.dense_iff.mp hDense u (min δ (min η (ε / 2)))
    (lt_min hδ (lt_min hη hHalf))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp haStage
  obtain ⟨M, rfl⟩ := hn
  have hClose : dist (ι n M) u < min δ (min η (ε / 2)) := ha
  have hProdClose : ‖star (ι n M) * ι n M - 1‖ < 1 := by
    simpa only [hu, dist_eq_norm] using hδ' (hClose.trans_le (min_le_left _ _))
  have hSqrtClose : ‖CFC.sqrt (star (ι n M) * ι n M) - 1‖ < ε / 2 := by
    simpa only [hu, CFC.sqrt_one, dist_eq_norm] using
      hη' (hClose.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hNormClose : ‖ι n M - u‖ < ε / 2 := by
    simpa only [dist_eq_norm] using
      hClose.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hIso : Isometry (ι n) := NonUnitalStarAlgHom.isometry (ι n) (hInj n)
  have hStageClose : star M * M ∈ Metric.ball 1 1 := by
    rw [Metric.mem_ball, ← hIso.dist_eq, map_one, map_mul, map_star, dist_eq_norm]
    exact hProdClose
  have hStageUnit : IsUnit (star M * M) := by
    by_contra h
    exact (nonunits.subset_compl_ball (mem_nonunits_iff.mpr h)) hStageClose
  obtain ⟨V, hV⟩ := exists_unitary_mul_sqrt_eq hStageUnit
  let Y : unitary D := ⟨ι n V, Unitary.map_mem (ι n) V.property⟩
  have hFac : (Y : D) * CFC.sqrt (star (ι n M) * ι n M) = ι n M := by
    change ι n V * CFC.sqrt (star (ι n M) * ι n M) = ι n M
    rw [← map_star, ← map_mul, ← stageMap_sqrt (ι n) (star_mul_self_nonneg M), ← map_mul, hV]
  have hDiff : (Y : D) - ι n M = (Y : D) * (1 - CFC.sqrt (star (ι n M) * ι n M)) := by
    rw [mul_sub, mul_one, hFac]
  refine ⟨Y, ?_, Set.mem_iUnion.mpr ⟨n, V, rfl⟩⟩
  change dist Y U < ε
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(Y : D) - u‖ < ε
  have hNear : ‖(Y : D) - ι n M‖ < ε / 2 := by
    rw [hDiff, CStarRing.norm_coe_unitary_mul, norm_sub_rev]
    exact hSqrtClose
  calc
    ‖(Y : D) - u‖ ≤ ‖(Y : D) - ι n M‖ + ‖ι n M - u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (Y : D) (ι n M) u
    _ < ε / 2 + ε / 2 := add_lt_add hNear hNormClose
    _ = ε := add_halves ε

end Papers.DixmierSpectra260926319v2.Certificate
