module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

/-!
PF-047 paper-owned assembly bridge for arXiv:2609.26319v2, §2.2.

This module assembles the existing, separately named Murphy source gates with the already checked
countable-density and source-ball modules. It proves the local rescaling step from density of the
represented unit ball to strong density of the full image. It does not introduce a combined source
gate and does not reprove Murphy's irreducibility, Kaplansky-density, quotient, isometry, or
closed-range theorems. The source-ball theorem transitively consumes the distinct Murphy
§3.1.4/§3.1.5 gates; this module directly uses the existing §4.1.12, §4.3.3(3), and shared
§3.1.6 gates. The final equivalence is conditional on precisely those imported literature gates.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCriterionBridge

open scoped CStarAlgebra
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCountableDensityBridge
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

universe u v w

variable {D : Type u} {H : Type v}
  [CStarAlgebra D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar multiplication of a continuous linear operator, made explicit through its underlying
linear map and the standard boundedness constructor. This avoids letting elaboration coerce the
operator to a bare `LinearMap` in norm expressions. -/
private def scaleContinuousLinearMap (c : ℂ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (c • (T : H →ₗ[ℂ] H)).mkContinuous (‖c‖ * ‖T‖) (by
    intro x
    change ‖c • T x‖ ≤ (‖c‖ * ‖T‖) * ‖x‖
    rw [norm_smul]
    calc
      ‖c‖ * ‖T x‖ ≤ ‖c‖ * (‖T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
      _ = (‖c‖ * ‖T‖) * ‖x‖ := by ring)

@[simp] private theorem scaleContinuousLinearMap_apply (c : ℂ)
    (T : H →L[ℂ] H) (x : H) :
    scaleContinuousLinearMap c T x = c • T x := rfl

/-- For a fixed-carrier representation, strong density of the full image is equivalent to strong
density of the source unit ball inside the operator unit ball. The forward implication is the
paper-owned combination of Murphy's Kaplansky gate with the separately proved source-ball lift;
the reverse implication is the local scalar-rescaling argument. -/
theorem strongOperatorDenseImage_iff_strongDenseContractiveImage
    (π : RepOn D H) :
    StrongOperatorDenseImage π ↔ StrongDenseContractiveImage π := by
  constructor
  · intro hfull T F ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let S : StarSubalgebra ℂ (H →L[ℂ] H) := π.range
    have hclosedRange : IsClosed (Set.range π) :=
      murphy_3_1_6_starHom_range_closed π
    have hSclosed : IsClosed (S : Set (H →L[ℂ] H)) := by
      simpa [S, StarAlgHom.range] using hclosedRange
    have hTclosure : StrongClosureTest (S : Set (H →L[ℂ] H)) T.1 := by
      intro G η hη
      obtain ⟨a, ha⟩ := hfull T.1 G η hη
      refine ⟨π a, ?_, ha⟩
      exact ⟨a, rfl⟩
    obtain ⟨s, hsNorm, hsApprox⟩ :=
      murphy_4_3_3_3_kaplansky_unitBall_strongDense S hSclosed T hTclosure F δ hδ
    have hsRange : (s : H →L[ℂ] H) ∈ π.range := s.property
    obtain ⟨a, haNorm, haApprox⟩ :=
      representationRange_sourceBall_finiteVector π ⟨s, hsRange⟩ hsNorm F hδ
    refine ⟨⟨a, haNorm⟩, ?_⟩
    intro ξ hξ
    calc
      dist (π a ξ) (T.1 ξ) ≤
          dist (π a ξ) ((s : H →L[ℂ] H) ξ) +
            dist ((s : H →L[ℂ] H) ξ) (T.1 ξ) := dist_triangle _ _ _
      _ < δ + δ := add_lt_add (haApprox ξ hξ) (hsApprox ξ hξ)
      _ < ε := by dsimp [δ]; linarith
  · intro hcontract T F ε hε
    let R : ℝ := ‖T‖ + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hRnorm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real]
      exact abs_of_nonneg hRpos.le
    have hRcomplex : (R : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hRpos)
    have hRinvnorm : ‖(R : ℂ)⁻¹‖ = R⁻¹ := by
      rw [norm_inv, hRnorm]
    have hTR : ‖T‖ ≤ R := by dsimp [R]; linarith
    have hscalarBoundReal : R⁻¹ * ‖T‖ ≤ 1 := by
      calc
        R⁻¹ * ‖T‖ ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left hTR (inv_nonneg.mpr hRpos.le)
        _ = 1 := by
          dsimp [R]
          field_simp [ne_of_gt hRpos]
    have hscalarBound : ‖(R : ℂ)⁻¹‖ * ‖T‖ ≤ 1 := by
      rw [hRinvnorm]
      exact hscalarBoundReal
    let T₀op : H →L[ℂ] H := scaleContinuousLinearMap ((R : ℂ)⁻¹) T
    have hTcontract : ‖T₀op‖ ≤ 1 := by
      apply T₀op.opNorm_le_bound zero_le_one
      intro x
      rw [scaleContinuousLinearMap_apply, norm_smul]
      calc
        ‖(R : ℂ)⁻¹‖ * ‖T x‖ ≤ ‖(R : ℂ)⁻¹‖ * (‖T‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
        _ = (‖(R : ℂ)⁻¹‖ * ‖T‖) * ‖x‖ := by ring
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hscalarBound (norm_nonneg _)
    let T₀ : OperatorUnitBall H := ⟨T₀op, hTcontract⟩
    let δ : ℝ := ε / R
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨b, hb⟩ := hcontract T₀ F δ hδ
    have hscaleCoeff : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hRcomplex
    have hscaleTarget (ξ : H) :
        (R : ℂ) • (T₀.1 ξ) = T ξ := by
      change (R : ℂ) • (scaleContinuousLinearMap ((R : ℂ)⁻¹) T ξ) = T ξ
      rw [scaleContinuousLinearMap_apply, smul_smul, hscaleCoeff, one_smul]
    have hdistScale (x y : H) :
        dist ((R : ℂ) • x) ((R : ℂ) • y) = R * dist x y := by
      rw [dist_smul₀, hRnorm]
    have hmap (ξ : H) :
        π ((R : ℂ) • b.1) ξ = (R : ℂ) • (π b.1 ξ) := by
      rw [map_smul, ContinuousLinearMap.smul_apply]
    let a : D := (R : ℂ) • b.1
    refine ⟨a, ?_⟩
    intro ξ hξ
    change dist (π ((R : ℂ) • b.1) ξ) (T ξ) < ε
    rw [hmap ξ, ← hscaleTarget ξ, hdistScale]
    calc
      R * dist (π b.1 ξ) (T₀.1 ξ) < R * δ :=
        mul_lt_mul_of_pos_left (hb ξ hξ) hRpos
      _ = ε := by
        dsimp [δ]
        field_simp [ne_of_gt hRpos]

/-- The paper's countable finite-vector condition is equivalent to irreducibility on a fixed
nonzero Hilbert carrier, under the separately named Murphy source gates imported by the two
support modules. This is the paper-specific assembly theorem; it does not assume the desired
countable criterion as a premise. -/
theorem irreducible_iff_countableApproximationCondition
    [Nontrivial H]
    {A O V : Type*}
    (tests : CountableIrredTestFamilies D H A O V)
    (π : RepOn D H) :
    IsIrreducibleRep π ↔ countableApproximationCondition tests π := by
  calc
    IsIrreducibleRep π ↔ StrongOperatorDenseImage π :=
      murphy_4_1_12_irreducible_iff_strongOperatorDense π
    _ ↔ StrongDenseContractiveImage π :=
      strongOperatorDenseImage_iff_strongDenseContractiveImage π
    _ ↔ countableApproximationCondition tests π :=
      (countableApproximationCondition_iff_strongDenseContractiveImage tests π).symm

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredCriterionBridge

end







