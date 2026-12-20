module

public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Papers.DixmierSpectra260926319v2.Certificate.FixedCarrierCompactAvoidance

/-!
# The fixed-operator norm test for the original nonunital algebra

The functorial unitization maps a pair with scalar part `r` and algebra part
`a` to the pair with parts `r` and `φ a`. Pulling back its closed range along
the target inclusion gives closedness of the original image. The pointwise-SOT
test uses only evaluations on that original algebra.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.FixedCarrierCompactAvoidance

open scoped CStarAlgebra
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrredCountableDensityBridge

/-- Closedness for a nonunital homomorphism follows from the existing Murphy
3.1.6 assumption applied to the functorial unitization. -/
theorem isClosed_range_nonunitalStarAlgHom
    {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) :
    IsClosed (Set.range φ) := by
  have hRange :
      Set.range φ =
        (Unitization.inr : B → Unitization ℂ B) ⁻¹' Set.range (Unitization.starMap φ) := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Unitization.inr a, Unitization.starMap_inr φ a⟩
    · rintro ⟨z, hz⟩
      induction z using Unitization.ind with
      | inl_add_inr r a =>
        have hpair : (Unitization.inl r + Unitization.inr (φ a) : Unitization ℂ B) =
            Unitization.inr b := by
          simpa only [map_add, Unitization.starMap_inl, Unitization.starMap_inr,
            Unitization.algebraMap_eq_inl] using hz
        refine ⟨a, ?_⟩
        simpa only [Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
          using congrArg (fun x : Unitization ℂ B => x.snd) hpair
  rw [hRange]
  exact (murphy_3_1_6_starHom_range_closed (Unitization.starMap φ)).preimage
    Unitization.continuous_inr

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "U" => Unitization ℂ A

/-- On a representation of the unitization, the norm-gap test on the embedded
dense sequence detects omission by the restriction to the original algebra. -/
theorem not_mem_nonunitalRange_iff_avoidanceTest
    {d : ℕ → A} (hd : DenseRange d) (π : RepOn U H) (p : H →L[ℂ] H) :
    p ∉ Set.range (Unitization.starLift.symm π) ↔
      CompactAvoidanceTest (fun n => (d n : U)) p π := by
  let φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := Unitization.starLift.symm π
  have hcont : Continuous (φ : A → H →L[ℂ] H) := by
    let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    exact map_continuous φ
  simpa only [φ, CompactAvoidanceTest, dist_eq_norm, Unitization.starLift_symm_apply_apply] using
    not_mem_range_iff_exists_rat_distance hcont (isClosed_range_nonunitalStarAlgHom φ) hd p

local instance : TopologicalSpace (RepOn U H) := pointwiseSOTTopology U H
local instance : MeasurableSpace (RepOn U H) := borel (RepOn U H)

/-- Omission from the restriction's range is Borel on representations of the
unitization, using the dense sequence from the original algebra. -/
theorem measurableSet_not_mem_nonunitalRange
    [MeasurableSpace H] [BorelSpace H] {ξ : ℕ → H} (hξ : DenseRange ξ)
    {d : ℕ → A} (hd : DenseRange d) (p : H →L[ℂ] H) :
    MeasurableSet {π : RepOn U H | p ∉ Set.range (Unitization.starLift.symm π)} := by
  have hset : {π : RepOn U H | p ∉ Set.range (Unitization.starLift.symm π)} =
      {π : RepOn U H | CompactAvoidanceTest (fun n => (d n : U)) p π} := by
    ext π
    exact not_mem_nonunitalRange_iff_avoidanceTest hd π p
  rw [hset]
  exact measurableSet_compactAvoidanceTest hξ (fun n => (d n : U)) p

end Papers.DixmierSpectra260926319v2.Certificate.FixedCarrierCompactAvoidance

end
