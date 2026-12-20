module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARAlgebraicLimit
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseMatrixStageUnitaryDensity

/-!
# The CAR algebra from its matrix system

Complete the algebraic limit in its stage norm. Extend the involution
continuously and transfer its identities from the dense subalgebra.
The completed algebra has a dense union of full matrix stages and a
dense union of their unitary groups.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open UniformSpace
open scoped Matrix.Norms.L2Operator

abbrev CARAlgebra := Completion CARAlgebraic

noncomputable instance carCompletionStar : Star CARAlgebra where
  star := Completion.map (star : CARAlgebraic → CARAlgebraic)

theorem carCompletion_star_coe (x : CARAlgebraic) :
    star (x : CARAlgebra) = (star x : CARAlgebraic) :=
  Completion.map_coe (star_isometry : Isometry (star : CARAlgebraic → CARAlgebraic)).uniformContinuous x

instance carCompletionContinuousStar : ContinuousStar CARAlgebra :=
  ⟨Completion.continuous_map⟩

noncomputable instance carCompletionStarRing : StarRing CARAlgebra where
  __ := (inferInstance : Star CARAlgebra)
  star_involutive x :=
    Completion.induction_on x
      (isClosed_eq (continuous_star.comp continuous_star) continuous_id)
      (fun a => by simp only [carCompletion_star_coe, star_star])
  star_add x y :=
    Completion.induction_on₂ x y
      (isClosed_eq (continuous_star.comp (continuous_fst.add continuous_snd))
        ((continuous_star.comp continuous_fst).add (continuous_star.comp continuous_snd)))
      (fun a b => by simp only [← Completion.coe_add, carCompletion_star_coe, star_add])
  star_mul x y :=
    Completion.induction_on₂ x y
      (isClosed_eq (continuous_star.comp (continuous_fst.mul continuous_snd))
        ((continuous_star.comp continuous_snd).mul (continuous_star.comp continuous_fst)))
      (fun a b => by simp only [← Completion.coe_mul, carCompletion_star_coe, star_mul])

noncomputable instance carCompletionNormedAlgebra : NormedAlgebra ℂ CARAlgebra where
  __ := (inferInstance : Algebra ℂ CARAlgebra)
  norm_smul_le z x := (norm_smul z x).le

instance carCompletionStarModule : StarModule ℂ CARAlgebra where
  star_smul z x :=
    Completion.induction_on x
      (isClosed_eq (continuous_star.comp (continuous_id.const_smul z))
        (continuous_star.const_smul (star z)))
      (fun a => by simp only [← Completion.coe_smul, carCompletion_star_coe, star_smul])

instance carCompletionCStarRing : CStarRing CARAlgebra where
  norm_mul_self_le x :=
    Completion.induction_on x
      (isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp (continuous_star.mul continuous_id)))
      (fun a => by
        simpa only [carCompletion_star_coe, ← Completion.coe_mul, Completion.norm_coe]
          using CStarRing.norm_mul_self_le a)

noncomputable instance carCompletionCStarAlgebra : CStarAlgebra CARAlgebra where
  __ := (inferInstance : NormedRing CARAlgebra)
  __ := (inferInstance : StarRing CARAlgebra)
  __ := (inferInstance : CompleteSpace CARAlgebra)
  __ := (inferInstance : CStarRing CARAlgebra)
  __ := (inferInstance : NormedAlgebra ℂ CARAlgebra)
  __ := (inferInstance : StarModule ℂ CARAlgebra)

noncomputable def carCompletionInclusion : CARAlgebraic →⋆ₐ[ℂ] CARAlgebra where
  toAlgHom :=
    { toRingHom := Completion.coeRingHom
      commutes' := fun _ => rfl }
  map_star' x := (carCompletion_star_coe x).symm

/-- The matrix stages embedded in the completed CAR algebra. -/
noncomputable def carInclusion (n : ℕ) : CARMatrix n →⋆ₐ[ℂ] CARAlgebra :=
  carCompletionInclusion.comp (carAlgebraicInclusion n)

theorem carInclusion_comp {n m : ℕ} (h : n ≤ m) :
    (carInclusion m).comp (carStageMap n m h) = carInclusion n := by
  ext a
  change carCompletionInclusion ((carAlgebraicInclusion m).comp (carStageMap n m h) a) =
    carCompletionInclusion (carAlgebraicInclusion n a)
  rw [carAlgebraicInclusion_comp h]

theorem carInclusion_isometry (n : ℕ) : Isometry (carInclusion n) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  change ‖(carAlgebraicInclusion n a : CARAlgebra)‖ = ‖a‖
  rw [Completion.norm_coe, norm_carAlgebraicInclusion]

/-- The CAR algebra is the norm closure of its full matrix stages. -/
theorem dense_iUnion_carInclusion : Dense (⋃ n, Set.range (carInclusion n)) := by
  have hRange : (⋃ n, Set.range (carInclusion n)) =
      Set.range ((↑) : CARAlgebraic → CARAlgebra) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨carAlgebraicInclusion n a, rfl⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨n, a, rfl⟩ := carAlgebraic_exists_inclusion b
      exact Set.mem_iUnion.mpr ⟨n, a, rfl⟩
  rw [hRange]
  exact Completion.denseRange_coe

theorem monotone_carStageUnitaries : Monotone (fun n => matrixStageUnitaries (carInclusion n)) :=
  matrixStageUnitaries_mono_of_factor (fun n => 2 ^ n) carInclusion
    (fun {m n} h => carStageMap m n h) (fun _ _ h => carInclusion_comp h)

theorem dense_iUnion_carStageUnitaries : Dense (⋃ n, matrixStageUnitaries (carInclusion n)) :=
  dense_iUnion_matrixStageUnitaries (fun n => 2 ^ n) carInclusion
    (fun n => (carInclusion_isometry n).injective) dense_iUnion_carInclusion

private theorem separableSpace_carMatrix (n : ℕ) : TopologicalSpace.SeparableSpace (CARMatrix n) := by
  let E := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 ^ n))
  have hContinuous : Continuous E.symm :=
    (NonUnitalStarAlgHom.isometry E.symm E.symm.injective).continuous
  have hSep := TopologicalSpace.isSeparable_range hContinuous
  have hSurj : Function.Surjective (fun x => E.symm x) := fun y =>
    ⟨E y, E.symm_apply_apply y⟩
  rw [Set.range_eq_univ.mpr hSurj] at hSep
  exact TopologicalSpace.isSeparable_univ_iff.mp hSep

instance carCompletionSeparableSpace : TopologicalSpace.SeparableSpace CARAlgebra := by
  apply dense_iUnion_carInclusion.isSeparable_iff.mp
  apply TopologicalSpace.IsSeparable.iUnion
  intro n
  letI := separableSpace_carMatrix n
  exact TopologicalSpace.isSeparable_range (carInclusion_isometry n).continuous

end Papers.DixmierSpectra260926319v2.Certificate
