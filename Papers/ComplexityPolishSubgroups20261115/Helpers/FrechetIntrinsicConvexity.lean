module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetPolishSubgroups

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set Filter Topology TopologicalSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalGroup (Multiplicative X)] [PolishSpace (Multiplicative X)]
  (H : PolishSubgroup (Multiplicative X)) (h : RealScalarStable H.subgroup)

/-- Borel compatibility makes a homomorphism into the intrinsic submodule
continuous whenever its composite with the ambient inclusion is continuous. -/
theorem intrinsicRealLift_continuous {V : Type*} [AddGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [BaireSpace V] :
    let M := realSubmoduleOfStable H.subgroup h
    let : TopologicalSpace M := H.intrinsicRealTopology h
    ∀ f : V →+ M, Continuous (fun x : V ↦ (f x : X)) → Continuous f := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup h
  let : TopologicalSpace M := H.intrinsicRealTopology h
  let : IsTopologicalAddGroup M := H.intrinsicRealTopology_addGroup h
  let : PolishSpace M := H.intrinsicRealTopology_polish h
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro f hf
  have hB : borel M = MeasurableSpace.comap (fun x : M ↦ (x : X)) (borel X) := H.borel_eq
  have hm : Measurable f := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap f (borel M) ≤ borel V
    rw [hB, MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp hf.measurable
  let : BaireSpace (Multiplicative V) := inferInstanceAs (BaireSpace V)
  let : SeparableSpace (Multiplicative M) := inferInstanceAs (SeparableSpace M)
  let : MeasurableSpace (Multiplicative V) := borel (Multiplicative V)
  let : BorelSpace (Multiplicative V) := ⟨rfl⟩
  let : MeasurableSpace (Multiplicative M) := borel (Multiplicative M)
  let : BorelSpace (Multiplicative M) := ⟨rfl⟩
  exact Literature.kechrisAutomaticContinuity (Multiplicative V) (Multiplicative M) f.toMultiplicative
    (baireMeasurableMap_of_measurable (show Measurable f.toMultiplicative from hm))

variable [ContinuousSMul ℝ X]

/-- The actual intrinsic topology is a real vector topology when it has an
absolutely convex basis. Separate scalar continuity follows from Borel
compatibility. Balanced neighborhoods give joint continuity at zero. -/
theorem intrinsicReal_continuousSMul_of_absConvexBasis :
    let M := realSubmoduleOfStable H.subgroup h
    let : TopologicalSpace M := H.intrinsicRealTopology h
    (𝓝 (0 : M)).HasBasis (fun U : Set M ↦ U ∈ 𝓝 (0 : M) ∧ AbsConvex ℝ U) id →
    ContinuousSMul ℝ M := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup h
  let : TopologicalSpace M := H.intrinsicRealTopology h
  let : IsTopologicalAddGroup M := H.intrinsicRealTopology_addGroup h
  let : PolishSpace M := H.intrinsicRealTopology_polish h
  intro hBasis
  apply ContinuousSMul.of_nhds_zero
  · rw [Filter.tendsto_def]
    intro U hU
    obtain ⟨V, ⟨hV, hAbs⟩, hVU⟩ := hBasis.mem_iff.mp hU
    refine Filter.mem_of_superset (Filter.prod_mem_prod
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hV) ?_
    rintro ⟨a, x⟩ ⟨ha, hx⟩
    have haNorm : ‖a‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
    exact hVU (hAbs.1.smul_mem haNorm hx)
  · intro x
    let f : ℝ →+ M :=
      { toFun := fun a ↦ a • x
        map_zero' := zero_smul ℝ x
        map_add' := fun a b ↦ add_smul a b x }
    have hf := H.intrinsicRealLift_continuous h f
      (show Continuous (fun a : ℝ ↦ a • (x : X)) from continuous_id.smul continuous_const)
    have hZero : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.continuousAt
    change Tendsto f (𝓝 (0 : ℝ)) (𝓝 (0 : M))
    simpa only [map_zero] using hZero
  · intro a
    let f : M →+ M :=
      { toFun := fun x ↦ a • x
        map_zero' := smul_zero a
        map_add' := fun x y ↦ smul_add a x y }
    have hIncl : Continuous (fun x : M ↦ (x : X)) := H.continuous_inclusion
    have hf := H.intrinsicRealLift_continuous h f ((continuous_const_smul a).comp hIncl)
    have hZero : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.continuousAt
    change Tendsto f (𝓝 (0 : M)) (𝓝 (0 : M))
    simpa only [map_zero] using hZero

/-- The absolutely convex basis upgrades the literal scalar-stable Polish
submodule to Fréchet on the original compatible uniformity. -/
theorem intrinsicReal_frechet_of_absConvexBasis :
    let M := realSubmoduleOfStable H.subgroup h
    let : TopologicalSpace M := H.intrinsicRealTopology h
    (𝓝 (0 : M)).HasBasis (fun U : Set M ↦ U ∈ 𝓝 (0 : M) ∧ AbsConvex ℝ U) id →
    @BanachTree.FrechetSpace M inferInstance inferInstance (H.intrinsicRealUniformity h) := by
  dsimp only
  let M := realSubmoduleOfStable H.subgroup h
  let : UniformSpace M := H.intrinsicRealUniformity h
  let : TopologicalSpace M := H.intrinsicRealTopology h
  let : IsTopologicalAddGroup M := H.intrinsicRealTopology_addGroup h
  let : PolishSpace M := H.intrinsicRealTopology_polish h
  intro hBasis
  exact
    { toIsUniformAddGroup := H.intrinsicRealUniformity_group h
      toContinuousSMul := H.intrinsicReal_continuousSMul_of_absConvexBasis h hBasis
      toCompleteSpace := H.intrinsicRealUniformity_complete h
      toMetrizableSpace := inferInstance
      toLocallyConvexSpace := LocallyConvexSpace.ofBasisZero ℝ M id _ hBasis (fun _ hU ↦ hU.2.2) }

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
