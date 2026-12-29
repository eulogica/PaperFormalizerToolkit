module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiFrechetTower
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorNeighborhoods
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FrechetBoundedNeighborhood

/-!
# Successor stages of the range of an operator on a Banach space

When the domain of the operator is a Banach space, the closures of the images of its balls in
one stage give a basis of neighbourhoods of zero in the next stage. The closure of the image
of the unit ball is therefore a bounded neighbourhood of zero, and the next stage is a Banach
space.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SoleckiTower

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels
open scoped Ordinal Uniformity Pointwise

universe u

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BanachTree.FrechetSpace E] [SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]

local instance polishMultiplicative' : PolishSpace (Multiplicative F) :=
  polishSpace_of_separableFrechet F

variable (A : E →L[ℝ] F) (hA : Function.Injective A)

theorem le_succ (a : CountableOrdinal) : a ≤ a.succ :=
  (lt_add_one a.val).le

/-- The part of the next stage in the closure, in the present stage, of the image of a ball. -/
def ballClosure (a : CountableOrdinal) (ρ : ℝ) : Set (model A hA a.succ).Carrier :=
  {y | transition A hA a a.succ (le_succ a) y ∈
    closure (toModel A hA a '' Metric.closedBall 0 ρ)}

/-- The closures of the images of the balls form a basis at zero in the next stage. -/
theorem nhds_zero_succ_hasBasis (a : CountableOrdinal) :
    (𝓝 (0 : (model A hA a.succ).Carrier)).HasBasis (fun ρ : ℝ ↦ 0 < ρ)
      (ballClosure A hA a) := by
  let H := PolishSubgroup.operatorRange A hA
  let : TopologicalSpace H.subgroup := H.topology
  have : PolishSpace E := polishSpace_of_separableFrechet E
  have : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let e : Multiplicative E ≃ₜ H.subgroup :=
    PolishSubgroup.rangeHomeomorph A.toLinearMap.toAddMonoidHom.toMultiplicative
      A.continuous hA
  have he (x : E) : ((e (Multiplicative.ofAdd x) : H.subgroup) : Multiplicative F) =
      Multiplicative.ofAdd (A x) :=
    PolishSubgroup.coe_rangeHomeomorph_apply _ A.continuous hA _
  have he1 : e (Multiplicative.ofAdd (0 : E)) = 1 := Subtype.ext ((he 0).trans (by simp))
  have hb := soleckiStage_succ_hasBasis_one H a (soleckiStage_antitone H a a.succ (le_succ a))
  have himage (s : Set E) :
      (PolishSubgroup.inclusion (soleckiStage_contains H a) '' (e '' s) :
        Set (soleckiStage H a).subgroup) = toModel A hA a '' s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, Subtype.ext (he x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, Subtype.ext (he x)⟩
  let bs (W : Set H.subgroup) : Set (model A hA a.succ).Carrier :=
    {y | transition A hA a a.succ (le_succ a) y ∈
      @closure _ (model A hA a).instTopologicalSpace
        (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W)}
  have hb' : (𝓝 (0 : (model A hA a.succ).Carrier)).HasBasis
      (fun W : Set H.subgroup ↦ IsOpen W ∧ (1 : H.subgroup) ∈ W) bs := hb
  constructor
  intro t
  rw [hb'.mem_iff]
  constructor
  · rintro ⟨W, ⟨hW, h1⟩, hWt⟩
    have hpre : (e ⁻¹' W : Set E) ∈ 𝓝 (0 : E) :=
      (hW.preimage e.continuous).mem_nhds (show e (Multiplicative.ofAdd (0 : E)) ∈ W from
        he1 ▸ h1)
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
    refine ⟨ρ, hρ, fun y hy ↦ hWt ?_⟩
    refine closure_mono ?_ hy
    rw [← himage]
    exact image_mono (image_subset_iff.mpr hball)
  · rintro ⟨ρ, hρ, hsub⟩
    refine ⟨e '' Metric.ball (0 : E) ρ, ⟨e.isOpenMap _ Metric.isOpen_ball,
      ⟨_, Metric.mem_ball_self hρ, he1⟩⟩, fun y hy ↦ hsub ?_⟩
    refine closure_mono (image_mono Metric.ball_subset_closedBall) ?_
    rw [← himage]
    exact hy

theorem ballClosure_mul (a : CountableOrdinal) {ρ σ : ℝ} (hρ : 0 < ρ) :
    ballClosure A hA a (ρ * σ) = ρ • ballClosure A hA a σ := by
  let N := model A hA a
  have : ContinuousConstSMul ℝ N.Carrier := by
    have : ContinuousSMul ℝ N.Carrier := N.instFrechetSpace.toContinuousSMul
    infer_instance
  have hball : Metric.closedBall (0 : E) (ρ * σ) = ρ • Metric.closedBall (0 : E) σ := by
    rw [smul_closedBall' hρ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hρ]
  have hclosure : closure (toModel A hA a '' Metric.closedBall 0 (ρ * σ)) =
      ρ • closure (toModel A hA a '' Metric.closedBall 0 σ) := by
    rw [hball, image_smul_set, closure_smul₀' hρ.ne']
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  change _ ∈ closure _ ↔ _ ∈ closure _
  rw [hclosure, mem_smul_set_iff_inv_smul_mem₀ hρ.ne', map_smul]

/-- The closure of the image of the unit ball is a bounded neighbourhood of zero. -/
theorem ballClosure_one_isVonNBounded (a : CountableOrdinal) :
    Bornology.IsVonNBounded ℝ (ballClosure A hA a 1) := by
  refine (BanachTree.isVonNBounded_iff_pos_dilation
    (E := (model A hA a.succ).Carrier) _).mpr fun V hV ↦ ?_
  obtain ⟨ρ, hρ, hsub⟩ := (nhds_zero_succ_hasBasis A hA a).mem_iff.mp hV
  refine ⟨ρ⁻¹, inv_pos.mpr hρ, ?_⟩
  have h := ballClosure_mul A hA a (σ := ρ) (inv_pos.mpr hρ)
  rw [inv_mul_cancel₀ hρ.ne'] at h
  rw [h]
  exact smul_set_mono hsub

/-- A successor stage of the range of an operator on a Banach space is a Banach space. -/
theorem succ_banach (a : CountableOrdinal) :
    Nonempty (ModelBanachPresentation (model A hA a.succ)) := by
  let X := (model A hA a.succ).Carrier
  obtain ⟨p, hsep, hUniform, hComplete⟩ :=
    (BanachTree.exists_compatibleBanachNorm_iff_bounded_zero_neighborhood (E := X)).mp
      ⟨ballClosure A hA a 1, (nhds_zero_succ_hasBasis A hA a).mem_of_mem one_pos,
        ballClosure_one_isVonNBounded A hA a⟩
  let N : NormedAddCommGroup X := BanachTree.separatingSeminormNormedAddCommGroup p hsep
  let T₁ := (model A hA a.succ).instTopologicalSpace
  let T₂ := N.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hTop : T₂ = T₁ := congrArg (fun U : UniformSpace X ↦ U.toTopologicalSpace) hUniform
  exact ⟨@ModelBanachPresentation.mk (model A hA a.succ) X N
    (BanachTree.separatingSeminormNormedSpace p hsep) hComplete
      (@ContinuousLinearEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ X T₁ _ X T₂ _ _ _
        (LinearEquiv.refl ℝ X) ((@continuous_id_iff_le X T₁ T₂).mpr hTop.ge)
        ((@continuous_id_iff_le X T₂ T₁).mpr hTop.le))⟩

/-- Saint-Raymond's Theorem 36 for the Solecki tower: the inverse of the inclusion of a
stage in the zeroth stage is of the Baire class given by the index. -/
theorem inverse_baireClass (a : CountableOrdinal) :
    ModelInverseBaireClassLE (model A hA a) (model A hA CountableOrdinal.zero)
      (fun x ↦ transition A hA CountableOrdinal.zero a (canonicalZero_le a) x) a := by
  intro U hU
  obtain ⟨B, hB, hBU⟩ :=
    (soleckiStage_openTrace_and_cumulative (PolishSubgroup.operatorRange A hA) a).1 U hU
  let g : Set.range (fun x ↦ transition A hA CountableOrdinal.zero a (canonicalZero_le a) x) →
      F := fun y ↦ incl A hA CountableOrdinal.zero y.1
  have hg : Continuous g := (incl A hA CountableOrdinal.zero).continuous.comp
    continuous_subtype_val
  have hpre := (show IsSigma F (1 + a.val) B from hB).preimage hg
  convert hpre using 1
  ext y
  have hy : incl A hA a (modelRangeInverse
      (fun x ↦ transition A hA CountableOrdinal.zero a (canonicalZero_le a) x) y) = g y :=
    congrArg (incl A hA CountableOrdinal.zero) (modelRangeInverse_apply_spec _ y)
  change modelRangeInverse _ y ∈ U ↔ g y ∈ B
  rw [← hy, ← hBU]
  exact Iff.rfl

end Papers.ComplexityPolishSubgroups20261115.SoleckiTower
