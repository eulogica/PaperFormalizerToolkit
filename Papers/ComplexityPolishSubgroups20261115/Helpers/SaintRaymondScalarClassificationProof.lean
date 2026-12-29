module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTowerDuals
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorAdjointCriterionSource

/-!
# Saint-Raymond's classification of Borel linear forms

Let `A` be an injective operator from a separable Banach space to a separable Fréchet space.
A Borel linear form on the range of `A` is of Baire class `a` exactly when it belongs to the
class with index `a` that is obtained from the continuous forms by iterated limits of
sequences (Saint-Raymond 1976, Corollary 42). Both conditions say that the form is continuous
for the topology of the Solecki stage with index `a`. For the Baire classes this uses the
openness of Vaught transforms in the stages.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels WeakStarDerivative
open scoped Ordinal Uniformity Pointwise

universe u

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

namespace SoleckiTower

/-- A closed subspace of a Fréchet space is a Fréchet space. -/
theorem frechetSpace_of_isClosed {F : Type u} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [BanachTree.FrechetSpace F] (C : Submodule ℝ F) (hC : IsClosed (C : Set F)) :
    BanachTree.FrechetSpace C := by
  have : IsUniformAddGroup C := IsUniformAddGroup.comap C.toAddSubgroup.subtype
  have : CompleteSpace C := hC.completeSpace_coe
  have : MetrizableSpace C := MetrizableSpace.subtype (C : Set F)
  have : LocallyConvexSpace ℝ C := by
    have : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
    infer_instance
  constructor

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BanachTree.FrechetSpace E] [SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]

local instance polishMultiplicative₃ : PolishSpace (Multiplicative F) :=
  polishSpace_of_separableFrechet F

variable (A : E →L[ℝ] F) (hA : Function.Injective A)

/-- The dual of the zeroth stage is the range of the adjoint operator. -/
theorem transposeRange_zero [PolynormableSpace ℝ F] :
    ModelTransposeRange (model A hA CountableOrdinal.zero)
      (toModel A hA CountableOrdinal.zero) = adjointImage A := by
  let C := (LinearMap.range A.toLinearMap).topologicalClosure
  have hC : IsClosed (C : Set F) := Submodule.isClosed_topologicalClosure _
  have : BanachTree.FrechetSpace C := frechetSpace_of_isClosed C hC
  have : PolishSpace F := polishSpace_of_separableFrechet F
  have : PolishSpace C := hC.polishSpace
  have : SeparableSpace C := inferInstance
  have hle : (PolishSubgroup.operatorRange C.subtypeL Subtype.val_injective).subgroup ≤
      (stage A hA CountableOrdinal.zero).subgroup := by
    have h0 : stage A hA CountableOrdinal.zero =
      soleckiStageZero (PolishSubgroup.operatorRange A hA) := soleckiStage_zero _
    rw [h0, soleckiStageZero_subgroup]
    rintro _ ⟨y, rfl⟩
    exact y.2
  let m : C →L[ℝ] (model A hA CountableOrdinal.zero).Carrier :=
    PolishSubgroup.operatorToModel C.subtypeL Subtype.val_injective
      (stage_isIntrinsicFrechet A hA CountableOrdinal.zero) hle
  ext φ
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨χ, hχ⟩ := StrongDual.exists_extension C (ψ.comp m)
    refine ⟨χ, ContinuousLinearMap.ext fun x ↦ ?_⟩
    exact (hχ ⟨A x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩).trans (hψ x)
  · rintro ⟨χ, hχ⟩
    exact ⟨χ.comp (incl A hA CountableOrdinal.zero), fun x ↦ DFunLike.congr_fun hχ x⟩

/-- A linear functional on `E` that is, on the range of the operator, of the Baire class with
index `a` is continuous for the topology of the stage with this index. -/
theorem mem_transposeRange_of_baireClass (a : CountableOrdinal) (g : StrongDual ℝ E)
    (φ : LinearMap.range A.toLinearMap → ℝ) (hφ : ∀ x, φ ⟨A x, x, rfl⟩ = g x)
    (hclass : SourceBaireClassLE φ a) :
    StrongDual.toWeakDual g ∈ ModelTransposeRange (model A hA a) (toModel A hA a) := by
  let H := PolishSubgroup.operatorRange A hA
  let : TopologicalSpace H.subgroup := H.topology
  have : PolishSpace H.subgroup := H.polish
  let : MulAction H.subgroup (Multiplicative F) := H.intrinsicLeftAction
  have : PolishSpace E := polishSpace_of_separableFrechet E
  have : PolishSpace (Multiplicative E) := inferInstanceAs (PolishSpace E)
  let e : Multiplicative E ≃ₜ H.subgroup :=
    PolishSubgroup.rangeHomeomorph A.toLinearMap.toAddMonoidHom.toMultiplicative
      A.continuous hA
  have he (x : E) : ((e (Multiplicative.ofAdd x) : H.subgroup) : Multiplicative F) =
      Multiplicative.ofAdd (A x) :=
    PolishSubgroup.coe_rangeHomeomorph_apply _ A.continuous hA _
  obtain ⟨B₀, hB, hBφ⟩ := (hclass (Metric.ball 0 1) Metric.isOpen_ball).exists_ambient
  let B : Set (Multiplicative F) := B₀
  have hmemB (x : E) : Multiplicative.ofAdd (A x) ∈ B ↔ |g x| < 1 := by
    have h : A x ∈ B₀ ↔ φ ⟨A x, x, rfl⟩ ∈ Metric.ball (0 : ℝ) 1 :=
      Set.ext_iff.mp hBφ ⟨A x, x, rfl⟩
    rw [hφ x, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    exact h
  let U₀ : Set E := {x | |g x| < 1}
  have hU₀ : IsOpen U₀ := isOpen_lt (continuous_abs.comp g.continuous) continuous_const
  let U : Set H.subgroup := e '' U₀
  have hU : IsOpen U := e.isOpenMap _ hU₀
  have hopen := soleckiStage_vaughtOpen H a U B hU hB
  let W : Set (model A hA a).Carrier :=
    incl A hA a ⁻¹' (VaughtTransforms.delta U B : Set (Multiplicative F))
  have hW : W ∈ 𝓝 (0 : (model A hA a).Carrier) := by
    refine (show IsOpen W from hopen).mem_nhds ?_
    change ¬IsMeagre {h : H.subgroup | h ∈ U ∧ h • (1 : Multiplicative F) ∈ B}
    have hset : {h : H.subgroup | h ∈ U ∧ h • (1 : Multiplicative F) ∈ B} = U := by
      ext h
      refine ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, ?_⟩⟩
      obtain ⟨x, hx, rfl⟩ := hh
      have h1 := he x.toAdd
      change ((e x : H.subgroup) : Multiplicative F) * 1 ∈ B
      rw [mul_one, show ((e x : H.subgroup) : Multiplicative F) = _ from h1]
      exact (hmemB x.toAdd).mpr hx
    rw [hset]
    have h0 : (0 : E) ∈ U₀ := by
      change |g 0| < 1
      rw [map_zero, abs_zero]
      exact one_pos
    exact not_isMeagre_of_isOpen hU ⟨_, Multiplicative.ofAdd (0 : E), h0, rfl⟩
  refine exists_functional_of_bounded_on_nhds (model A hA a) (toModel A hA a).toLinearMap
    (toModel_injective A hA a) g.toLinearMap hW (M := 2) fun x hx ↦ ?_
  have hx' : ¬IsMeagre {h : H.subgroup | h ∈ U ∧ h • Multiplicative.ofAdd (A x) ∈ B} := hx
  obtain ⟨h, ⟨y, hy, rfl⟩, hyB⟩ : {h : H.subgroup | h ∈ U ∧
      h • Multiplicative.ofAdd (A x) ∈ B}.Nonempty := by
    by_contra hne
    exact hx' (not_nonempty_iff_eq_empty.mp hne ▸ IsMeagre.empty)
  let y' : E := y.toAdd
  have hsum : Multiplicative.ofAdd (A (y' + x)) ∈ B := by
    change ((e y : H.subgroup) : Multiplicative F) * Multiplicative.ofAdd (A x) ∈ B at hyB
    rwa [show ((e y : H.subgroup) : Multiplicative F) = _ from he y', ← ofAdd_add,
      ← map_add] at hyB
  have h1 := (hmemB _).mp hsum
  have h2 : |g y'| < 1 := hy
  rw [map_add] at h1
  change |g x| ≤ 2
  rw [abs_lt] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end SoleckiTower

/-- **Saint-Raymond's classification of Borel linear forms**, on the range of an injective
operator with a separable Banach domain. -/
theorem saintRaymondCorollary42_proof {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
    [SeparableSpace F] (A : E →L[ℝ] F) (hA : Function.Injective A) :
    SaintRaymondCorollary42RangeStatement A hA := by
  have : BanachTree.FrechetSpace E := realBanachFrechet E
  have : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  have : PolishSpace (Multiplicative F) := polishSpace_of_separableFrechet F
  intro φ hφ a
  have hdual : ModelTransposeRange (SoleckiTower.model A hA a) (SoleckiTower.toModel A hA a) =
      transfinite (adjointImage A) a := by
    rw [SoleckiTower.transposeRange_eq_transfinite, SoleckiTower.transposeRange_zero]
  rw [sourceLinearClassHierarchy_iff_adjointDerivedPullback_general A a φ, ← hdual]
  constructor
  · rintro ⟨g, hg, ψ, hψ⟩ U hU
    obtain ⟨B, hB, hBU⟩ :=
      (soleckiStage_openTrace_and_cumulative (PolishSubgroup.operatorRange A hA) a).1
        (ψ ⁻¹' U) (hU.preimage ψ.continuous)
    have hpre := (show IsSigma F (1 + a.val) B from hB).preimage
      (continuous_subtype_val : Continuous fun y : LinearMap.range A.toLinearMap ↦ (y : F))
    convert hpre using 1
    ext ⟨_, x, rfl⟩
    have h1 : φ ⟨A x, x, rfl⟩ = ψ (SoleckiTower.toModel A hA a x) :=
      (DFunLike.congr_fun hg x).symm.trans (hψ x).symm
    have h2 : SoleckiTower.toModel A hA a x ∈ ψ ⁻¹' U ↔ A x ∈ B :=
      (Set.ext_iff.mp hBU (SoleckiTower.toModel A hA a x)).symm
    change φ ⟨A x, x, rfl⟩ ∈ U ↔ A x ∈ B
    rw [h1]
    exact h2
  · intro hclass
    let g₀ : E →ₗ[ℝ] ℝ := φ.comp A.rangeRestrict.toLinearMap
    have hcont : Continuous g₀ := by
      let : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      let : MeasurableSpace (LinearMap.range A.toLinearMap) := borel _
      have : BorelSpace (LinearMap.range A.toLinearMap) := ⟨rfl⟩
      have hmeas : Measurable g₀ := hφ.comp A.rangeRestrict.continuous.measurable
      have : PolishSpace (Multiplicative E) := polishSpace_of_separableFrechet E
      have hbaire : BaireMeasurableMap g₀ := baireMeasurableMap_of_measurable hmeas
      exact Literature.kechrisAutomaticContinuity (Multiplicative E) (Multiplicative ℝ)
        g₀.toAddMonoidHom.toMultiplicative hbaire
    let g : StrongDual ℝ E := ⟨g₀, hcont⟩
    exact ⟨g, rfl, SoleckiTower.mem_transposeRange_of_baireClass A hA a g φ (fun _ ↦ rfl) hclass⟩

end Papers.ComplexityPolishSubgroups20261115

#print axioms Papers.ComplexityPolishSubgroups20261115.saintRaymondCorollary42_proof
