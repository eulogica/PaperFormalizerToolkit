module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorLemmas

@[expose] public section

open Papers.ComplexityPolishSubgroups20261115
open Papers.ComplexityPolishSubgroups20261115.CanonicalModels
open Papers.ComplexityPolishSubgroups20261115.CompletionUniqueness

namespace Papers.ComplexityPolishSubgroups20261115.Cor125SuccessorBidual

universe u

section ModelDualPullback

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull a continuous functional on a bundled Fréchet model back to the Banach domain. -/
noncomputable def modelDualPullback (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) :
    ModelStrongDual X →ₗ[ℝ] StrongDual ℝ E := by
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  exact {
    toFun := fun ψ => ψ.comp r
    map_add' := by
      intro ψ χ
      ext x
      rfl
    map_smul' := by
      intro a ψ
      ext x
      rfl
  }

/-- The linear subspace of the Banach dual obtained by transposing the model map. -/
noncomputable def modelAdjointRange (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) : Submodule ℝ (StrongDual ℝ E) :=
  LinearMap.range (modelDualPullback X r)

/-- Weakification of the transpose range is exactly the model's transpose range. -/
theorem pMWeakSubspace_modelAdjointRange (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) :
    pMWeakSubspace (modelAdjointRange X r) = ModelTransposeRange X r := by
  ext φ
  constructor
  · intro hφ
    change WeakDual.toStrongDual φ ∈ LinearMap.range (modelDualPullback X r) at hφ
    obtain ⟨ψ, hψ⟩ := hφ
    refine ⟨ψ, ?_⟩
    intro x
    have hx := congrArg (fun f : StrongDual ℝ E => f x) hψ
    exact hx
  · rintro ⟨ψ, hψ⟩
    change WeakDual.toStrongDual φ ∈ LinearMap.range (modelDualPullback X r)
    refine ⟨ψ, ?_⟩
    ext x
    exact hψ x

end ModelDualPullback

section PresentationAdjoint

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strong-dual adjoint range of a Banach presentation is the weakification of the
corresponding model transpose range. -/
theorem modelBanachPresentation_weakAdjointRange
    (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X)
    (B : ModelBanachPresentation X) : by
      letI : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
      letI : NormedSpace ℝ B.Carrier := B.instNormedSpace
      letI : CompleteSpace B.Carrier := B.instCompleteSpace
      letI : MetricSpace B.Carrier := B.instNormedAddCommGroup.toMetricSpace
      letI : AddCommGroup X.Carrier := X.instAddCommGroup
      letI : Module ℝ X.Carrier := X.instModule
      letI : UniformSpace X.Carrier := X.instUniformSpace
      letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
      letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
      exact Set.range (fun ψ : StrongDual ℝ B.Carrier =>
        StrongDual.toWeakDual
          (CompletionUniqueness.adjoint
            (B.linearEquiv.toContinuousLinearMap.comp r) ψ)) =
        ModelTransposeRange X r := by
  letI : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
  letI : NormedSpace ℝ B.Carrier := B.instNormedSpace
  letI : CompleteSpace B.Carrier := B.instCompleteSpace
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ.comp B.linearEquiv.toContinuousLinearMap, ?_⟩
    intro x
    simp [CompletionUniqueness.adjoint, CompletionUniqueness.adjoint_apply]
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp B.linearEquiv.symm.toContinuousLinearMap, ?_⟩
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext x
    simp [CompletionUniqueness.adjoint, CompletionUniqueness.adjoint_apply, hψ x]

end PresentationAdjoint

/-- A continuous linear equivalence induces one on strong duals by precomposition. -/
noncomputable def strongDualEquiv {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) : StrongDual ℝ Y ≃L[ℝ] StrongDual ℝ X where
  toFun := CompletionUniqueness.adjoint e.toContinuousLinearMap
  invFun := CompletionUniqueness.adjoint e.symm.toContinuousLinearMap
  map_add' := by
    intro f g
    ext x
    rfl
  map_smul' := by
    intro c f
    ext x
    rfl
  left_inv := by
    intro f
    ext y
    simp [CompletionUniqueness.adjoint_apply]
  right_inv := by
    intro f
    ext x
    simp [CompletionUniqueness.adjoint_apply]
  continuous_toFun := (CompletionUniqueness.adjoint e.toContinuousLinearMap).continuous
  continuous_invFun := (CompletionUniqueness.adjoint e.symm.toContinuousLinearMap).continuous

section Totality

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Injectivity of the dense model map makes its continuous-dual pullback total. -/
theorem modelAdjointRange_total (X : SeparableFrechetSpace.{u})
    (r : DomainToModelCLM (E := E) X) (hr : Function.Injective r) :
    MTotal (modelAdjointRange X r) := by
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  letI : TopologicalSpace.SeparableSpace X.Carrier := X.instSeparableSpace
  letI : TopologicalSpace.MetrizableSpace X.Carrier := by
    change @TopologicalSpace.MetrizableSpace X.Carrier X.instTopologicalSpace
    rw [X.topology_eq_uniform]
    exact X.instFrechetSpace.toMetrizableSpace
  letI : ContinuousSMul ℝ X.Carrier := by
    change @ContinuousSMul ℝ X.Carrier _ _ X.instTopologicalSpace
    rw [X.topology_eq_uniform]
    exact X.instFrechetSpace.toContinuousSMul
  letI : LocallyConvexSpace ℝ X.Carrier := by
    change @LocallyConvexSpace ℝ X.Carrier _ _ _ _ X.instTopologicalSpace
    rw [X.topology_eq_uniform]
    exact X.instFrechetSpace.toLocallyConvexSpace
  letI : IsTopologicalAddGroup X.Carrier := by
    change @IsTopologicalAddGroup X.Carrier X.instTopologicalSpace _
    rw [X.topology_eq_uniform]
    exact @IsRightUniformAddGroup.toIsTopologicalAddGroup X.Carrier
      X.instUniformSpace X.instAddCommGroup.toAddGroup (by infer_instance)
  letI : T2Space X.Carrier := by infer_instance
  letI : T1Space X.Carrier := by infer_instance
  intro x hx
  have hrx : r x = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro ψ
    have h := hx ⟨modelDualPullback X r ψ, ⟨ψ, rfl⟩⟩
    change ψ (r x) = 0 at h
    exact h
  exact hr (by simpa using hrx)

end Totality

/-- Bidual separability is invariant under a continuous linear equivalence of Banach spaces. -/
theorem bidual_separable_of_equiv {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y)
    (hY : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y))) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) := by
  let d : StrongDual ℝ Y ≃L[ℝ] StrongDual ℝ X := strongDualEquiv e
  let d₂ : StrongDual ℝ (StrongDual ℝ Y) ≃L[ℝ]
      StrongDual ℝ (StrongDual ℝ X) := strongDualEquiv d.symm
  letI := hY
  exact d₂.surjective.denseRange.separableSpace d₂.continuous

/-- The Banach presentation carries a separable bidual, with its recorded norm topology. -/
def ModelBanachPresentation.HasSeparableBidual {X : SeparableFrechetSpace.{u}}
    (B : ModelBanachPresentation X) : Prop := by
  letI : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
  letI : NormedSpace ℝ B.Carrier := B.instNormedSpace
  letI : CompleteSpace B.Carrier := B.instCompleteSpace
  exact TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ B.Carrier))

theorem ModelBanachPresentation.separableBidual_iff
    {X : SeparableFrechetSpace.{u}}
    (B₁ B₂ : ModelBanachPresentation X) :
    ModelBanachPresentation.HasSeparableBidual B₁ ↔
      ModelBanachPresentation.HasSeparableBidual B₂ := by
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  letI : NormedAddCommGroup B₁.Carrier := B₁.instNormedAddCommGroup
  letI : NormedSpace ℝ B₁.Carrier := B₁.instNormedSpace
  letI : CompleteSpace B₁.Carrier := B₁.instCompleteSpace
  letI : NormedAddCommGroup B₂.Carrier := B₂.instNormedAddCommGroup
  letI : NormedSpace ℝ B₂.Carrier := B₂.instNormedSpace
  letI : CompleteSpace B₂.Carrier := B₂.instCompleteSpace
  let e : B₁.Carrier ≃L[ℝ] B₂.Carrier :=
    B₁.linearEquiv.symm.trans B₂.linearEquiv
  constructor
  · intro h₁
    change TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ B₁.Carrier)) at h₁
    exact bidual_separable_of_equiv e.symm h₁
  · intro h₂
    change TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ B₂.Carrier)) at h₂
    exact bidual_separable_of_equiv e h₂

noncomputable section Corollary

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [BanachTree.FrechetSpace F] [TopologicalSpace.SeparableSpace F]

attribute [local instance] pMDomainAddCommGroup pMDomainModule
  pMDomainNormedAddCommGroup pMDomainNormedSpace instMPerpClosed

local instance operatorRangeMetrizableSpace (A : E →L[ℝ] F) :
    TopologicalSpace.MetrizableSpace (LinearMap.range A.toLinearMap) :=
  TopologicalSpace.MetrizableSpace.subtype (LinearMap.range A.toLinearMap : Set F)

local instance corDualAdd : NormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance corDualSpace : NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance corDoubleDualAdd :
    NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := StrongDual ℝ E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance corDoubleDualSpace :
    NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
  ContinuousLinearMap.toNormedSpace (E := StrongDual ℝ E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance corTripleDualAdd :
    NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (E := StrongDual ℝ (StrongDual ℝ E)) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance corTripleDualSpace :
    NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))) :=
  ContinuousLinearMap.toNormedSpace
    (E := StrongDual ℝ (StrongDual ℝ E)) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance corQuadDualAdd :
    NormedAddCommGroup
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E)))) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (E := StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance corQuadDualSpace :
    NormedSpace ℝ
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E)))) :=
  ContinuousLinearMap.toNormedSpace
    (E := StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

section Conditional

variable [BanachTree.FrechetSpace E] [PolynormableSpace ℝ F]

/-- Conditional formalization of manuscript Corollary 12.5 for the exact operator `A` and
successor `ζ+1`. The only source input is one jointly specified Saint-Raymond tower for
`A : E → range A`; Theorem 38 supplies its successor Banach presentation. The proof constructs
the predecessor subspace as the transpose range of `rζ`, applies Lemma 12.3 to that total
subspace, identifies its first derived set with the successor transpose range, and applies
Lemma 12.4 to the source Banach presentation. -/
theorem cor125_successor_bidual_separable
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (P : OperatorSaintRaymondPackage A hA)
    (ζ : CountableOrdinal)
    (hE4 : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))))) :
    ∃ B : ModelBanachPresentation (P.model31.N (CountableOrdinal.succ ζ)),
      ModelBanachPresentation.HasSeparableBidual B := by
  classical
  let ξ : CountableOrdinal := CountableOrdinal.succ ζ
  let X := P.model31.N ζ
  let r : DomainToModelCLM (E := E) X := P.model31.r ζ
  letI : AddCommGroup X.Carrier := X.instAddCommGroup
  letI : Module ℝ X.Carrier := X.instModule
  letI : UniformSpace X.Carrier := X.instUniformSpace
  letI : TopologicalSpace X.Carrier := X.instTopologicalSpace
  letI : BanachTree.FrechetSpace X.Carrier := X.instFrechetSpace
  letI : TopologicalSpace.SeparableSpace X.Carrier := X.instSeparableSpace
  let Mζ : Submodule ℝ (StrongDual ℝ E) := modelAdjointRange X r
  have hMζ : MTotal Mζ := modelAdjointRange_total X r (P.model31.r_injective ζ)
  letI : Fact (MTotal Mζ) := ⟨hMζ⟩
  have hquot := add_lem_quotient Mζ hMζ
  have hMstage : pMWeakSubspace Mζ =
      WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ζ := by
    calc
      pMWeakSubspace Mζ = ModelTransposeRange X r :=
        pMWeakSubspace_modelAdjointRange X r
      _ = WeakStarDerivative.transfinite (E := E)
          (WeakStarDerivative.adjointImage A) ζ :=
        operatorModelTransposeRange_eq_adjointDerived A hA P ζ
  have hfirstStage :
      WeakStarDerivative.first (E := E)
          (WeakStarDerivative.transfinite (E := E)
            (WeakStarDerivative.adjointImage A) ζ) =
        WeakStarDerivative.transfinite (E := E)
          (WeakStarDerivative.adjointImage A) ξ := by
    simpa [ξ] using
      (WeakStarDerivative.transfinite_succ_eq_first
        (WeakStarDerivative.adjointImage A) ζ).symm
  have hweak₁ : Set.range (fun ψ : StrongDual ℝ
        (UniformSpace.Completion (PMDomain E Mζ)) =>
        StrongDual.toWeakDual (CompletionUniqueness.adjoint (jM Mζ) ψ)) =
      WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ξ := by
    calc
      _ = Set.range (jMstar Mζ) := by
        ext φ
        constructor
        · rintro ⟨ψ, rfl⟩
          exact ⟨ψ, rfl⟩
        · rintro ⟨ψ, rfl⟩
          exact ⟨ψ, rfl⟩
      _ = WeakStarDerivative.first (E := E) (pMWeakSubspace Mζ) :=
        hquot.2.2.1
      _ = WeakStarDerivative.transfinite (E := E)
          (WeakStarDerivative.adjointImage A) ξ := by
        rw [hMstage]
        exact hfirstStage
  let B : ModelBanachPresentation (P.model31.N ξ) :=
    Classical.choice (operatorModel_successor_banach A hA P ζ)
  letI : NormedAddCommGroup B.Carrier := B.instNormedAddCommGroup
  letI : NormedSpace ℝ B.Carrier := B.instNormedSpace
  letI : CompleteSpace B.Carrier := B.instCompleteSpace
  letI : MetricSpace B.Carrier := B.instNormedAddCommGroup.toMetricSpace
  let rξ : DomainToModelCLM (E := E) (P.model31.N ξ) := P.model31.r ξ
  letI : AddCommGroup (P.model31.N ξ).Carrier := (P.model31.N ξ).instAddCommGroup
  letI : Module ℝ (P.model31.N ξ).Carrier := (P.model31.N ξ).instModule
  letI : UniformSpace (P.model31.N ξ).Carrier := (P.model31.N ξ).instUniformSpace
  letI : TopologicalSpace (P.model31.N ξ).Carrier := (P.model31.N ξ).instTopologicalSpace
  letI : BanachTree.FrechetSpace (P.model31.N ξ).Carrier :=
    (P.model31.N ξ).instFrechetSpace
  letI : TopologicalSpace.SeparableSpace (P.model31.N ξ).Carrier :=
    (P.model31.N ξ).instSeparableSpace
  let j₂ : E →L[ℝ] B.Carrier :=
    B.linearEquiv.toContinuousLinearMap.comp rξ
  have hweak₂ : Set.range (fun ψ : StrongDual ℝ B.Carrier =>
      StrongDual.toWeakDual (CompletionUniqueness.adjoint j₂ ψ)) =
      WeakStarDerivative.transfinite (E := E)
        (WeakStarDerivative.adjointImage A) ξ := by
    calc
      _ = ModelTransposeRange (P.model31.N ξ) rξ :=
        modelBanachPresentation_weakAdjointRange (P.model31.N ξ) rξ B
      _ = WeakStarDerivative.transfinite (E := E)
          (WeakStarDerivative.adjointImage A) ξ :=
        operatorModelTransposeRange_eq_adjointDerived A hA P ξ
  let j₁ : E →L[ℝ] UniformSpace.Completion (PMDomain E Mζ) := jM Mζ
  have hadj : Set.range (CompletionUniqueness.adjoint j₂) =
      Set.range (CompletionUniqueness.adjoint j₁) := by
    apply Set.ext
    intro f
    constructor
    · rintro ⟨ψ, rfl⟩
      have hm : StrongDual.toWeakDual
          (CompletionUniqueness.adjoint j₂ ψ) ∈
          Set.range (fun θ : StrongDual ℝ
            (UniformSpace.Completion (PMDomain E Mζ)) =>
            StrongDual.toWeakDual (CompletionUniqueness.adjoint j₁ θ)) := by
        have h₂ : StrongDual.toWeakDual
            (CompletionUniqueness.adjoint j₂ ψ) ∈
            Set.range (fun ψ : StrongDual ℝ B.Carrier =>
              StrongDual.toWeakDual (CompletionUniqueness.adjoint j₂ ψ)) :=
          ⟨ψ, rfl⟩
        exact hweak₁.symm.subset (hweak₂.subset h₂)
      obtain ⟨θ, hθ⟩ := hm
      refine ⟨θ, ?_⟩
      have h := congrArg WeakDual.toStrongDual hθ
      simpa using h
    · rintro ⟨θ, rfl⟩
      have hm : StrongDual.toWeakDual
          (CompletionUniqueness.adjoint j₁ θ) ∈
          Set.range (fun ψ : StrongDual ℝ B.Carrier =>
            StrongDual.toWeakDual (CompletionUniqueness.adjoint j₂ ψ)) := by
        have h₁ : StrongDual.toWeakDual
            (CompletionUniqueness.adjoint j₁ θ) ∈
            Set.range (fun θ : StrongDual ℝ
              (UniformSpace.Completion (PMDomain E Mζ)) =>
              StrongDual.toWeakDual (CompletionUniqueness.adjoint j₁ θ)) :=
          ⟨θ, rfl⟩
        exact hweak₂.symm.subset (hweak₁.subset h₁)
      obtain ⟨ψ, hψ⟩ := hm
      refine ⟨ψ, ?_⟩
      have h := congrArg WeakDual.toStrongDual hψ
      simpa using h
  have h₂inj : Function.Injective j₂ :=
    B.linearEquiv.injective.comp (P.model31.r_injective ξ)
  have h₂dense : DenseRange j₂ := by
    change DenseRange (B.linearEquiv.toContinuousLinearMap ∘ rξ)
    exact DenseRange.comp B.linearEquiv.surjective.denseRange
      (P.model31.r_dense ξ) B.linearEquiv.continuous
  obtain ⟨_, ⟨e, _⟩⟩ :=
    add_lem_uniqueness j₁ j₂ hquot.1.1 h₂inj hquot.1.2 h₂dense hadj.symm
  have hPM2 := hquot.2.2.2 hE4
  refine ⟨B, ?_⟩
  change TopologicalSpace.SeparableSpace
    (StrongDual ℝ (StrongDual ℝ B.Carrier))
  exact bidual_separable_of_equiv e hPM2

/-- The conditional argument applies to every compatible Banach presentation of the successor
model, not only the presentation chosen from Theorem 38. -/
theorem cor125_successor_bidual_separable_every_presentation
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (P : OperatorSaintRaymondPackage A hA)
    (ζ : CountableOrdinal)
    (hE4 : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E)))))
    (B : ModelBanachPresentation (P.model31.N (CountableOrdinal.succ ζ))) :
    ModelBanachPresentation.HasSeparableBidual B := by
  obtain ⟨B₀, hB₀⟩ := cor125_successor_bidual_separable A hA P ζ hE4
  exact (ModelBanachPresentation.separableBidual_iff B₀ B).mp hB₀

end Conditional

section CanonicalCorollary

local instance canonicalDomainFrechet : BanachTree.FrechetSpace E := realBanachFrechet E
local instance canonicalCodomainPolynormable : PolynormableSpace ℝ F :=
  LocallyConvexSpace.toPolynormableSpace

/-- Existential form of Corollary 12.5 for the canonical successor model. The source package
supplies a Banach presentation by Theorem 38, and the preceding theorem proves it has separable
bidual. -/
-- @node: thm:add-cor-successor-bidual
theorem add_cor_successor_bidual
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (ζ : CountableOrdinal)
    (hE4 : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E))))):
    ∃ B : ModelBanachPresentation
      ((CanonicalModels.canonicalModel A hA).model31.N (CountableOrdinal.succ ζ)),
      ModelBanachPresentation.HasSeparableBidual B := by
  let P : OperatorSaintRaymondPackage A hA := CanonicalModels.canonicalModel A hA
  obtain ⟨B⟩ := operatorModel_successor_banach A hA P ζ
  exact ⟨B, cor125_successor_bidual_separable_every_presentation A hA P ζ hE4 B⟩

/-- Corollary 12.5 for every compatible Banach presentation of the canonical successor model.
This wrapper uses the registered Saint-Raymond construction through `canonicalModel`. -/
theorem cor125_successor_bidual_separable_canonicalModel
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (ζ : CountableOrdinal)
    (hE4 : TopologicalSpace.SeparableSpace
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ E)))))
    (B : ModelBanachPresentation
      ((CanonicalModels.canonicalModel A hA).model31.N (CountableOrdinal.succ ζ))) :
    ModelBanachPresentation.HasSeparableBidual B := by
  exact cor125_successor_bidual_separable_every_presentation A hA
    (CanonicalModels.canonicalModel A hA) ζ hE4 B

end CanonicalCorollary
end Corollary

end Papers.ComplexityPolishSubgroups20261115.Cor125SuccessorBidual
