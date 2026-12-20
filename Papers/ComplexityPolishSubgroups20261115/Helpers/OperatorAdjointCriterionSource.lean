module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRangeInverseCriterion
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy CanonicalModels WeakStarDerivative

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [TopologicalSpace.SeparableSpace F]

/-- The operator-range instance of Saint-Raymond (1976), Corollary 42, p. 241.
The scalar linear form is Borel for the inherited topology on the range. The
linear classes use successive sequential closure and union at limit stages. -/
def SaintRaymondCorollary42RangeStatement (A : E →L[ℝ] F)
    (_ : Function.Injective A) : Prop :=
  ∀ (φ : LinearMap.range A.toLinearMap →ₗ[ℝ] ℝ),
    @Measurable _ ℝ (borel (LinearMap.range A.toLinearMap)) inferInstance φ →
    ∀ a : CountableOrdinal,
      φ ∈ sourceLinearClassHierarchy A.rangeRestrict a ↔ SourceBaireClassLE φ a

/-- The bounded inverse puts every continuous source functional in the corresponding
weak-star derived space, using the exact scalar classification as an explicit premise. -/
theorem adjointDerived_eq_univ_of_inverse_of_saintRaymondCorollary42
    (A : E →L[ℝ] F) (hA : Function.Injective A) (a : CountableOrdinal)
    (hSource : SaintRaymondCorollary42RangeStatement A hA)
    (hInv : InverseBorelClassLE (modelRangeInverse (A : E → F)) a) :
    transfinite (adjointImage A) a = univ := by
  have : PolynormableSpace ℝ F := LocallyConvexSpace.toPolynormableSpace
  let e : E ≃ₗ[ℝ] LinearMap.range A.toLinearMap := LinearEquiv.ofInjective A.toLinearMap hA
  have heInv (y : LinearMap.range A.toLinearMap) :
      e.symm y = modelRangeInverse (A : E → F) ⟨y.val, y.property⟩ := by
    apply hA
    exact (congrArg Subtype.val (e.apply_symm_apply y)).trans
      (modelRangeInverse_apply_spec (A : E → F) ⟨y.val, y.property⟩).symm
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  have hInvMeas : Measurable (modelRangeInverse (A : E → F)) :=
    (A.continuous.measurableEmbedding hA).measurable_rangeSplitting
  have hInvOpen := (CanonicalModels.sourceBaireClassLE_range_iff_inverseBorelClassLE (A : E → F)
    (modelRangeInverse (A : E → F)) a).2 hInv
  apply eq_univ_of_forall
  intro ψ
  let φ : LinearMap.range A.toLinearMap →ₗ[ℝ] ℝ :=
    (WeakDual.toStrongDual ψ).toLinearMap.comp e.symm.toLinearMap
  have hφ (y : LinearMap.range A.toLinearMap) :
      φ y = WeakDual.toStrongDual ψ (modelRangeInverse (A : E → F) ⟨y.val, y.property⟩) := by
    exact congrArg (WeakDual.toStrongDual ψ) (heInv y)
  have hMeas : @Measurable _ ℝ (borel (LinearMap.range A.toLinearMap)) inferInstance φ := by
    letI : MeasurableSpace (LinearMap.range A.toLinearMap) := borel _
    letI : BorelSpace (LinearMap.range A.toLinearMap) := ⟨rfl⟩
    let i : LinearMap.range A.toLinearMap → Set.range (A : E → F) := fun y ↦ ⟨y.val, y.property⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have hr : BorelSpace (Set.range (A : E → F)) := Subtype.borelSpace _
    have hComp : (φ : LinearMap.range A.toLinearMap → ℝ) =
        WeakDual.toStrongDual ψ ∘ modelRangeInverse (A : E → F) ∘ i := funext hφ
    rw [hComp]
    exact (WeakDual.toStrongDual ψ).continuous.measurable.comp (hInvMeas.comp hi.measurable)
  have hBaire : SourceBaireClassLE φ a := by
    intro U hU
    have hPre : φ ⁻¹' U = modelRangeInverse (A : E → F) ⁻¹' ((WeakDual.toStrongDual ψ) ⁻¹' U) := by
      ext y
      change φ y ∈ U ↔ WeakDual.toStrongDual ψ (modelRangeInverse (A : E → F) ⟨y.val, y.property⟩) ∈ U
      rw [hφ]
    rw [hPre]
    exact hInvOpen _ (hU.preimage (WeakDual.toStrongDual ψ).continuous)
  have hLinear := (hSource φ hMeas a).mpr hBaire
  obtain ⟨g, hEq, hg⟩ := (sourceLinearClassHierarchy_iff_adjointDerivedPullback_general A a φ).mp hLinear
  have hgψ : g = WeakDual.toStrongDual ψ := by
    ext x
    exact (DFunLike.congr_fun hEq x).trans
      (congrArg (WeakDual.toStrongDual ψ) (e.symm_apply_apply x))
  simpa only [hgψ, WeakDual.toWeakDual_toStrongDual] using hg

end Papers.ComplexityPolishSubgroups20261115
