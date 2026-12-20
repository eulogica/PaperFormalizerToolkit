module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFixedCarrierOrbitHom
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseErgodicConullRestriction
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimension

/-!
# Natural averaging on countably many dimension strata

The dimension is an invariant countable label. Restrict the action and
probability measure to a conull dimension fiber, apply the fixed-carrier
theorem there, and transport its almost-everywhere conclusion back.
-/

@[expose] public section

universe u v w t

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimension

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]
variable {ι : Type t} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Encodable ι] [Nonempty ι]

/-- An invariant dimension fiber as a subtype with the restricted action. -/
def collapseDimensionSubMulAction (dimension : X → ι)
    (hInvariant : ∀ (g : Γ) (x : X), dimension (g • x) = dimension x) (d : ι) :
    SubMulAction Γ X where
  carrier := dimensionFiber d dimension
  smul_mem' g {x} hx := by
    change dimension (g • x) = d
    exact (hInvariant g x).trans hx

variable {D : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
variable {H : ι → Type u} [∀ d, NormedAddCommGroup (H d)]
  [∀ d, InnerProductSpace ℂ (H d)] [∀ d, CompleteSpace (H d)]
  [∀ d, SecondCountableTopology (H d)]

/-- For irreducible representation fields on a countable family of
Hilbert carriers, natural averaging implies essential equivalence on
one dimension stratum. The final statement is almost everywhere for
the original probability measure. -/
theorem ae_equivalent_of_natural_averaging
    (dimension : X → ι) (hDimension : Measurable dimension)
    (hInvariant : ∀ (g : Γ) (x : X), dimension (g • x) = dimension x)
    (π : ∀ d, collapseDimensionSubMulAction dimension hInvariant d →
      D →⋆ₙₐ[ℂ] BoundedOperator (H d))
    (hIrred : ∀ d x, (fixedCollapseRepresentation (π d x)).IsIrreducible)
    (hBorel : ∀ d a v, @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (H d)
      inferInstance (borel (H d)) (fun x => π d x a v))
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (hAction : Measurable (fun z : Γ × X => z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (hOrbit : ∀ d (g : Γ) (x : collapseDimensionSubMulAction dimension hInvariant d),
      ∃ U : H d ≃ₗᵢ[ℂ] H d, ∀ a v, U (π d x a v) = π d (g • x) a (U v))
    (e : ∀ d, H d) (he : ∀ d, ‖e d‖ = 1)
    (avg : ∀ d, ℕ → collapseDimensionSubMulAction dimension hInvariant d →
      (Schatten1 (H d) →L[ℂ] Schatten1 (H d)))
    (hAvgBorel : ∀ d n,
      @Measurable (collapseDimensionSubMulAction dimension hInvariant d) (Schatten1 (H d))
        inferInstance (borel (Schatten1 (H d)))
        (fun x => avg d n x (collapseRankOneDensity (e d))))
    (hPositive : ∀ d n x,
      0 ≤ (traceData (H d)).toOperator (avg d n x (collapseRankOneDensity (e d))))
    (hTrace : ∀ d n x, (traceData (H d)).trace (avg d n x (collapseRankOneDensity (e d))) =
      (traceData (H d)).trace (collapseRankOneDensity (e d)))
    (hNatural : ∀ d (g : Γ) n (x : collapseDimensionSubMulAction dimension hInvariant d)
      (U : H d ≃ₗᵢ[ℂ] H d), (∀ a, π d (g • x) a = U.conjStarAlgEquiv (π d x a)) →
      avg d n (g • x) (collapseConjugateDensity (collapseRankOneDensity (e d)) U) =
        collapseConjugateDensity (avg d n x (collapseRankOneDensity (e d))) U)
    (hMix : ∀ d x v w, ‖v‖ = 1 → ‖w‖ = 1 →
      Tendsto (fun n => ‖avg d n x (collapseRankOneDensity v - collapseRankOneDensity w)‖)
        atTop (𝓝 0)) :
    ∃ d, ∃ x₀ : collapseDimensionSubMulAction dimension hInvariant d,
      ∀ᵐ x ∂μ, ∃ hx : dimension x = d, ∃ W : H d ≃ₗᵢ[ℂ] H d,
        ∀ (a : D) (v : H d), W (π d ⟨x, hx⟩ a v) = π d x₀ a (W v) := by
  classical
  obtain ⟨d, hD, _, hDconull⟩ :=
    exists_invariant_conull_dimension_fiber (μ := μ) dimension hDimension hInvariant
  let C := collapseDimensionSubMulAction dimension hInvariant d
  have hC : MeasurableSet (C : Set X) := hD
  have hConull : ∀ᵐ x ∂μ, x ∈ (C : Set X) := hDconull
  let ν := μ.comap (Subtype.val : C → X)
  letI : StandardBorelSpace C := hC.standardBorel
  have hCo : MeasurePreserving (Subtype.val : C → X) ν μ :=
    collapse_subMulAction_measurePreserving_val C hC hConull
  letI : IsProbabilityMeasure ν := collapse_subMulAction_isProbabilityMeasure C hC hConull
  have hActionC : Measurable (fun z : Γ × C => z.1 • z.2) :=
    (hAction.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk
  have hPreservingC (g : Γ) : MeasurePreserving (fun x : C => g • x) ν ν :=
    collapse_subMulAction_measurePreserving_smul C hC hConull g (hPreserving g)
  letI : ErgodicSMul Γ C ν := collapse_subMulAction_ergodicSMul C hC hConull
  obtain ⟨x₀, hx₀⟩ := ae_equivalent_of_fixedCarrier_orbit_hom (μ := ν) (π d)
    (hIrred d) (hBorel d) hT hActionC hPreservingC (hOrbit d) (e d) (he d)
    (avg d) (hAvgBorel d) (hPositive d) (hTrace d) (hNatural d) (hMix d)
  let p : X → Prop := fun x =>
    ∃ hx : dimension x = d, ∃ W : H d ≃ₗᵢ[ℂ] H d,
      ∀ (a : D) (v : H d), W (π d ⟨x, hx⟩ a v) = π d x₀ a (W v)
  refine ⟨d, x₀, ?_⟩
  change ∀ᵐ x ∂μ, p x
  have hEmb : MeasurableEmbedding (Subtype.val : C → X) :=
    MeasurableEmbedding.subtype_coe hC
  have hp : ∀ᵐ x : C ∂ν, p (Subtype.val x) := by
    filter_upwards [hx₀] with x hx
    exact ⟨show dimension (x : X) = d from x.property, hx⟩
  exact (congrArg (fun m : Measure X => ∀ᵐ x ∂m, p x) hCo.map_eq).mp
    ((hEmb.ae_map_iff (μ := ν) (p := p)).mpr hp)

end Papers.DixmierSpectra260926319v2.Certificate
