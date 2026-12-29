module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAveragingPureStateOrbit
public import Papers.DixmierSpectra260926319v2.Certificate.CollapsingMeasure
public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsCollapse

/-!
# The collapse theorem for codes of irreducible representations

Let D be a separable unital C*-algebra. A natural averaging of D assigns to each irreducible
representation π of D on one of the fixed Hilbert spaces a sequence of positive and trace-preserving
maps of the trace class. The maps depend on π in a Borel way, they commute with unitary
equivalences, and the images of any two rank-one densities approach each other in trace norm.

If D has a natural averaging, then every Borel map from an ergodic probability-preserving action of
a countable group with property (T) to the irreducible representations of D that sends orbits to
equivalence classes is essentially constant modulo equivalence. The same holds on every Borel set of
positive measure. If the probability has no atoms, the orbit relation on such a set is not Borel
reducible to the equivalence of irreducible representations of D.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2FixedDimensionRepresentationSpace
open CollapseS2IrreducibleRepresentationGDelta
open PositiveRestrictions

universe v w

noncomputable instance gnsPositiveDimensionModel_secondCountable (d : Option ℕ) :
    SecondCountableTopology (GNSModel (GNSPositiveDimensionIndex d)) := by
  have : Countable (GNSPositiveDimensionIndex d) := by
    cases d with
    | none => exact inferInstanceAs (Countable ℕ)
    | some n => exact inferInstanceAs (Countable (Fin (n + 1)))
  let _ := polishSpace_gnsModel (GNSPositiveDimensionIndex d)
  infer_instance

/-- **A natural averaging of D**: [bounded maps of the trace class, natural and Borel in the
irreducible representation of D, that send rank-one densities to positive operators of trace one and
bring them together](goal). -/
structure NaturalTraceAveraging (D : Type) [CStarAlgebra D] where
  /-- The n-th average in a representation on the fixed Hilbert space of dimension d. -/
  avg (d : Option ℕ) (n : ℕ) (π : GNSIrreducibleCode D d) :
    Schatten1 (GNSModel (GNSPositiveDimensionIndex d)) →L[ℂ]
      Schatten1 (GNSModel (GNSPositiveDimensionIndex d))
  /-- The averages of a rank-one density are Borel in the representation. -/
  measurable_avg (d : Option ℕ) (n : ℕ) {e : GNSModel (GNSPositiveDimensionIndex d)} : ‖e‖ = 1 →
    @Measurable (GNSIrreducibleCode D d) (Schatten1 (GNSModel (GNSPositiveDimensionIndex d))) _
      (borel _) fun π ↦ avg d n π (collapseRankOneDensity e)
  /-- The averages of a rank-one density are positive. -/
  nonneg (d : Option ℕ) (n : ℕ) (π : GNSIrreducibleCode D d)
    {e : GNSModel (GNSPositiveDimensionIndex d)} : ‖e‖ = 1 →
    0 ≤ (traceData _).toOperator (avg d n π (collapseRankOneDensity e))
  /-- The averages preserve the trace of a rank-one density. -/
  trace_avg (d : Option ℕ) (n : ℕ) (π : GNSIrreducibleCode D d)
    {e : GNSModel (GNSPositiveDimensionIndex d)} : ‖e‖ = 1 →
    (traceData _).trace (avg d n π (collapseRankOneDensity e)) =
      (traceData _).trace (collapseRankOneDensity e)
  /-- The averages of a rank-one density commute with unitary equivalences. -/
  natural (d : Option ℕ) (n : ℕ) (π ρ : GNSIrreducibleCode D d)
    (U : GNSModel (GNSPositiveDimensionIndex d) ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex d))
    {e : GNSModel (GNSPositiveDimensionIndex d)} : ‖e‖ = 1 →
    (∀ a, ρ.val a = U.conjStarAlgEquiv (π.val a)) →
      avg d n ρ (collapseConjugateDensity (collapseRankOneDensity e) U) =
        collapseConjugateDensity (avg d n π (collapseRankOneDensity e)) U
  /-- The averages of two rank-one densities approach each other. -/
  coalesce (d : Option ℕ) (π : GNSIrreducibleCode D d)
    (v z : GNSModel (GNSPositiveDimensionIndex d)) : ‖v‖ = 1 → ‖z‖ = 1 →
    Tendsto (fun n ↦ ‖avg d n π (collapseRankOneDensity v - collapseRankOneDensity z)‖) atTop (𝓝 0)

variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [StandardBorelSpace Γ]
variable {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]
variable {D : Type} [CStarAlgebra D] [SeparableSpace D]

set_option maxHeartbeats 1000000 in
-- the averaging hypotheses on every dimension stratum need more time to unify
/-- **The collapse theorem.** Let [D have a natural averaging](hyp:A), and let a [property
(T)](hyp:hT) group act ergodically and [preserve the probability](hyp:hPreserving). [A Borel
map](hyp:hF) to the irreducible representations of D that [sends orbits to equivalence
classes](hyp:hOrbit) [takes almost all its values in one class](goal). -/
theorem NaturalTraceAveraging.ae_equivalent (A : NaturalTraceAveraging D)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X ↦ z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ)
    (F : X → GNSIrreducibleCodeSum D) (hF : Measurable F)
    (hOrbit : ∀ (g : Γ) (x : X), GNSCodeUnitaryEquivalent (F x) (F (g • x))) :
    ∃ x₀, ∀ᵐ x ∂μ, GNSCodeUnitaryEquivalent (F x) (F x₀) := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let _ : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ by trivial⟩
  let dimension (x : X) : Option ℕ := (F x).1
  have hTag : Measurable fun p : GNSIrreducibleCodeSum D ↦ p.1 :=
    measurable_gnsIrreducibleCodeSum_of_fibers _ fun _ ↦ measurable_const
  have hDimension : Measurable dimension := hTag.comp hF
  have hInvariant (g : Γ) (x : X) : dimension (g • x) = dimension x :=
    (hOrbit g x).dimension_eq.symm
  -- On the set where the dimension is d the map takes its values in one summand.
  let Q (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      GNSIrreducibleCode D d := cast (congrArg (GNSIrreducibleCode D) x.property) (F x.val).2
  have hQ (d : Option ℕ) (x : collapseDimensionSubMulAction dimension hInvariant d) :
      F x.val = ⟨d, Q d x⟩ :=
    Sigma.ext x.property (cast_heq (congrArg (GNSIrreducibleCode D) x.property) _).symm
  have hQm (d : Option ℕ) : Measurable (Q d) := by
    intro s hs
    have h1 : MeasurableSet ((fun π : GNSIrreducibleCode D d ↦
        (⟨d, π⟩ : GNSIrreducibleCodeSum D)) '' s) := by
      refine MeasurableSpace.measurableSet_iInf.2 fun i ↦ ?_
      by_cases hi : i = d
      · subst hi
        change MeasurableSet ((fun π ↦ (⟨i, π⟩ : GNSIrreducibleCodeSum D)) ⁻¹' _)
        rwa [Set.preimage_image_eq _ sigma_mk_injective]
      · change MeasurableSet ((fun π ↦ (⟨i, π⟩ : GNSIrreducibleCodeSum D)) ⁻¹' _)
        convert MeasurableSet.empty
        refine Set.eq_empty_of_forall_notMem fun π hπ ↦ ?_
        obtain ⟨ρ, _, hρ⟩ := hπ
        exact hi (congrArg Sigma.fst hρ).symm
    have h2 : Q d ⁻¹' s = (fun x : collapseDimensionSubMulAction dimension hInvariant d ↦
        F x.val) ⁻¹' ((fun π ↦ (⟨d, π⟩ : GNSIrreducibleCodeSum D)) '' s) := by
      ext x
      constructor
      · exact fun hx ↦ ⟨Q d x, hx, (hQ d x).symm⟩
      · rintro ⟨ρ, hρ, h3⟩
        have h4 : ρ = Q d x := sigma_mk_injective (h3.trans (hQ d x))
        change Q d x ∈ s
        exact h4 ▸ hρ
    rw [h2]
    exact (hF.comp measurable_subtype_coe) h1
  have hOrbitQ (d : Option ℕ) (g : Γ)
      (x : collapseDimensionSubMulAction dimension hInvariant d) :
      ∃ U : GNSModel (GNSPositiveDimensionIndex d) ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex d),
        ∀ a v, U ((Q d x).val a v) = (Q d (g • x)).val a (U v) := by
    have h := hOrbit g x.val
    change GNSCodeUnitaryEquivalent (F x.val) (F (g • x).val) at h
    rwa [hQ d x, hQ d (g • x)] at h
  choose e he using fun d : Option ℕ ↦
    exists_norm_eq (GNSModel (GNSPositiveDimensionIndex d)) zero_le_one
  obtain ⟨d, x₀, hAlmost⟩ := ae_equivalent_of_natural_averaging (μ := μ)
    (H := fun d ↦ GNSModel (GNSPositiveDimensionIndex d)) dimension hDimension hInvariant
    (fun d x ↦ (Q d x).val.toNonUnitalStarAlgHom)
    (fun d x ↦ fixedCollapseRepresentation_isIrreducible (Q d x).property)
    (fun d a v ↦ by
      let H := GNSModel (GNSPositiveDimensionIndex d)
      let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
      let _ : MeasurableSpace (RepOn D H) := borel _
      have : BorelSpace (RepOn D H) := ⟨rfl⟩
      let _ : MeasurableSpace H := borel _
      have : BorelSpace H := ⟨rfl⟩
      exact ((continuous_pointwiseSOTEval D H a v).measurable.comp
        measurable_subtype_coe).comp (hQm d))
    hT hAction hPreserving hOrbitQ e he (fun d n x ↦ A.avg d n (Q d x))
    (fun d n ↦ (A.measurable_avg d n (he d)).comp (hQm d))
    (fun d n x ↦ A.nonneg d n _ (he d))
    (fun d n x ↦ A.trace_avg d n _ (he d))
    (fun d g n x U hU ↦ A.natural d n _ _ U (he d) hU)
    (fun d x v z hv hz ↦ A.coalesce d _ v z hv hz)
  refine ⟨x₀.val, ?_⟩
  filter_upwards [hAlmost] with x ⟨hd, W, hW⟩
  rw [hQ d ⟨x, hd⟩, hQ d x₀]
  exact ⟨W, hW⟩

/-- **The collapse theorem on positive restrictions.** Under the hypotheses of the collapse theorem,
if [the probability has no atoms](hyp:hNull), then [it collapses the orbit relation to the
equivalence of irreducible representations of D](goal): on every Borel set of positive measure, a
Borel map that sends equivalent points to equivalent representations is essentially constant. -/
theorem NaturalTraceAveraging.collapsingMeasure (A : NaturalTraceAveraging D)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X ↦ z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ)
    [hNull : NullSingletonClass μ] :
    CollapsingMeasure μ (fun x y ↦ y ∈ MulAction.orbit Γ x)
      (GNSCodeUnitaryEquivalent (A := D)) where
  null_class y := by
    have h1 : (MulAction.orbit Γ y).Countable := Set.countable_range _
    exact (h1.mono fun z (hz : y ∈ MulAction.orbit Γ z) ↦
      MulAction.mem_orbit_symm.mp hz).measure_zero _
  collapse S hS hpos f hf hom := by
    refine ae_orbitHom_of_positive_restriction (G := Γ) GNSCodeUnitaryEquivalent
      gnsCodeUnitaryEquivalent_equivalence (fun g ↦ (hPreserving g).measurable)
      (fun F hF hOrbit ↦ ?_) hS hpos f hf fun x y h ↦ hom x y (MulAction.mem_orbit_iff.mpr h)
    obtain ⟨x₀, hx₀⟩ := A.ae_equivalent hT hAction hPreserving F hF hOrbit
    exact ⟨F x₀, hx₀⟩

/-- **Positive restrictions.** Under the hypotheses of the collapse theorem, [on a Borel set of
positive measure](hyp:hS,hpos), [a Borel map](hyp:hf) that [sends points of one orbit to equivalent
representations](hyp:hom) [takes almost all its values in one class](goal). -/
theorem NaturalTraceAveraging.ae_equivalent_restrict (A : NaturalTraceAveraging D)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X ↦ z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ)
    {S : Set X} (hS : MeasurableSet S) (hpos : 0 < μ S) (f : S → GNSIrreducibleCodeSum D)
    (hf : Measurable f)
    (hom : ∀ x y : S, (y : X) ∈ MulAction.orbit Γ (x : X) →
      GNSCodeUnitaryEquivalent (f x) (f y)) :
    ∃ p, ∀ᵐ x : S ∂μ.comap Subtype.val, GNSCodeUnitaryEquivalent (f x) p := by
  refine ae_orbitHom_of_positive_restriction (G := Γ) GNSCodeUnitaryEquivalent
    gnsCodeUnitaryEquivalent_equivalence (fun g ↦ (hPreserving g).measurable)
    (fun F hF hOrbit ↦ ?_) hS hpos f hf fun x y h ↦ hom x y (MulAction.mem_orbit_iff.mpr h)
  obtain ⟨x₀, hx₀⟩ := A.ae_equivalent hT hAction hPreserving F hF hOrbit
  exact ⟨F x₀, hx₀⟩

/-- **No reduction on positive restrictions.** If moreover [the probability has no
atoms](hyp:hNull), then [the orbit relation on a Borel set of positive measure is not Borel
reducible to the equivalence of irreducible representations of D](goal). -/
theorem NaturalTraceAveraging.not_borelReduces_restrict (A : NaturalTraceAveraging D)
    (hT : DiscretePropertyT.{v, w} Γ) (hAction : Measurable (fun z : Γ × X ↦ z.1 • z.2))
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X ↦ g • x) μ μ)
    [hNull : NullSingletonClass μ] {S : Set X} (hS : MeasurableSet S) (hpos : 0 < μ S) :
    ¬ BorelReduces (fun x y : S ↦ (y : X) ∈ MulAction.orbit Γ (x : X))
      (GNSCodeUnitaryEquivalent (A := D)) :=
  (A.collapsingMeasure hT hAction hPreserving).not_borelReduces_restrict
    gnsCodeUnitaryEquivalent_equivalence hS hpos

omit [SeparableSpace D] in
/-- [An averaging of D by finite families of its elements](hyp:hD) gives [a natural averaging of
D](goal). -/
theorem HasTraceAveraging.nonempty_naturalTraceAveraging (hD : HasTraceAveraging D) :
    Nonempty (NaturalTraceAveraging D) := by
  obtain ⟨N, b, hb, hMix⟩ := hD
  refine ⟨{
    avg := fun d n π ↦ traceFiniteMatrixAverage 1 fun j ↦ π.val (b n j)
    measurable_avg := ?_
    nonneg := ?_
    trace_avg := ?_
    natural := ?_
    coalesce := ?_ }⟩
  · intro d n e he
    refine measurable_traceFiniteMatrixAverage_rankOne 1 _ he fun j ↦ ?_
    let H := GNSModel (GNSPositiveDimensionIndex d)
    let _ : TopologicalSpace (RepOn D H) := pointwiseSOTTopology D H
    let _ : MeasurableSpace (RepOn D H) := borel _
    have : BorelSpace (RepOn D H) := ⟨rfl⟩
    let _ : MeasurableSpace H := borel _
    have : BorelSpace H := ⟨rfl⟩
    exact (continuous_pointwiseSOTEval D H (b n j) e).measurable.comp measurable_subtype_coe
  · exact fun d n π e he ↦ traceFiniteMatrixAverage_rankOne_nonneg 1 _ he
  · exact fun d n π e he ↦ traceFiniteMatrixAverage_rankOne_trace one_ne_zero _
      (sum_star_mul_self_map (hb n) π.val) he
  · intro d n π ρ U e _ hU
    have h : (fun j ↦ ρ.val (b n j)) = fun j ↦ U.conjStarAlgEquiv (π.val (b n j)) :=
      funext fun j ↦ hU (b n j)
    simp only [h]
    exact traceFiniteMatrixAverage_natural 1 _ _ U
  · intro d π v z hv hz
    refine hMix _ π.val π.property _ ?_
    rw [map_sub, collapseRankOneDensity_trace hv, collapseRankOneDensity_trace hz, sub_self]

end Papers.DixmierSpectra260926319v2.Certificate
