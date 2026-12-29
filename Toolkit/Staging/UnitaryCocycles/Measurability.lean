module

public import Toolkit.Staging.UnitaryCocycles.Intertwiners
public import Toolkit.Staging.UnitaryCocycles.FromRepresentation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The representation of a cocycle depends measurably on the cocycle

The operators of the representation that a unitary cocycle gives on L²(X, H) depend measurably on
the class of the cocycle, in the strong sense.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter
open Toolkit.Foundations.Operator.MeasurableFields
open scoped ENNReal InnerProductSpace

universe u v w w'

/-- For [a family of continuous functions](hyp:h), [the set of the points at which the evaluation is
measurable is closed](goal). -/
theorem isClosed_setOf_measurable {Y : Type*} [MeasurableSpace Y] {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {F : Y → E → ℂ} (h : ∀ y, Continuous (F y)) :
    IsClosed {x | Measurable fun y ↦ F y x} := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.mp hx
  exact measurable_of_tendsto_metrizable (f := fun n y ↦ F y (a n)) ha
    (tendsto_pi_nhds.mpr fun y ↦ ((h y).tendsto x).comp hax)

variable {G : Type w} {X : Type u} {N : Type w'} [Group G] [mX : MeasurableSpace X] [MulAction G X]
  [Group N] {μ : Measure X} [IsFiniteMeasure μ] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [SeparableSpace H]

/-- [The coefficients of the operator of g at indicator functions](goal) are integrals of
coefficients of the cocycle. -/
theorem inner_cocycleOperator_indicator (S : SignSystem G X N)
    (σ : UnitaryCocycle (OrbitPair G) μ H) (g : G) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (v w : H) :
    ⟪indicatorConstLp 2 hB (measure_ne_top μ B) w,
      cocycleOperator S σ 1 g (indicatorConstLp 2 hA (measure_ne_top μ A) v)⟫_ℂ =
        ∫ x in A ∩ (g • ·) ⁻¹' B, ⟪w, σ.toFun x (g • x) v⟫_ℂ ∂μ := by
  have hAB : MeasurableSet (A ∩ (g • ·) ⁻¹' B) := hA.inter (measurable_const_smul g hB)
  rw [L2.inner_def, ← integral_indicator hAB,
    ← (measurePreserving_smul g⁻¹ μ).integral_comp (measurableEmbedding_const_smul g⁻¹)
      ((A ∩ (g • ·) ⁻¹' B).indicator fun x ↦ ⟪w, σ.toFun x (g • x) v⟫_ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cocycleOperator S σ 1 g (indicatorConstLp 2 hA (measure_ne_top μ A) v),
    indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top μ B) (c := w),
    ae_smul (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top μ A) (c := v)) g⁻¹]
    with x h1 h2 h3
  have h4 : S.scalar 1 x = 1 := by simp [SignSystem.scalar]
  rw [h1, h2, h3, h4, one_smul]
  by_cases hx : x ∈ B
  · by_cases hx' : g⁻¹ • x ∈ A
    · have h5 : g⁻¹ • x ∈ A ∩ (g • ·) ⁻¹' B := ⟨hx', by
        change g • g⁻¹ • x ∈ B
        rwa [smul_inv_smul]⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Set.indicator_of_mem h5,
        smul_inv_smul]
    · have h5 : g⁻¹ • x ∉ A ∩ (g • ·) ⁻¹' B := fun h ↦ hx' h.1
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem h5, map_zero, inner_zero_right]
  · have h5 : g⁻¹ • x ∉ A ∩ (g • ·) ⁻¹' B := fun h ↦ hx (by
      have h6 : g • g⁻¹ • x ∈ B := h.2
      rwa [smul_inv_smul] at h6)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem h5, inner_zero_left]

/-- [Each coefficient of a class of cocycles is the sum of a series of coefficients of the operators
of the group elements](goal). -/
theorem exists_hasSum_coefficient [StandardBorelSpace X] [Countable G] (S : SignSystem G X N)
    {φ : X → X} (hφ : Measurable φ) (hE : ∀ x, OrbitPair G x (φ x)) {A : Set X}
    (hA : MeasurableSet A) (v w : H) : ∃ (B : G → Set X) (hB : ∀ g, MeasurableSet (B g)),
      ∀ q : IrreducibleCocycle (OrbitPair G) μ H, HasSum (fun g ↦
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) w,
        cocycleOperator S q.rep 1 g (indicatorConstLp 2 (hB g) (measure_ne_top μ (B g)) v)⟫_ℂ)
      (IrreducibleCocycle.coefficient φ A v w q) := by
  let _ : MeasurableSpace G := ⊤
  have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  let s (x : X) : G := orbitSelector G x (φ x)
  have hs : Measurable s := measurable_orbitSelector.comp
    ((measurable_id.prodMk hφ).subtype_mk (h := hE))
  have hB (g : G) : MeasurableSet (A ∩ s ⁻¹' {g}) := hA.inter (hs (measurableSet_singleton g))
  refine ⟨fun g ↦ A ∩ s ⁻¹' {g}, hB, fun q ↦ ?_⟩
  have h1 : A = ⋃ g, A ∩ s ⁻¹' {g} := by
    ext x
    simp
  have h2 : Pairwise (Function.onFun Disjoint fun g ↦ A ∩ s ⁻¹' {g}) := fun g h hgh ↦
    Set.disjoint_left.mpr fun x hx hx' ↦ hgh (hx.2.symm.trans hx'.2)
  have h3 : Integrable (fun x ↦ ⟪w, q.rep.toFun x (φ x) v⟫_ℂ) μ := by
    have h4 : StronglyMeasurable fun x ↦ q.rep.toFun x (φ x) v :=
      (q.rep.measurable' v).comp_measurable ((measurable_id.prodMk hφ).subtype_mk (h := hE))
    refine Integrable.of_bound (((innerSL ℂ w).continuous.comp_stronglyMeasurable
      h4).aestronglyMeasurable) (‖w‖ * ‖v‖) (.of_forall fun x ↦ ?_)
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have h5 := hasSum_integral_iUnion hB h2 h3.integrableOn
  rw [← h1] at h5
  refine h5.congr_fun fun g ↦ ?_
  rw [inner_cocycleOperator_indicator S q.rep g (hB g) MeasurableSet.univ, Set.preimage_univ,
    Set.inter_univ]
  refine setIntegral_congr_fun (hB g) fun x hx ↦ ?_
  have h6 : s x = g := hx.2
  have h7 : g • x = φ x := h6 ▸ orbitSelector_smul (hE x)
  simp only [h7]

/-- [The coefficients of the operator of g](goal) depend measurably on the cocycle. -/
theorem measurable_inner_cocycleOperator (S : SignSystem G X N) (g : G) (ξ η : Lp H 2 μ) :
    Measurable fun q : IrreducibleCocycle (OrbitPair G) μ H ↦
      ⟪η, cocycleOperator S q.rep 1 g ξ⟫_ℂ := by
  refine Lp.induction (p := 2) (by norm_num) (motive := fun ξ ↦
    Measurable fun q : IrreducibleCocycle (OrbitPair G) μ H ↦
      ⟪η, cocycleOperator S q.rep 1 g ξ⟫_ℂ) (fun v A hA hμ ↦ ?_)
    (fun ξ ξ' hξ hξ' _ h1 h2 ↦ ?_)
    (isClosed_setOf_measurable fun q ↦ by fun_prop) ξ
  · refine Lp.induction (p := 2) (by norm_num) (motive := fun η ↦
      Measurable fun q : IrreducibleCocycle (OrbitPair G) μ H ↦
        ⟪η, cocycleOperator S q.rep 1 g (Lp.simpleFunc.indicatorConst 2 hA hμ.ne v : Lp H 2 μ)⟫_ℂ)
      (fun w B hB hμB ↦ ?_) (fun η η' hη hη' _ h1 h2 ↦ ?_)
      (isClosed_setOf_measurable fun q ↦ by fun_prop) η
    · have h1 (q : IrreducibleCocycle (OrbitPair G) μ H) :
          ⟪(Lp.simpleFunc.indicatorConst 2 hB hμB.ne w : Lp H 2 μ),
            cocycleOperator S q.rep 1 g (Lp.simpleFunc.indicatorConst 2 hA hμ.ne v : Lp H 2 μ)⟫_ℂ =
          IrreducibleCocycle.coefficient (g • ·) (A ∩ (g • ·) ⁻¹' B) v w q :=
        inner_cocycleOperator_indicator S q.rep g hA hB v w
      simp only [h1]
      exact IrreducibleCocycle.measurable_coefficient (measurable_const_smul g)
        (fun x ↦ ⟨g, rfl⟩) (hA.inter (measurable_const_smul g hB)) v w
    · simp only [inner_add_left]
      exact h1.add h2
  · simp only [map_add, inner_add_right]
    exact h1.add h2

omit [InnerProductSpace ℂ H] in
/-- [The space L²(X, H) is separable](goal), for a countably generated σ-algebra. -/
theorem separableSpace_lp_two [MeasurableSpace.CountablyGenerated X] :
    SeparableSpace (Lp H 2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

/-- [The operators of the representation depend measurably on the class of the cocycle](goal), in
the strong sense. -/
theorem stronglyMeasurable_cocycleRep [MeasurableSpace.CountablyGenerated X] [CompleteSpace H]
    (S : SignSystem G X N) (k : N ⋊[S.act] G) (f : Lp H 2 μ) :
    StronglyMeasurable fun q : IrreducibleCocycle (OrbitPair G) μ H ↦ cocycleRep S q.rep k f := by
  have : SeparableSpace (Lp H 2 μ) := separableSpace_lp_two
  have h1 : StronglyMeasurable fun q : IrreducibleCocycle (OrbitPair G) μ H ↦
      cocycleOperator S q.rep 1 k.right f :=
    stronglyMeasurable_of_inner fun η ↦
      (measurable_inner_cocycleOperator S k.right f η).stronglyMeasurable
  have h2 (q : IrreducibleCocycle (OrbitPair G) μ H) : cocycleRep S q.rep k f =
      signOperator S μ H k.left (cocycleOperator S q.rep 1 k.right f) := by
    rw [← cocycleRep_inl S q.rep]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right k, map_mul]
    rfl
  simp only [h2]
  exact (signOperator S μ H k.left).continuous.comp_stronglyMeasurable h1

end Toolkit.Foundations.Operator.UnitaryCocycles
