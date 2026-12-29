module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Dynamics
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Amenability obtained by averaging over finite subgroups of a dense torsion subgroup. -/

public section

namespace Papers.NiemiecUniversalGroups260925151v1

open MeasureTheory TopologicalSpace
open scoped Topology ENNReal
open BoundedContinuousFunction

universe u v

-- @node: finiteSubgroup_invariantProbability
/-- For a topological additive group acting continuously on a nonempty compact Hausdorff
space with its Borel measurable sets, and [a finite subgroup](hyp:K), [there exists a
probability measure for which integrating any continuous real-valued function is unchanged
by the action of any element of that subgroup](goal). -/
lemma finiteSubgroup_invariantProbability
    {G : Type u} [AddGroup G] [TopologicalSpace G]
    {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [AddAction G X] [ContinuousVAdd G X] (K : AddSubgroup G) [Finite K] :
    ∃ μ : ProbabilityMeasure X, ∀ g : K, ∀ f : C(X, ℝ),
      ∫ x, f ((g : G) +ᵥ x) ∂μ = ∫ x, f x ∂μ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let x₀ : X := Classical.choice inferInstance
  let ν : Measure X := (Fintype.card K : ℝ≥0∞)⁻¹ •
    ∑ k : K, Measure.dirac ((k : G) +ᵥ x₀)
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν, ENNReal.inv_mul_cancel, Fintype.card_ne_zero]
  refine ⟨⟨ν, hν⟩, fun g f ↦ ?_⟩
  have havg (f : C(X, ℝ)) : ∫ x, f x ∂ν =
      (Fintype.card K : ℝ≥0∞)⁻¹.toReal * ∑ k : K, f ((k : G) +ᵥ x₀) := by
    dsimp only [ν]
    rw [integral_smul_measure, integral_finsetSum_measure]
    · simp
    · intro k _
      exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let fg : C(X, ℝ) := ⟨fun x ↦ f ((g : G) +ᵥ x), by fun_prop⟩
  change (∫ x, fg x ∂ν) = ∫ x, f x ∂ν
  rw [havg fg, havg f]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun k ↦ by
    change f ((g : G) +ᵥ ((k : G) +ᵥ x₀)) = f (((g + k : K) : G) +ᵥ x₀)
    rw [AddSubgroup.coe_add, add_vadd])

-- @node: amenable_of_denseFiniteApproximation
/-- For [a topological additive group with a countable neighborhood basis at each
point](hyp:G) and [a dense subset](hyp:hd), if [for every continuous action on a nonempty compact
Hausdorff space and every finite subset of the dense set there is a probability measure for which
the integrals of continuous functions are unchanged by the elements of the finite set](hyp:h),
then [the group is amenable](goal). -/
lemma amenable_of_denseFiniteApproximation
    (G : Type u) [AddGroup G] [TopologicalSpace G] [FirstCountableTopology G]
    {T : Set G} (hd : Dense T)
    (h : ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X] (s : Finset G),
      (s : Set G) ⊆ T → ∃ μ : ProbabilityMeasure X, ∀ g ∈ s, ∀ f : C(X, ℝ),
        ∫ x : X, f (g +ᵥ x) ∂μ = ∫ x, f x ∂μ) : Amenable.{u, v} G := by
  classical
  intro X _ _ _ _ _ _ _ _
  let S (i : T × C(X, ℝ)) : Set (ProbabilityMeasure X) :=
    {μ | ∫ x, i.2 ((i.1 : G) +ᵥ x) ∂μ = ∫ x, i.2 x ∂μ}
  have hclosed (i : T × C(X, ℝ)) : IsClosed (S i) := by
    let f : C(X, ℝ) := ⟨fun x ↦ i.2 ((i.1 : G) +ᵥ x), by fun_prop⟩
    exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap f)
      (ProbabilityMeasure.continuous_integral_continuousMap i.2)
  have hfinite (s : Finset (T × C(X, ℝ))) : (⋂ i ∈ s, S i).Nonempty := by
    obtain ⟨μ, hμ⟩ := h X (s.image fun i ↦ (i.1 : G)) (by
      intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      exact i.1.property)
    exact ⟨μ, Set.mem_iInter₂.mpr fun i hi ↦
      hμ i.1 (Finset.mem_image.mpr ⟨i, hi, rfl⟩) i.2⟩
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  have hinv (g : G) (f : C(X, ℝ)) :
      ∫ x, f (g +ᵥ x) ∂μ = ∫ x, f x ∂μ := by
    let fb := (ContinuousMap.equivBoundedOfCompact X ℝ) f
    have hcont : Continuous (fun a : G ↦ ∫ x : X, f (a +ᵥ x) ∂μ) := by
      apply continuous_of_dominated (bound := fun _ ↦ ‖fb‖)
      · intro a
        first
        | fun_prop
        | exact (by fun_prop : Continuous (fun x : X ↦ f (a +ᵥ x))).aestronglyMeasurable
      · intro a
        exact Filter.Eventually.of_forall fun x ↦ fb.norm_coe_le_norm (a +ᵥ x)
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun x ↦ by fun_prop
    exact hd.induction (P := fun a ↦ ∫ x : X, f (a +ᵥ x) ∂μ = ∫ x, f x ∂μ)
      (fun a ha ↦ Set.mem_iInter.mp hμ (⟨a, ha⟩, f))
      (isClosed_eq hcont continuous_const) g
  obtain ⟨ν, hreg, hfin, heq⟩ := Measure.exists_regular_eq_of_compactSpace (μ : Measure X)
  have hmass : ν.real Set.univ = 1 := by
    have hh := heq (1 : X →ᵇ ℝ)
    change (∫ _ : X, (1 : ℝ) ∂μ) = ∫ _ : X, (1 : ℝ) ∂ν at hh
    simpa only [integral_const, smul_eq_mul, mul_one, Measure.real,
      measure_univ, ENNReal.toReal_one] using hh.symm
  have hp : IsProbabilityMeasure ν := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    simpa only [ENNReal.toReal_one, measureReal_def] using hmass
  refine ⟨ν, hp, hreg, fun g ↦ ?_⟩
  have hm : Measurable (fun x : X ↦ g +ᵥ x) := by fun_prop
  have hmapreg : (Measure.map (fun x : X ↦ g +ᵥ x) ν).Regular :=
    Measure.Regular.map (Homeomorph.vadd g)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map hm.aemeasurable (f := fun x ↦ f x)
    f.continuous.aestronglyMeasurable]
  let f₀ : X →ᵇ ℝ := f.toBoundedContinuousFunction
  let fg : X →ᵇ ℝ := f₀.compContinuous ⟨fun x ↦ g +ᵥ x, by fun_prop⟩
  exact (heq fg).symm.trans ((hinv g ⟨f, f.continuous⟩).trans (heq f₀))

-- @node: amenable_of_denseFiniteOrder
/-- For [a commutative topological additive group with a countable neighborhood basis at
each point](hyp:G), if [the elements of finite additive order are dense](hyp:hd), then
[every continuous action on a nonempty compact Hausdorff space admits an invariant
regular Borel probability measure, so the group is amenable](goal). -/
lemma amenable_of_denseFiniteOrder
    (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FirstCountableTopology G]
    (hd : Dense {g : G | IsOfFinAddOrder g}) : Amenable.{u, v} G := by
  classical
  let T := AddCommGroup.torsion G
  refine amenable_of_denseFiniteApproximation G hd fun X _ _ _ _ _ _ _ _ s hs ↦ ?_
  let K : AddSubgroup T := AddSubgroup.closure {t : T | (t : G) ∈ s}
  have : Finite K := by
    have : AddGroup.FG K := (AddGroup.fg_iff_addSubgroup_fg K).mpr
      ((AddSubgroup.fg_iff K).mpr
        ⟨_, rfl, s.finite_toSet.preimage Subtype.val_injective.injOn⟩)
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro k
    apply K.subtype_injective.isOfFinAddOrder_iff.mp
    exact T.subtype_injective.isOfFinAddOrder_iff.mp k.val.property
  let L := K.map T.subtype
  have : Finite L := Finite.of_surjective
    (fun k : K ↦ (⟨(k : T), AddSubgroup.mem_map.mpr ⟨k, k.property, rfl⟩⟩ : L)) (by
      rintro ⟨g, hg⟩
      obtain ⟨k, hk, rfl⟩ := AddSubgroup.mem_map.mp hg
      exact ⟨⟨k, hk⟩, rfl⟩)
  obtain ⟨μ, hμ⟩ := finiteSubgroup_invariantProbability (X := X) L
  refine ⟨μ, fun g hg f ↦ ?_⟩
  have hk : (⟨g, hs hg⟩ : T) ∈ K := AddSubgroup.subset_closure hg
  exact hμ ⟨g, AddSubgroup.mem_map.mpr ⟨⟨g, hs hg⟩, hk, rfl⟩⟩ f

end Papers.NiemiecUniversalGroups260925151v1
