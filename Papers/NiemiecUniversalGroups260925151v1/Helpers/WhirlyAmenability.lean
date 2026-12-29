module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.Implications
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Whirly amenability of amenable exotic groups, and fixed points of whirly amenable groups. -/

@[expose] public section

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open MeasureTheory TopologicalSpace Filter
open scoped NNReal ENNReal Topology

section FixedPoints

variable {G : Type u} [AddGroup G] [TopologicalSpace G]
  {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
variable (G X) in
/-- For a continuous action on a Hausdorff space, [the set of fixed points is closed](goal). -/
lemma isClosed_fixedPoints : IsClosed {x : X | ∀ g : G, g +ᵥ x = x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_vadd g) continuous_id

/-- If [every continuous real function agrees almost everywhere with each of its translates](hyp:h)
for a regular probability measure on a compact Hausdorff space, then
[the set of fixed points of the action has measure one](goal). -/
theorem measure_fixedPoints_eq_one (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    (h : ∀ (g : G) (f : C(X, ℝ)), ∀ᵐ x ∂μ, f (g +ᵥ x) = f x) :
    μ {x : X | ∀ g : G, g +ᵥ x = x} = 1 := by
  have hclosed := isClosed_fixedPoints G X
  rw [prob_compl_eq_zero_iff hclosed.measurableSet |>.symm]
  rw [hclosed.isOpen_compl.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hK hKc
  refine hKc.measure_zero_of_nhdsWithin fun x hx ↦ ?_
  have hx' : ¬ ∀ g : G, g +ᵥ x = x := hK hx
  push Not at hx'
  obtain ⟨g, hg⟩ := hx'
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := g +ᵥ x))
    (Set.disjoint_singleton.mpr (Ne.symm hg))
  refine ⟨{y | f (g +ᵥ y) ≠ f y}, mem_nhdsWithin_of_mem_nhds ?_, ae_iff.mp (h g f)⟩
  refine IsOpen.mem_nhds ?_ ?_
  · exact isOpen_ne_fun (f.continuous.comp (continuous_const_vadd g)) f.continuous
  · have h0 : f x = 0 := hf0 rfl
    have h1 : f (g +ᵥ x) = 1 := hf1 rfl
    simp [h0, h1]

end FixedPoints

/-- [A whirly amenable topological group](hyp:h) is [extremely amenable](goal). -/
theorem WhirlyAmenable.extremelyAmenable {G : Type u} [AddGroup G] [TopologicalSpace G]
    (h : WhirlyAmenable.{u, v} G) : ExtremelyAmenable.{u, v} G := by
  intro X _ _ _ _ _ _
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ, hreg, hinv⟩ := h.amenable X
  have h1 := h.fixed_support X μ hinv
  have hne : {x : X | ∀ g : G, g +ᵥ x = x}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    rw [h0, measure_empty] at h1
    exact zero_ne_one h1
  exact hne

/-- [A strongly exotic topological group](hyp:h) is [exotic](goal). -/
theorem StronglyExotic.exotic {G : Type u} [AddGroup G] [TopologicalSpace G]
    (h : StronglyExotic.{u, v} G) : Exotic.{u, v} G := by
  refine ⟨fun H _ _ _ ρ hρ g ↦ ?_⟩
  let toCLE : (H ≃ₗᵢ[ℂ] H) →* (H ≃L[ℂ] H) :=
    { toFun := fun e ↦ e.toContinuousLinearEquiv
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have key := h.trivial_weak H (toCLE.comp ρ) (by
    refine ContinuousLinearMapWOT.continuous_of_dual_apply_continuous fun x y ↦ ?_
    exact y.continuous.comp (hρ x)) g
  ext x
  exact congrArg (fun e : H ≃L[ℂ] H ↦ e x) key

section Koopman

variable {G : Type u} [AddGroup G] [TopologicalSpace G]
  {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [AddAction G X] [ContinuousVAdd G X]

omit [CompactSpace X] [T2Space X] in
/-- [Successive translations of a square-integrable function compose](goal). -/
lemma mk_vadd_mk_vadd (μ : Measure X) [VAddInvariantMeasure G X μ] (a b : G)
    (f : Lp ℂ 2 μ) :
    DomAddAct.mk a +ᵥ DomAddAct.mk b +ᵥ f = DomAddAct.mk (b + a) +ᵥ f := by
  rw [DomAddAct.mk_add, add_vadd]

/-- For [an invariant measure](hyp:μ) and [a group element](hyp:a), [composition with the
translation by its inverse](goal) is a unitary operator on the square-integrable functions. -/
noncomputable def koopmanEquiv (μ : Measure X) [VAddInvariantMeasure G X μ] (a : G) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := fun f ↦ DomAddAct.mk (-a) +ᵥ f
  invFun := fun f ↦ DomAddAct.mk a +ᵥ f
  left_inv := fun f ↦ (mk_vadd_mk_vadd μ _ _ f).trans (by simp)
  right_inv := fun f ↦ (mk_vadd_mk_vadd μ _ _ f).trans (by simp)
  map_add' := fun f f' ↦ DomAddAct.vadd_Lp_add _ f f'
  map_smul' := fun c f ↦ (Lp.compMeasurePreservingₗ ℂ (-a +ᵥ · : X → X)
    (measurePreserving_vadd (-a) μ)).map_smul c f
  norm_map' := fun f ↦ DomAddAct.norm_vadd_Lp _ f

/-- For [an invariant measure](hyp:μ), the [Koopman representation](goal)
lets a group element act on square-integrable functions by composition with the inverse
translation. -/
noncomputable def koopman (μ : Measure X) [VAddInvariantMeasure G X μ] :
    Multiplicative G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun g := koopmanEquiv μ g.toAdd
  map_one' := by
    refine LinearIsometryEquiv.ext fun f ↦ ?_
    change DomAddAct.mk (-(0 : G)) +ᵥ f = f
    simp
  map_mul' g g' := by
    refine LinearIsometryEquiv.ext fun f ↦ ?_
    change DomAddAct.mk (-(g.toAdd + g'.toAdd)) +ᵥ f =
      DomAddAct.mk (-g.toAdd) +ᵥ DomAddAct.mk (-g'.toAdd) +ᵥ f
    rw [mk_vadd_mk_vadd, neg_add_rev]

end Koopman

/-- [An amenable](hyp:ha) and [exotic](hyp:he) topological group is [whirly amenable](goal). -/
theorem whirlyAmenable_of_amenable_of_exotic {G : Type u} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (ha : Amenable.{u, v} G) (he : Exotic.{u, v} G) :
    WhirlyAmenable.{u, v} G := by
  refine ⟨ha, fun X _ _ _ _ _ _ _ μ _ _ hinv ↦ measure_fixedPoints_eq_one μ fun g f ↦ ?_⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : VAddInvariantMeasure G X μ := ⟨fun c s hs ↦ by
    conv_rhs => rw [← hinv c]
    rw [Measure.map_apply (measurable_const_vadd c) hs]⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have htriv := he.trivial_unitary (Lp ℂ 2 μ) (koopman (G := G) μ) (fun F ↦ by
    change Continuous fun g : G ↦ DomAddAct.mk (-g) +ᵥ F
    exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const)
    (Multiplicative.ofAdd (-g))
  let f' : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hf : MemLp (fun x ↦ f' x) 2 μ :=
    MemLp.of_bound f'.continuous.aestronglyMeasurable ‖f'‖ (.of_forall f'.norm_coe_le_norm)
  have h1 : DomAddAct.mk g +ᵥ hf.toLp = hf.toLp := by
    have := congrArg (fun e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ ↦ e hf.toLp) htriv
    change DomAddAct.mk (-(-g)) +ᵥ hf.toLp = hf.toLp at this
    rwa [neg_neg] at this
  rw [DomAddAct.mk_vadd_toLp, MemLp.toLp_eq_toLp_iff] at h1
  filter_upwards [h1] with x hx
  exact Complex.ofReal_injective hx

/-- [Strongly exotic groups are exotic, and amenable exotic groups are whirly amenable](goal). -/
theorem exoticWhirlyImplications_holds : ExoticWhirlyImplications.{u, v} :=
  ⟨fun _ _ _ _ h ↦ h.exotic, fun _ _ _ _ ha he ↦ whirlyAmenable_of_amenable_of_exotic ha he⟩

end Papers.NiemiecUniversalGroups260925151v1
