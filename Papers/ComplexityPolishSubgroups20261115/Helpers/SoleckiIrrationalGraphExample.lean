module

public import Papers.ComplexityPolishSubgroups20261115.TCorSoleckiIsomorphism
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Mathlib.Data.Rat.Encodable
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.SoleckiIrrationalGraphExample

open Function Set Topology TopologicalSpace
open NormalQuotientLift SequenceGroups

abbrev Line := Multiplicative ℝ
abbrev Plane := Multiplicative (ℝ × ℝ)
abbrev RatPlane := Multiplicative (ℚ × ℚ)

theorem countableDiscrete_polish (X : Type*) [Group X] [t : TopologicalSpace X]
    [DiscreteTopology X] [Countable X] : PolishSpace X where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
  toIsCompletelyMetrizableSpace :=
    ⟨⟨nonarchDiscreteGroupMetric, nonarchDiscreteGroupMetric_topology t,
      nonarchDiscreteGroupMetric_complete⟩⟩

theorem discrete_topologicalGroup (X : Type*) [Group X] [TopologicalSpace X]
    [DiscreteTopology X] : IsTopologicalGroup X where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- The trivial subgroup, with its unique Polish group topology. -/
noncomputable def source : PolishSubgroup Line := by
  let D : Subgroup Line := ⊥
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := discreteTopology_bot _
  let : Subsingleton D := ⟨fun x y ↦ Subtype.ext
    ((Subgroup.mem_bot.mp x.property).trans (Subgroup.mem_bot.mp y.property).symm)⟩
  let : Countable D := inferInstance
  let : IsTopologicalGroup D := discrete_topologicalGroup D
  let : PolishSpace D := countableDiscrete_polish D
  exact PolishSubgroup.ofContinuousInjectiveHom D.subtype continuous_of_discreteTopology
    Subtype.val_injective

theorem source_subgroup : source.subgroup = ⊥ := (⊥ : Subgroup Line).range_subtype

/-- The ordinary rational inclusion in the two real coordinates. -/
def rationalPlaneHom : RatPlane →* Plane :=
  (show ℚ × ℚ →+ ℝ × ℝ from
    { toFun := fun a ↦ (a.1, a.2)
      map_zero' := by simp
      map_add' := fun x y ↦ by ext <;> simp }).toMultiplicative

/-- The literal rational plane with the countable discrete intrinsic topology. -/
noncomputable def target : PolishSubgroup Plane := by
  let : TopologicalSpace RatPlane := ⊥
  let : DiscreteTopology RatPlane := discreteTopology_bot _
  let : Countable RatPlane := inferInstanceAs (Countable (ℚ × ℚ))
  let : IsTopologicalGroup RatPlane := discrete_topologicalGroup RatPlane
  let : PolishSpace RatPlane := countableDiscrete_polish RatPlane
  apply PolishSubgroup.ofContinuousInjectiveHom rationalPlaneHom continuous_of_discreteTopology
  intro x y h
  apply Prod.ext
  · exact Rat.cast_injective (congrArg (fun p : Plane ↦ p.toAdd.1) h)
  · exact Rat.cast_injective (congrArg (fun p : Plane ↦ p.toAdd.2) h)

theorem target_subgroup : target.subgroup = rationalPlaneHom.range := rfl

/-- The graph of multiplication by `√2` on the real line. -/
noncomputable def graph : Line →* Plane :=
  (show ℝ →+ ℝ × ℝ from
    { toFun := fun x ↦ (x, Real.sqrt 2 * x)
      map_zero' := by simp
      map_add' := fun x y ↦ by ext <;> simp [mul_add] }).toMultiplicative

theorem continuous_graph : Continuous graph := continuous_id.prodMk (continuous_const.mul continuous_id)

theorem graph_preimage_target : graph ⁻¹' (target.subgroup : Set Plane) = (source.subgroup : Set Line) := by
  rw [source_subgroup, target_subgroup]
  ext x
  constructor
  · rintro ⟨p, hp⟩
    change ((p.toAdd.1 : ℝ), (p.toAdd.2 : ℝ)) = (x.toAdd, Real.sqrt 2 * x.toAdd) at hp
    have hR := congrArg Prod.fst hp
    have hQ := congrArg Prod.snd hp
    change (p.toAdd.1 : ℝ) = x.toAdd at hR
    change (p.toAdd.2 : ℝ) = Real.sqrt 2 * x.toAdd at hQ
    have hxZero : x.toAdd = 0 := by
      by_contra hx
      apply irrational_sqrt_two
      refine ⟨p.toAdd.2 / p.toAdd.1, ?_⟩
      rw [Rat.cast_div, hQ, hR, mul_div_cancel_right₀ _ hx]
    exact Subgroup.mem_bot.mpr hxZero
  · intro hx
    have hx' : x = 1 := Subgroup.mem_bot.mp hx
    subst x
    change graph (1 : Line) ∈ rationalPlaneHom.range
    rw [map_one]
    exact rationalPlaneHom.range.one_mem

/-- The graph map induces the specified homomorphism of normal quotients. -/
noncomputable def quotientGraph : Line ⧸ source.subgroup →* Plane ⧸ target.subgroup :=
  QuotientGroup.map source.subgroup target.subgroup graph (by
    intro x hx
    change x ∈ graph ⁻¹' (target.subgroup : Set Plane)
    rw [graph_preimage_target]
    exact hx)

theorem induces_quotientGraph : Induces graph quotientGraph := fun _ ↦ rfl

theorem injective_quotientGraph : Function.Injective quotientGraph := by
  have h := induces_quotientGraph.compatible.quotientMap_injective_iff.mpr graph_preimage_target
  rwa [induces_quotientGraph.quotientMap_eq] at h

abbrev zeroIndex : CountableOrdinal := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩

theorem source_stage_zero : (soleckiStage source zeroIndex).subgroup = ⊥ := by
  rw [soleckiStage_zero_subgroup, source_subgroup]
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot, isClosed_singleton.closure_eq]

theorem target_stage_zero : (soleckiStage target zeroIndex).subgroup = ⊤ := by
  rw [soleckiStage_zero_subgroup, target_subgroup]
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe]
  exact (Rat.denseRange_cast.prodMap Rat.denseRange_cast : DenseRange rationalPlaneHom).closure_eq

/-- The real irrational-slope lift induces an injective homomorphism, but its
inverse image of the target's zero stage is not the source's zero stage. -/
theorem irrationalGraph_counterexample :
    Continuous graph ∧ Induces graph quotientGraph ∧ Function.Injective quotientGraph ∧
      graph ⁻¹' ((soleckiStage target zeroIndex).subgroup : Set Plane) ≠
        ((soleckiStage source zeroIndex).subgroup : Set Line) := by
  refine ⟨continuous_graph, induces_quotientGraph, injective_quotientGraph, ?_⟩
  rw [source_stage_zero, target_stage_zero, Subgroup.coe_top, preimage_univ, Subgroup.coe_bot]
  intro h
  have hm : Multiplicative.ofAdd (1 : ℝ) ∈ ({1} : Set Line) := h ▸ trivial
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Multiplicative.toAdd (Set.mem_singleton_iff.mp hm))

end Papers.ComplexityPolishSubgroups20261115.SoleckiIrrationalGraphExample
