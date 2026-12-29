module

public import Toolkit.Staging.UnitaryCocycles.ProductPermutation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

/-!
# The Bernoulli shift of a torsion-free group

A countable group G acts on the space of the functions p from G to A by (gp)(h) = p(g⁻¹h). This
action preserves every product measure. An element of infinite order acts ergodically. If G is
torsion-free and the measure on A is not concentrated in a point, then the action is free almost
everywhere.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory Filter

universe u v

attribute [local instance] arrowAction

variable {G : Type u} [Group G] {A : Type v} [MeasurableSpace A]

omit [MeasurableSpace A] in
theorem shift_smul_apply (g : G) (p : G → A) (h : G) : (g • p) h = p (g⁻¹ * h) := rfl

theorem measurableConstSMul_shift : MeasurableConstSMul G (G → A) :=
  ⟨fun g ↦ measurable_pi_lambda _ fun h ↦ measurable_pi_apply (g⁻¹ * h)⟩

variable (ν : Measure A) [IsProbabilityMeasure ν]

theorem smulInvariantMeasure_shift :
    SMulInvariantMeasure G (G → A) (Measure.infinitePi fun _ : G ↦ ν) :=
  ⟨fun g _ hs ↦ (measurePreserving_permute ν (Equiv.mulLeft g⁻¹)).measure_preimage
    hs.nullMeasurableSet⟩

omit [MeasurableSpace A] in
theorem injective_mulLeft_pow {g : G} (hg : ¬ IsOfFinOrder g) (h : G) :
    Function.Injective fun n : ℕ ↦ ((Equiv.mulLeft g⁻¹ : Equiv.Perm G) ^ n) h := by
  intro m n hmn
  have h1 (n : ℕ) : ((Equiv.mulLeft g⁻¹ : Equiv.Perm G) ^ n) h = g⁻¹ ^ n * h := by
    rw [Equiv.pow_mulLeft]
    rfl
  simp only [h1] at hmn
  exact injective_pow_iff_not_isOfFinOrder.mpr (by rwa [isOfFinOrder_inv_iff])
    (mul_right_cancel hmn)

/-- [An element of infinite order](hyp:hg) [acts ergodically by the shift](goal). -/
theorem ergodic_shift {g : G} (hg : ¬ IsOfFinOrder g) :
    Ergodic (fun p : G → A ↦ g • p) (Measure.infinitePi fun _ : G ↦ ν) := by
  classical
  exact ergodic_permute ν (Equiv.mulLeft g⁻¹)
    (exists_disjoint_image_pow _ (injective_mulLeft_pow hg))

/-- [The shift of a countable torsion-free group is free almost everywhere](goal), for [a set of
measure strictly between 0 and 1](hyp:hB,h0,h1). -/
theorem ae_shift_free [Countable G] [IsMulTorsionFree G] {B : Set A} (hB : MeasurableSet B)
    (h0 : ν B ≠ 0) (h1 : ν Bᶜ ≠ 0) [MeasurableEq A] :
    ∀ᵐ p ∂(Measure.infinitePi fun _ : G ↦ ν), ∀ g : G, g • p = p → g = 1 := by
  refine ae_all_iff.mpr fun g ↦ ?_
  by_cases hg : g = 1
  · exact .of_forall fun _ _ ↦ hg
  · filter_upwards [ae_permute_ne ν (Equiv.mulLeft g⁻¹)
      (injective_mulLeft_pow (not_isOfFinOrder_of_isMulTorsionFree hg)) hB h0 h1] with p hp h2
    exact absurd h2 hp

/-! ### The fair coin -/

/-- [The fair probability measure on two points](goal). -/
noncomputable def fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  rw [fairCoin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp

/-- [Every permutation of the two points preserves the fair measure](goal). -/
theorem measurePreserving_perm_fairCoin (e : Equiv.Perm Bool) :
    MeasurePreserving e fairCoin fairCoin := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    fairCoin_singleton]
  have h1 : (e : Bool → Bool) ⁻¹' {b} = {e.symm b} := by
    ext c
    simp [Equiv.eq_symm_apply]
  rw [h1, fairCoin_singleton]

/-- [The shift of a countable torsion-free group on the subsets of the group is free almost
everywhere](goal), for the fair measure. -/
theorem ae_shift_free_fairCoin [Countable G] [IsMulTorsionFree G] :
    ∀ᵐ p ∂(Measure.infinitePi fun _ : G ↦ fairCoin), ∀ g : G, g • p = p → g = 1 := by
  refine ae_shift_free fairCoin (measurableSet_singleton true) ?_ ?_
  · rw [fairCoin_singleton]
    simp
  · have h1 : ({true}ᶜ : Set Bool) = {false} := by
      ext b
      simp
    rw [h1, fairCoin_singleton]
    simp

end Toolkit.Foundations.Operator.UnitaryCocycles
