module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseSL3DyadicCAROrbit

/-!
# Pushing the dyadic Haar measure to a pure-state presentation

An orbit-reducing point map has null equivalence classes for its
pushforward. A Borel homomorphism into CAR pure states pulls back to the
dyadic action, so the CAR collapse conclusion pushes forward again.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed

local instance : MeasurableSpace SL3DyadicCompletion := borel SL3DyadicCompletion
local instance : BorelSpace SL3DyadicCompletion := ⟨rfl⟩
local instance : Countable SL3Integer := by
  change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
  letI : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  infer_instance

noncomputable local instance : MulAction SL3Integer SL3DyadicCompletion :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

/-- The null-class and essential-constancy clauses for the Haar
pushforward along an orbit-reducing map. -/
theorem sl3Dyadic_pushforward_car_collapse
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace PureCAR] [BorelSpace PureCAR]
    (i : SL3DyadicCompletion → Y) (hi : MeasurableEmbedding i)
    (Q : Y → Y → Prop) (hQ : Equivalence Q)
    (hOrbit : ∀ x y, Q (i x) (i y) ↔ y ∈ MulAction.orbit SL3Integer x) :
    let ν := (compactNormalizedHaar SL3DyadicCompletion).map i
    (∀ y, ν {z | Q z y} = 0) ∧
      ∀ (f : Y → PureCAR), Measurable f →
        (∀ y z, Q y z → pureStateGNSEquivalent (f y) (f z)) →
        ∃ p, ∀ᵐ y ∂ν, pureStateGNSEquivalent (f y) p := by
  let μ := compactNormalizedHaar SL3DyadicCompletion
  obtain ⟨_, _, _, _, _, _, hNull, _⟩ := sl3DyadicCompactAction
  letI : NullSingletonClass μ := hNull
  constructor
  · intro y
    let E : Set Y := {z | Q z y}
    change (μ.map i) E = 0
    rw [hi.map_apply μ E]
    have hCount : (i ⁻¹' E).Countable := by
      by_cases h : (i ⁻¹' E).Nonempty
      · obtain ⟨x₀, hx₀⟩ := h
        have hCountOrbit : (MulAction.orbit SL3Integer x₀).Countable := by
          change (Set.range (fun g : SL3Integer => g • x₀)).Countable
          exact Set.countable_range _
        refine hCountOrbit.mono (fun x hx => ?_)
        exact (hOrbit x₀ x).mp (hQ.trans hx₀ (hQ.symm hx))
      · rw [Set.not_nonempty_iff_eq_empty.mp h]
        exact Set.countable_empty
    exact hCount.measure_zero μ
  · intro f hf hHom
    let F : SL3DyadicCompletion → PureCAR := fun x => f (i x)
    have hF : Measurable F := hf.comp hi.measurable
    have hFOrbit (g : SL3Integer) (x : SL3DyadicCompletion) :
        pureStateGNSEquivalent (F x) (F (g • x)) :=
      hHom _ _ ((hOrbit x (g • x)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
    obtain ⟨x₀, hx₀⟩ := ae_pureStateGNSEquivalent_of_sl3Dyadic_orbit_hom F hF hFOrbit
    exact ⟨F x₀, (hi.ae_map_iff (μ := μ)
      (p := fun y => pureStateGNSEquivalent (f y) (F x₀))).mpr hx₀⟩

end Papers.DixmierSpectra260926319v2.Certificate
