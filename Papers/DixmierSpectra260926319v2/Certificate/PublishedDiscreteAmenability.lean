module

public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedSL3PropertyT
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicProductClosure
public import Toolkit.Foundations.Operator.AmenablePropertyT

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped ENNReal

universe u

/-- Amenability of a discrete group, in the invariant-mean formulation.
The domain is the bounded real functions with the supremum norm. -/
def DiscreteGroupAmenable (Γ : Type u) [Group Γ] : Prop :=
  ∃ m : lp (fun _ : Γ => ℝ) ∞ →L[ℝ] ℝ,
    m 1 = 1 ∧
    (∀ f : lp (fun _ : Γ => ℝ) ∞, (∀ g, 0 ≤ f g) → 0 ≤ m f) ∧
    ∀ (g : Γ) (f h : lp (fun _ : Γ => ℝ) ∞),
      (∀ t, h t = f (g⁻¹ * t)) → m h = m f

/--
Bekka, de la Harpe and Valette, *Kazhdan's Property (T)* (Cambridge, 2008),
Theorem 1.1.6 (i) ⇒ (ii), restricted to the discrete case.
Compactness of a discrete group gives finiteness. The proof of this
direction tests Property (T) on its left regular Hilbert space, where
Day's theorem gives almost invariant unit vectors.
-/
theorem bhv2008_theorem_1_1_6_amenable_propertyT_finite
    {Γ : Type u} [Group Γ] (hT : DiscretePropertyT.{u, u} Γ)
    (hAmenable : DiscreteGroupAmenable Γ) : Finite Γ := by
  obtain ⟨m, h1, hpos, hinv⟩ := hAmenable
  obtain ⟨ξ, h0, hξ⟩ := bhv2008_proposition_1_2_1_discrete
    (Toolkit.Foundations.Operator.lTwoRegular Γ) hT fun Q ε hε ↦
      Toolkit.Foundations.Operator.exists_almost_invariant_unit_vector m h1 hpos hinv Q hε
  exact Toolkit.Foundations.Operator.finite_of_invariant_lTwo h0 hξ

theorem not_discreteGroupAmenable_of_infinite_propertyT
    {Γ : Type u} [Group Γ] [Infinite Γ] (hT : DiscretePropertyT.{u, u} Γ) :
    ¬ DiscreteGroupAmenable Γ := by
  intro hAmenable
  exact (bhv2008_theorem_1_1_6_amenable_propertyT_finite hT hAmenable).false

/-- The group is infinite because it has dense image in its infinite
Hausdorff dyadic completion. -/
theorem sl3Integer_infinite : Infinite SL3Integer := by
  refine ⟨fun hFinite => ?_⟩
  letI : Finite SL3Integer := hFinite
  let f : SL3Integer → SL3DyadicCompletion := sl3DyadicCompletionMap
  have hClosed : IsClosed (Set.range f) := (Set.finite_range f).isClosed
  have hDense : DenseRange f := sl3DyadicCompletionMap_denseRange
  have hSurj : Function.Surjective f :=
    Set.range_eq_univ.mp (hClosed.closure_eq.symm.trans hDense.closure_range)
  exact (Finite.of_surjective f hSurj).false

theorem sl3Integer_not_amenable : ¬ DiscreteGroupAmenable SL3Integer := by
  letI : Infinite SL3Integer := sl3Integer_infinite
  exact not_discreteGroupAmenable_of_infinite_propertyT bhv2008_example_1_7_4_i_SL3Z

end Papers.DixmierSpectra260926319v2.Certificate
