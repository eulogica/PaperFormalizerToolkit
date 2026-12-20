module

public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorAF

/-! # Separability of recursive realization algebras

Finite coordinate reconstructions have separable ranges and their union is dense
in the c₀ sum. Matrix amplification and scalar unitization preserve separability.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra

/-- If [each component algebra has a countable dense subset](hyp:hD), then [their c₀ sum
has a countable dense subset](goal). -/
-- @node: c0Sum_separability
lemma c0Sum_separability (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Separability (D n).1) : Separability (c0Sum (fun n ↦ (D n).1)) := by
  classical
  have : ∀ n, TopologicalSpace.SeparableSpace (D n).1 := hD
  let f (s : Finset ℕ) (a : ∀ n, (D n).1) := ∑ n ∈ s, c0SumSingle D n (a n)
  have hcont (s : Finset ℕ) : Continuous (f s) := by
    apply continuous_finsetSum
    intro n hn
    exact (map_continuous (c0SumSingleHom D n)).comp (continuous_apply n)
  have hsep : TopologicalSpace.IsSeparable (⋃ s : Finset ℕ, Set.range (f s)) :=
    TopologicalSpace.IsSeparable.iUnion fun s ↦ TopologicalSpace.isSeparable_range (hcont s)
  have hdense : Dense (⋃ s : Finset ℕ, Set.range (f s)) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs⟩ := c0Sum_finite_single_approximation D x hε
    refine ⟨f s (fun n ↦ x.1 n), Set.mem_iUnion.mpr ⟨s, ⟨_, rfl⟩⟩, ?_⟩
    simpa only [f, dist_eq_norm, norm_sub_rev] using hs
  exact hdense.isSeparable_iff.mp hsep

/-- If [an algebra has a countable dense subset](hyp:hA), then [the algebra of square
matrices of any fixed finite size over it has a countable dense subset](goal). -/
-- @node: matrixAlgebra_separability
lemma matrixAlgebra_separability {A : Type} [NonUnitalCStarAlgebra A]
    (hA : Separability A) (d : ℕ) : Separability (matrixAlgebra A d).1 := by
  have : TopologicalSpace.SeparableSpace A := hA
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  exact (inferInstance : TopologicalSpace.SeparableSpace (Fin d → Fin d → A))

/-- If [an algebra has a countable dense subset](hyp:hA), then [its complex unitization
has a countable dense subset](goal). -/
-- @node: unitization_separability
lemma unitization_separability {A : Type} [NonUnitalCStarAlgebra A]
    (hA : Separability A) : Separability (Unitization ℂ A) := by
  have : TopologicalSpace.SeparableSpace A := hA
  exact (Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := ℂ) (A := A)).symm.continuous

/-- If [the recursive choices are nondecreasing, lie below each positive countable stage,
and have successor heights cofinal in that stage](hyp:hβ), then [the realization algebra at every
countable ordinal stage has a countable dense subset](goal). -/
-- @node: realizationAlgebra_separability
lemma realizationAlgebra_separability (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) :
    ∀ α < omegaOne, Separability (realizationAlgebra β hβ α).1 := by
  intro α
  induction α using Ordinal.induction with
  | h α ih =>
    intro hα
    by_cases hz : α = 0
    · subst α
      change Separability (pointedRealization β hβ 0).1.1
      rw [pointedRealization_zero β hβ]
      exact (inferInstance : TopologicalSpace.SeparableSpace ℂ)
    · have hpos : 0 < α := bot_lt_iff_ne_bot.mpr hz
      change Separability (pointedRealization β hβ α).1.1
      rw [pointedRealization_positive β hβ hpos hα]
      apply unitization_separability
      apply c0Sum_separability
      intro n
      exact matrixAlgebra_separability
        (ih (β α n) ((hβ α hpos hα).2.1 n)
          (lt_trans ((hβ α hpos hα).2.1 n) hα)) 2

/-- If [the recursive choices are nondecreasing, lie below each positive countable stage,
and have successor heights cofinal in that stage](hyp:hβ), then [the realization algebra at every
ordinal stage is nonzero](goal). -/
-- @node: realizationAlgebra_nontrivial
lemma realizationAlgebra_nontrivial (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) (α : Ordinal.{1}) :
    Nontrivial (realizationAlgebra β hβ α).1 := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have heq := congrArg (distinguishedCharacter β hβ α) h
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa only [map_zero, map_one] using heq)

/-- If [the recursive choices are nondecreasing, lie below each positive countable stage,
and have successor heights cofinal in that stage](hyp:hβ), then [the dimension weight of the
distinguished point at every ordinal stage is one](goal). -/
-- @node: distinguishedPoint_dimensionWeight
lemma distinguishedPoint_dimensionWeight (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) (α : Ordinal.{1}) :
    dimensionWeight (realizationAlgebra β hβ α).1 (distinguishedPoint hβ α) = 1 := by
  exact dimensionWeight_characterRepresentation (distinguishedCharacter β hβ α)

end Papers.LiminaryCharacterization20261113

