module
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras

/-! # Nonvanishing under convergence of integrated unitary operators

A nonzero limiting operator has a nonzero matrix coefficient. The proved full-Cstar
coefficient-convergence theorem makes that coefficient nonzero eventually. This extraction
requires no irreducibility assumptions, in particular at a reducible interval endpoint.
The raw statement allows independent group and Hilbert-space universes; a canonical-Borel
wrapper is supplied for the paper's GroupAlgebra representation interface.
-/

@[expose] public section
universe u v
namespace Papers.PedersenFellMooreRanks
open Filter
open scoped Topology InnerProductSpace
section Raw
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Suppose [all operators in the sequence and its limiting representation are
unitary](hyp:hU), [each representation acts continuously on every vector](hyp:hcont),
and [the operators converge on each group element and vector](hyp:hR). If
[the limiting integrated operator at a fixed full group C*-algebra element is
nonzero](hyp:ha), then [the integrated operators at that element are eventually nonzero](goal).

No representation in the converging family is required to be irreducible. -/
lemma integratedOperatorOn_full_eventually_nonzero
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (a : FullGroupCStarAlgebra G)
    (ha : integratedForm G (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a ≠ 0) :
    ∀ᶠ n in atTop, integratedForm G
      (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n))) a ≠ 0 := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E,
      integratedForm G (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a ξ ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    apply ha
    apply ContinuousLinearMap.ext
    intro ξ
    exact hn ξ
  let η : E := integratedForm G
    (operatorRepresentationOn G E (R none) (hU none) (hcont none)) a ξ
  have hcoefne : ⟪η, η⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
  have hcoef := integratedOperatorOn_full_coefficient_tendsto G E R hU hcont hR a ξ η
  have hevent : ∀ᶠ n in atTop,
      ⟪η, integratedForm G
        (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n))) a ξ⟫_ℂ ≠ 0 :=
    hcoef (isOpen_compl_singleton.mem_nhds hcoefne)
  filter_upwards [hevent] with n hn
  intro hz
  apply hn
  rw [hz]
  change ⟪η, (0 : E)⟫_ℂ = 0
  simp
end Raw

section Grouped
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Suppose [all operators in the sequence and its limiting representation are
unitary](hyp:hU), [each representation acts continuously on every vector](hyp:hcont),
and [the operators converge on each group element and vector](hyp:hR). If
[the limiting integrated representation is nonzero at a fixed element of the
canonical group algebra](hyp:ha), then [the approximating integrated representations
are eventually nonzero at that element](goal).

Both the limiting and approximating representations may be reducible. -/
lemma groupIntegratedOperatorOn_eventually_nonzero
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (a : GroupAlgebra G)
    (ha : (groupIntegratedRepresentation G
      (operatorRepresentationOn G E (R none) (hU none) (hcont none))).ρ a ≠ 0) :
    ∀ᶠ n in atTop, (groupIntegratedRepresentation G
      (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n)))).ρ a ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact integratedOperatorOn_full_eventually_nonzero G E R hU hcont hR a ha
end Grouped

end Papers.PedersenFellMooreRanks
