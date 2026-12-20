module
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity
public import Papers.PedersenFellMooreRanks.Helpers.CitedGroupAlgebras
public import Mathlib.Topology.Order

/-!
# Kernel-open dual convergence from actual unitary operator convergence

A nonzero coefficient stays nonzero under convergence. The full group C*-coefficient theorem
therefore gives convergence of irreducible classes to every irreducible whose kernel contains
the limiting representation's kernel. The kernel inclusion is an explicit hypothesis of this
general comparison and must be proved separately when applying it to little-group induction.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology InnerProductSpace
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- If [two strongly continuous unitary representations are unitarily equivalent](hyp:h),
then [their integrated representations of the full group C*-algebra are unitarily
equivalent](goal). -/
lemma semidirectIntegrated_unitaryEquivalent (π σ : GroupUnitaryRepresentation G)
    (h : GroupRepresentationUnitaryEquivalent G π σ) :
    (groupIntegratedRepresentation G π).UnitaryEquivalent
      (groupIntegratedRepresentation G σ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hq : Quotient.mk (groupRepresentationSetoid G) π =
      Quotient.mk (groupRepresentationSetoid G) σ := Quotient.sound h
  have hall := congrArg (blackadar_full_group_representation_classes_equiv G) hq
  rw [blackadar_full_group_representation_classes_equiv_spec G π,
    blackadar_full_group_representation_classes_equiv_spec G σ] at hall
  have hFull : (integratedHilbertRepresentation G π).UnitaryEquivalent
      (integratedHilbertRepresentation G σ) := Quotient.exact hall
  have hinst : groupAlgebraCStar G =
      (by
        let : MeasurableSpace G := borel G
        let : BorelSpace G := ⟨rfl⟩
        exact fullGroupCStarAlgebra_inst G) := by rfl
  simpa only [groupIntegratedRepresentation, hinst] using hFull

/-- For an irreducible unitary representation and an element of the full group C*-algebra,
[the integrated operator is nonzero for the chosen representative of its unitary-dual
class if and only if it is nonzero for the original representation](goal). -/
lemma groupKernelOpen_mk_iff (π : GroupIrreducibleRepresentation G) (a : GroupAlgebra G) :
    (groupIntegratedRepresentation G
      (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid G) π)).1).ρ a ≠ 0 ↔
      (groupIntegratedRepresentation G π.1).ρ a ≠ 0 := by
  have hrel : GroupRepresentationUnitaryEquivalent G
      (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid G) π)).1 π.1 :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (irreducibleGroupRepresentationSetoid G) π))
  have hker := HilbertRepresentation.kernel_eq_of_unitaryEquivalent
    (semidirectIntegrated_unitaryEquivalent G _ _ hrel)
  have hzero : (groupIntegratedRepresentation G
      (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid G) π)).1).ρ a = 0 ↔
      (groupIntegratedRepresentation G π.1).ρ a = 0 :=
    Set.ext_iff.mp hker a
  exact not_congr hzero

/-- If [every full group C*-algebra element acting nontrivially at a target unitary-dual
class also acts nontrivially at every sufficiently late term of a sequence](hyp:h), then
[that sequence converges to the target in the Fell topology](goal). -/
lemma groupDual_tendsto_of_eventually_nonzero
    (q : ℕ → UnitaryDual G) (π : UnitaryDual G)
    (h : ∀ a : GroupAlgebra G, (groupIntegratedRepresentation G (Quotient.out π).1).ρ a ≠ 0 →
      ∀ᶠ i in atTop, (groupIntegratedRepresentation G (Quotient.out (q i)).1).ρ a ≠ 0) :
    Tendsto q atTop (𝓝 π) := by
  change Tendsto q atTop (@nhds _ (TopologicalSpace.generateFrom
    (Set.range (fun a : GroupAlgebra G ↦
      {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0}))) π)
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro U ⟨a, rfl⟩ hπ
  exact h a hπ

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Consider a sequence of group actions on one complete complex Hilbert space and a
limiting action. If [all their operators are unitary](hyp:hU), [every vector orbit is
continuous](hyp:hcont), [the sequence converges to the limiting action on every group
element and vector](hyp:hR), [each action in the sequence is irreducible](hyp:hirr), and
[every full group C*-algebra element acting nontrivially at a target unitary-dual class
also acts nontrivially in the limiting action](hyp:hsub), then [the irreducible classes
of the sequence converge to that target in the Fell topology](goal). -/
lemma groupDual_tendsto_of_operator_convergence
    (R : Option ℕ → G →* (E →L[ℂ] E))
    (hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1)
    (hcont : ∀ i ξ, Continuous (fun g ↦ R i g ξ))
    (hR : ∀ g ξ, Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)))
    (hirr : ∀ n, (operatorRepresentationOn G E (R (some n)) (hU (some n))
      (hcont (some n))).IsIrreducible)
    (π : UnitaryDual G)
    (hsub : ∀ a : GroupAlgebra G, (groupIntegratedRepresentation G (Quotient.out π).1).ρ a ≠ 0 →
      (groupIntegratedRepresentation G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none))).ρ a ≠ 0) :
    Tendsto (fun n ↦ Quotient.mk _
      ⟨operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n)), hirr n⟩)
      atTop (𝓝 π) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  apply groupDual_tendsto_of_eventually_nonzero G
  intro a ha
  have hlimne := hsub a ha
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E,
      (groupIntegratedRepresentation G
        (operatorRepresentationOn G E (R none) (hU none) (hcont none))).ρ a ξ ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    apply hlimne
    apply ContinuousLinearMap.ext
    intro ξ
    exact hn ξ
  let η : E := (groupIntegratedRepresentation G
    (operatorRepresentationOn G E (R none) (hU none) (hcont none))).ρ a ξ
  have hcoefne : ⟪η, η⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
  have hcoef := integratedOperatorOn_full_coefficient_tendsto G E R hU hcont hR a ξ η
  have hevent : ∀ᶠ n in atTop,
      ⟪η, (groupIntegratedRepresentation G
        (operatorRepresentationOn G E (R (some n)) (hU (some n)) (hcont (some n)))).ρ a ξ⟫_ℂ ≠ 0 :=
    hcoef (isOpen_compl_singleton.mem_nhds hcoefne)
  filter_upwards [hevent] with n hn
  apply (groupKernelOpen_mk_iff G _ a).mpr
  intro hz
  apply hn
  rw [hz]
  change ⟪η, (0 : E)⟫_ℂ = 0
  simp

end Papers.PedersenFellMooreRanks
