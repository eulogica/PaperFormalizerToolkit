module
public import Papers.PedersenFellMooreRanks.Helpers.Restriction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pure coefficient weak containment and C-star kernels

The coefficient predicate uses genuine diagonal matrix coefficients and uniform approximation
on every compact set by finite sums from the given family. It does not mention C-star algebras.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

universe u

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For [a locally compact Hausdorff topological group G](hyp:G),
[a unitary representation π](hyp:π), and [a family S of unitary representations](hyp:S),
[coefficient weak containment](goal) means that every diagonal coefficient of π can be
approximated uniformly on each compact subset, to any positive error, by a finite sum of
diagonal coefficients from S: [all representations in the sum belong to S](step:1), and
[vectors can be chosen so that the error is everywhere less than the prescribed
tolerance](step:2).

The finite sum may be empty, so the empty family and zero representation are retained. -/
def groupCoefficientWeaklyContainedInFamily (π : GroupUnitaryRepresentation G)
    (S : Set (GroupUnitaryRepresentation G)) : Prop :=
  ∀ ξ : π.H, ∀ Q : Set G, IsCompact Q → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (σ : Fin n → GroupUnitaryRepresentation G),
      (∀ j, σ j ∈ S) ∧ ∃ η : ∀ j, (σ j).H,
        ∀ g ∈ Q,
          ‖⟪ξ, π.op g ξ⟫_ℂ - ∑ j : Fin n, ⟪η j, (σ j).op g (η j)⟫_ℂ‖ < ε

/-- For [a locally compact Hausdorff topological group G](hyp:G),
[a unitary representation π](hyp:π), and [a family S of unitary representations](hyp:S),
[kernel weak containment](goal) means that the kernel of the integrated representation of π
contains the intersection of the kernels of the integrated representations from S. -/
def groupKernelWeaklyContainedInFamily (π : GroupUnitaryRepresentation G)
    (S : Set (GroupUnitaryRepresentation G)) : Prop :=
  HilbertRepresentation.WeaklyContained (groupIntegratedRepresentation G π)
    ((fun σ ↦ groupIntegratedRepresentation G σ) '' S)

/-- Dixmier (1977), 18.1.3 and Proposition 18.1.4, printed p.353, with Theorem 3.4.4,
printed p.77, explicitly states this equivalence for an arbitrary representation and a set
of representations. Bekka–de la Harpe–Valette F.1.1 and F.4.4 give the corresponding
coefficient definition and pairwise kernel theorem. The proof is
`CoefficientApproximation.kernel_le_iff_approximation`: [the coefficient and the kernel forms of
weak containment of a unitary representation in a family agree](goal). -/
-- @node: helper:dixmier-coefficient-kernel-weak-containment
theorem dixmier_coefficient_kernel_weakContainment_source
    (π : GroupUnitaryRepresentation G) (S : Set (GroupUnitaryRepresentation G)) :
    groupCoefficientWeaklyContainedInFamily G π S ↔
      groupKernelWeaklyContainedInFamily G π S := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let τ (i : S) : GroupUnitaryRepresentation G := i.1
  have h1 := CoefficientApproximation.kernel_le_iff_approximation τ π
  constructor
  · intro h a ha
    refine h1.mpr (fun ξ Q hQ ε hε ↦ ?_) a fun i ↦ ha _ ⟨i.1, i.2, rfl⟩
    obtain ⟨n, σ, hσ, η, hη⟩ := h ξ Q hQ ε hε
    exact ⟨n, fun j ↦ ⟨σ j, hσ j⟩, η, hη⟩
  · intro h ξ Q hQ ε hε
    obtain ⟨n, i, η, hη⟩ := h1.mp (fun a ha ↦ h a (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact ha ⟨σ, hσ⟩)) ξ Q hQ ε hε
    exact ⟨n, fun j ↦ (i j).1, fun j ↦ (i j).2, η, hη⟩

-- keep: Preserve groupWeaklyContained_iff_coefficientApproximation as a public construction or compatibility law of the actual CoefficientKernelWeakContainment background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- [A unitary representation π of G is weakly contained in a set X of irreducible
equivalence classes if and only if each diagonal coefficient of π can be approximated
uniformly on compact subsets, to any positive error, by finite sums of diagonal coefficients
of the chosen representatives of classes in X](goal). -/
theorem groupWeaklyContained_iff_coefficientApproximation
    (π : GroupUnitaryRepresentation G) (X : Set (UnitaryDual G)) :
    groupWeaklyContained G π X ↔
      groupCoefficientWeaklyContainedInFamily G π
        ((fun q : UnitaryDual G ↦ (Quotient.out q).1) '' X) := by
  have h := (dixmier_coefficient_kernel_weakContainment_source G π
    ((fun q : UnitaryDual G ↦ (Quotient.out q).1) '' X)).symm
  simpa only [groupKernelWeaklyContainedInFamily, groupWeaklyContained, Set.image_image,
    Function.comp_def] using h

-- @node: lem:bekka-coefficient-kernel-weak-containment
/-- For [a locally compact Hausdorff topological group G](hyp:G),
[the coefficient–kernel equivalence assertion](goal) says that, for every unitary
representation and every family of unitary representations of G, uniform approximation of
diagonal coefficients on compact subsets by finite sums from the family is equivalent to
the integrated representation's kernel containing the intersection of the family's
integrated kernels. -/
def coefficientKernelWeakContainmentStatement : Sort 0 :=
  ∀ (π : GroupUnitaryRepresentation G) (S : Set (GroupUnitaryRepresentation G)),
    groupCoefficientWeaklyContainedInFamily G π S ↔ groupKernelWeaklyContainedInFamily G π S

-- keep: Preserve coefficientKernelWeakContainment_holds as the proved inhabitant of the retained pinned-reading API in CoefficientKernelWeakContainment; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [For every unitary representation of G and every family of unitary representations
of G, coefficient weak containment in that family is equivalent to containment of the
intersection of the family's integrated kernels in the representation's integrated
kernel](goal). -/
theorem coefficientKernelWeakContainment_holds : coefficientKernelWeakContainmentStatement G := by
  intro π S
  exact dixmier_coefficient_kernel_weakContainment_source G π S

end Papers.PedersenFellMooreRanks
