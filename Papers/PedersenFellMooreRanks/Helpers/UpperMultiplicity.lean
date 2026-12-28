module
public import Papers.PedersenFellMooreRanks.Helpers.Representations
public import Toolkit.Foundations.Operator.KadisonTransitivity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Real.Basic

/-!
# Upper multiplicity from pure-state vector approximation

For a pure state represented by a unit vector in an irreducible Hilbert representation, a
weak-star zero-neighborhood is specified by finitely many algebra elements and a positive
tolerance. For an irreducible representation ρ, d(ρ, φ, N) is the supremum in ℕ∞ of
cardinalities of finite orthonormal families of unit vectors whose vector states lie in φ + N.

The local limsup at π is encoded as the infimum over open neighborhoods U of π in the
representation dual of the supremum of d(ρ, φ, N) for ρ in U. Upper multiplicity is then the
infimum over weak-star neighborhoods N. The source definition fixes a pure state associated
with the target irreducible representation. Independence from that choice is a separate theorem,
`upperMultiplicityOfPureState_eq_of_unitary`, proved below from Kadison's transitivity theorem; it
is not built into this definition. Finite test sets and `Fin n` families give a concrete
weak-star neighborhood basis and finite orthonormal approximants.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

/-- For [a Hilbert-space representation](hyp:π), [a vector in its space](hyp:ξ), and
[an algebra element](hyp:a), the [vector-state value](goal) is the inner product of the
vector with its image under the represented element.

The inner product convention is linear in its second argument. -/
noncomputable def vectorStateValue {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) : ℂ :=
  ⟪ξ, π.ρ a ξ⟫_ℂ

/-- [The real part of a vector-state value on an element's adjoint times itself is
nonnegative](goal). -/
theorem vectorStateValue_star_mul_self_nonneg {A : Type u}
    [NonUnitalCStarAlgebra A] (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (a : A) :
    0 ≤ (vectorStateValue π ξ (star a * a)).re := by
  change 0 ≤ (⟪ξ, π.ρ (star a * a) ξ⟫_ℂ).re
  rw [map_mul, map_star]
  change 0 ≤ (⟪ξ, (π.ρ a).adjoint (π.ρ a ξ)⟫_ℂ).re
  have hadj : ⟪ξ, (π.ρ a).adjoint (π.ρ a ξ)⟫_ℂ =
      ⟪π.ρ a ξ, π.ρ a ξ⟫_ℂ := by
    exact @ContinuousLinearMap.adjoint_inner_right ℂ π.H π.H
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance (π.ρ a) ξ (π.ρ a ξ)
  rw [hadj]
  exact inner_self_nonneg (𝕜 := ℂ) (x := π.ρ a ξ)

/-- A representative of a pure state, given by a unit vector in an irreducible representation.
The state is the coefficient functional of that vector. -/
structure PureStateRepresentative (A : Type u) [NonUnitalCStarAlgebra A] where
  representation : IrreducibleHilbertRepresentation.{u, v} A
  vector : representation.1.H
  vector_norm : ‖vector‖ = 1

namespace PureStateRepresentative

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a pure-state representative](hyp:φ) and [an algebra element](hyp:a), the
[pure-state value](goal) is the vector-state value of that representative at the element. -/
noncomputable def value (φ : PureStateRepresentative.{u, v} A) (a : A) : ℂ :=
  vectorStateValue φ.representation.1 φ.vector a

/-- [The real part of the represented pure state's value on an element's adjoint times
itself is nonnegative](goal). -/
theorem star_mul_self_nonneg (φ : PureStateRepresentative.{u, v} A) (a : A) :
    0 ≤ (φ.value (star a * a)).re :=
  vectorStateValue_star_mul_self_nonneg φ.representation.1 φ.vector a

/-- For [a pure-state representative](hyp:φ), its [dual point](goal) is the unitary-equivalence
class of its irreducible representation. -/
def dualPoint (φ : PureStateRepresentative.{u, v} A) : AlgebraDual.{u, v} A :=
  Quotient.mk (irreducibleRepresentationSetoid A) φ.representation

end PureStateRepresentative

/-- A basic weak-star zero-neighborhood, recorded by a finite test set and a positive tolerance. -/
structure PureStateNeighborhood (A : Type u) where
  tests : Finset A
  tolerance : ℝ
  tolerance_pos : 0 < tolerance

/-- For [a target pure-state representative](hyp:φ), [a weak-star neighborhood specified by
tests and tolerance](hyp:N), [an irreducible representation](hyp:σ), and [a family size](hyp:n),
[orthogonal approximation](goal) means there is a family of that size whose vectors
[each have norm one](step:1), [are pairwise orthogonal](step:2), and
[have vector-state values differing from the target by less than the tolerance on every
test element](step:3). -/
def PureStateOrthogonalApproximation {A : Type u} [NonUnitalCStarAlgebra A]
    (φ : PureStateRepresentative.{u, v} A) (N : PureStateNeighborhood A)
    (σ : IrreducibleHilbertRepresentation.{u, v} A) (n : ℕ) : Prop :=
  ∃ vectors : Fin n → σ.1.H,
    (∀ i, ‖vectors i‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪vectors i, vectors j⟫_ℂ = 0) ∧
    (∀ i a, a ∈ N.tests →
      ‖φ.value a - vectorStateValue σ.1 (vectors i) a‖ < N.tolerance)

/-- If [a unitary map intertwines the two representations on every algebra element and
vector](hyp:hU), then [the vector-state value of a transported vector equals its original
vector-state value at every algebra element](goal). -/
theorem vectorStateValue_eq_of_intertwining {A : Type u} [NonUnitalCStarAlgebra A]
    {π σ : HilbertRepresentation.{u, v} A} (U : π.H ≃ₗᵢ[ℂ] σ.H)
    (hU : ∀ a : A, ∀ x : π.H, U (π.ρ a x) = σ.ρ a (U x))
    (x : π.H) (a : A) :
    vectorStateValue σ (U x) a = vectorStateValue π x a := by
  change ⟪U x, σ.ρ a (U x)⟫_ℂ = ⟪x, π.ρ a x⟫_ℂ
  calc
    ⟪U x, σ.ρ a (U x)⟫_ℂ = ⟪U x, U (π.ρ a x)⟫_ℂ := by rw [hU]
    _ = ⟪x, π.ρ a x⟫_ℂ := U.inner_map_map x _

/-- If [two irreducible representations are unitarily equivalent](hyp:hστ), then
[a family of the given size approximating the target pure state within the specified
weak-star neighborhood exists in one representation exactly when it exists in the other](goal). -/
theorem pureStateOrthogonalApproximation_iff_of_unitary {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) {σ τ : IrreducibleHilbertRepresentation.{u, v} A}
    (hστ : σ.1.UnitaryEquivalent τ.1) (n : ℕ) :
    PureStateOrthogonalApproximation φ N σ n ↔
      PureStateOrthogonalApproximation φ N τ n := by
  rcases hστ with ⟨U, hU⟩
  have hsymmetric : τ.1.UnitaryEquivalent σ.1 :=
    HilbertRepresentation.unitaryEquivalent_symm ⟨U, hU⟩
  rcases hsymmetric with ⟨V, hV⟩
  constructor
  · rintro ⟨vectors, hnorm, horth, happ⟩
    refine ⟨fun i => U (vectors i), ?_, ?_, ?_⟩
    · intro i
      simpa using hnorm i
    · intro i j hij
      simpa [U.inner_map_map] using horth i j hij
    · intro i a ha
      have hcoeff := vectorStateValue_eq_of_intertwining
        (π := σ.1) (σ := τ.1) U hU (vectors i) a
      rw [hcoeff]
      exact happ i a ha
  · rintro ⟨vectors, hnorm, horth, happ⟩
    refine ⟨fun i => V (vectors i), ?_, ?_, ?_⟩
    · intro i
      simpa using hnorm i
    · intro i j hij
      simpa [V.inner_map_map] using horth i j hij
    · intro i a ha
      have hcoeff := vectorStateValue_eq_of_intertwining
        (π := τ.1) (σ := σ.1) V hV (vectors i) a
      rw [hcoeff]
      exact happ i a ha

/-- For [a target pure-state representative](hyp:φ), [a weak-star neighborhood](hyp:N), and
[an approximating irreducible representation](hyp:σ), the [approximation dimension](goal) is
the supremum of the sizes of finite orthonormal families whose vector states approximate
the target within that neighborhood, allowing infinity. -/
noncomputable def pureStateApproximationDimension {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) (σ : IrreducibleHilbertRepresentation.{u, v} A) : ℕ∞ := by
  classical
  exact ⨆ n : ℕ,
    if PureStateOrthogonalApproximation φ N σ n then (n : ℕ∞) else 0

/-- [The approximation dimension in the target pure state's own representation is at least
one for every specified weak-star neighborhood](goal). -/
theorem one_le_pureStateApproximationDimension {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) :
    1 ≤ pureStateApproximationDimension φ N φ.representation := by
  unfold pureStateApproximationDimension
  apply le_iSup_of_le 1
  have happrox :
      PureStateOrthogonalApproximation φ N φ.representation 1 := by
    refine ⟨fun _ => φ.vector, ?_, ?_, ?_⟩
    · intro i
      exact φ.vector_norm
    · intro i j hij
      have hij' : i = j := Subsingleton.elim _ _
      exact (hij hij').elim
    · intro i a ha
      simpa [PureStateRepresentative.value] using N.tolerance_pos
  simp [happrox]

/-- If [two irreducible representations are unitarily equivalent](hyp:hστ), then
[their approximation dimensions for the same target pure state and weak-star neighborhood
are equal](goal). -/
theorem pureStateApproximationDimension_eq_of_unitary {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) {σ τ : IrreducibleHilbertRepresentation.{u, v} A}
    (hστ : σ.1.UnitaryEquivalent τ.1) :
    pureStateApproximationDimension φ N σ =
      pureStateApproximationDimension φ N τ := by
  unfold pureStateApproximationDimension
  apply iSup_congr
  intro n
  by_cases hσ : PureStateOrthogonalApproximation φ N σ n
  · have hτ : PureStateOrthogonalApproximation φ N τ n :=
      (pureStateOrthogonalApproximation_iff_of_unitary φ N hστ n).mp hσ
    simp [hσ, hτ]
  · have hτ : ¬ PureStateOrthogonalApproximation φ N τ n := by
      intro hτ
      exact hσ ((pureStateOrthogonalApproximation_iff_of_unitary φ N hστ n).mpr hτ)
    simp [hσ, hτ]

/-- For [a target pure-state representative](hyp:φ), [a weak-star neighborhood](hyp:N), and
[a point of the representation dual](hyp:ρ), the [dual approximation dimension](goal) is
the approximation dimension computed using any irreducible representative of that point. -/
noncomputable def pureStateDualDimension {A : Type u} [NonUnitalCStarAlgebra A]
    (φ : PureStateRepresentative.{u, v} A) (N : PureStateNeighborhood A)
    (ρ : AlgebraDual.{u, v} A) : ℕ∞ :=
  Quotient.lift (fun σ : IrreducibleHilbertRepresentation.{u, v} A =>
      pureStateApproximationDimension φ N σ)
    (by
      intro σ τ hστ
      exact pureStateApproximationDimension_eq_of_unitary φ N hστ) ρ

/-- [The dual approximation dimension at the target pure state's own dual point is at least
one for every specified weak-star neighborhood](goal). -/
theorem one_le_pureStateDualDimension_at_target {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) :
    1 ≤ pureStateDualDimension φ N φ.dualPoint := by
  simpa [PureStateRepresentative.dualPoint, pureStateDualDimension] using
    one_le_pureStateApproximationDimension φ N

/-- For [a point of the unitary-equivalence dual](hyp:π), an [open neighborhood](goal) is a
subset of the dual that [is open](step:1) and [contains that point](step:2). -/
abbrev DualOpenNeighborhood {A : Type u} [NonUnitalCStarAlgebra A]
    (π : AlgebraDual.{u, v} A) :=
  {U : Set (AlgebraDual.{u, v} A) // IsOpen U ∧ π ∈ U}

/-- For [a target pure-state representative](hyp:φ) and [a weak-star neighborhood](hyp:N),
the [local upper limit of approximation dimensions](goal) is the infimum, over open
neighborhoods of the target dual point, of the supremum of dual approximation dimensions
within each neighborhood. -/
noncomputable def pureStateNeighborhoodLimsup {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) : ℕ∞ := by
  classical
  exact ⨅ U : DualOpenNeighborhood (A := A) φ.dualPoint,
    ⨆ ρ : AlgebraDual.{u, v} A,
      if ρ ∈ U.1 then pureStateDualDimension φ N ρ else 0

/-- [The local upper limit of approximation dimensions at the target pure state's dual point
is at least one for every specified weak-star neighborhood](goal). -/
theorem one_le_pureStateNeighborhoodLimsup {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A)
    (N : PureStateNeighborhood A) :
    1 ≤ pureStateNeighborhoodLimsup φ N := by
  classical
  unfold pureStateNeighborhoodLimsup
  apply le_iInf
  intro U
  apply le_iSup_of_le φ.dualPoint
  rw [if_pos U.2.2]
  exact one_le_pureStateDualDimension_at_target φ N

/-- For [a pure-state representative](hyp:φ), its [upper multiplicity](goal) is the infimum
over weak-star neighborhoods of the local upper limits of approximation dimensions. -/
noncomputable def upperMultiplicityOfPureState {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A) : ℕ∞ :=
  ⨅ N : PureStateNeighborhood A, pureStateNeighborhoodLimsup φ N

/-- [The upper multiplicity of every pure-state representative is at least one](goal). -/
theorem one_le_upperMultiplicityOfPureState {A : Type u}
    [NonUnitalCStarAlgebra A] (φ : PureStateRepresentative.{u, v} A) :
    1 ≤ upperMultiplicityOfPureState φ := by
  unfold upperMultiplicityOfPureState
  exact le_iInf fun N => one_le_pureStateNeighborhoodLimsup φ N

/-- [Every nontrivial real normed vector space contains a vector of norm one](goal). -/
theorem exists_unit_vector_of_nontrivial (H : Type v) [NormedAddCommGroup H]
    [NormedSpace ℝ H] [Nontrivial H] : ∃ ξ : H, ‖ξ‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  refine ⟨(‖ξ‖⁻¹ : ℝ) • ξ, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (inv_pos.mpr hnorm))]
  simpa [hnorm.ne'] using (inv_mul_cancel₀ (ne_of_gt hnorm))

/-- For [an irreducible representation](hyp:π), the [chosen pure-state representative](goal)
is obtained by [using the nontriviality of its Hilbert space](step:1),
[establishing the existence of a unit vector](step:2), and
[pairing a chosen such vector with the original representation](step:3). -/
noncomputable def canonicalPureStateRepresentative {A : Type u}
    [NonUnitalCStarAlgebra A] (π : IrreducibleHilbertRepresentation.{u, v} A) :
    PureStateRepresentative.{u, v} A := by
  letI : Nontrivial π.1.H := π.2.1
  let h := exists_unit_vector_of_nontrivial π.1.H
  exact ⟨π, Classical.choose h, Classical.choose_spec h⟩

/-- [An irreducible Hilbert-space representation](hyp:π) [is nonzero and has no proper closed
invariant subspaces](goal). -/
theorem isIrreducibleAction_of_irreducible {A : Type u} [NonUnitalCStarAlgebra A]
    (π : IrreducibleHilbertRepresentation.{u, v} A) :
    Toolkit.Foundations.Operator.IsIrreducibleAction π.1.ρ := by
  refine ⟨?_, fun V hV h ↦ π.2.2 V hV h⟩
  by_contra hcon
  push Not at hcon
  have := π.2.1
  have h1 : (⨆ a : A, LinearMap.range (π.1.ρ a).toLinearMap) = ⊥ := by
    simp [hcon]
  have h2 := π.1.nondegenerate
  rw [h1, IsClosed.submodule_topologicalClosure_eq (by simp)] at h2
  exact bot_ne_top h2

/-- [For pure states φ and ψ represented by unit vectors in equivalent irreducible
representations](hyp:h) and [a weak-star neighborhood N](hyp:N), [there is a weak-star neighborhood
N' such that every orthonormal family approximating φ within N' gives an orthonormal family of the
same size in the same representation approximating ψ within N](goal). By Kadison's transitivity
theorem ψ is the conjugate of φ by a unitary element u of the unitisation, and the new family is the
image of the old one under u. -/
theorem exists_neighborhood_of_unitaryEquivalent {A : Type u} [NonUnitalCStarAlgebra A]
    (φ ψ : PureStateRepresentative.{u, v} A)
    (h : φ.representation.1.UnitaryEquivalent ψ.representation.1) (N : PureStateNeighborhood A) :
    ∃ N' : PureStateNeighborhood A, ∀ (σ : IrreducibleHilbertRepresentation.{u, v} A) (n : ℕ),
      PureStateOrthogonalApproximation φ N' σ n → PureStateOrthogonalApproximation ψ N σ n := by
  classical
  obtain ⟨U, hU⟩ := h
  obtain ⟨u, hu⟩ := (isIrreducibleAction_of_irreducible
    ψ.representation).exists_unitary_unitization_apply_eq (ξ := U φ.vector) (η := ψ.vector)
    ((U.norm_map _).trans φ.vector_norm) ψ.vector_norm
  have hval (a : A) :
      ψ.value a = φ.value (Toolkit.Foundations.Operator.conjugateByUnitary u a) := by
    change ⟪ψ.vector, ψ.representation.1.ρ a ψ.vector⟫_ℂ = _
    rw [← hu, Toolkit.Foundations.Operator.inner_starLift_apply]
    exact vectorStateValue_eq_of_intertwining U hU φ.vector _
  refine ⟨⟨N.tests.image (Toolkit.Foundations.Operator.conjugateByUnitary u), N.tolerance,
    N.tolerance_pos⟩, fun σ n ↦ ?_⟩
  rintro ⟨x, hx1, hx2, hx3⟩
  refine ⟨fun i ↦ Unitization.starLift σ.1.ρ u (x i), fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i a ha ↦ ?_⟩
  · rw [@norm_eq_sqrt_re_inner ℂ, Toolkit.Foundations.Operator.inner_starLift_starLift,
      ← @norm_eq_sqrt_re_inner ℂ, hx1]
  · rw [Toolkit.Foundations.Operator.inner_starLift_starLift, hx2 i j hij]
  · rw [hval, vectorStateValue, Toolkit.Foundations.Operator.inner_starLift_apply]
    exact hx3 i _ (Finset.mem_image_of_mem _ ha)

/-- [If two pure states are represented by unit vectors in equivalent irreducible
representations](hyp:h), then [the upper multiplicity of the first is at most that of the
second](goal). -/
theorem upperMultiplicityOfPureState_le_of_unitary {A : Type u}
    [NonUnitalCStarAlgebra A] (φ ψ : PureStateRepresentative.{u, v} A)
    (h : φ.representation.1.UnitaryEquivalent ψ.representation.1) :
    upperMultiplicityOfPureState φ ≤ upperMultiplicityOfPureState ψ := by
  classical
  have hpoint : φ.dualPoint = ψ.dualPoint := Quotient.sound h
  refine le_iInf fun N ↦ ?_
  obtain ⟨N', hN'⟩ := exists_neighborhood_of_unitaryEquivalent φ ψ h N
  refine (iInf_le _ N').trans (le_iInf fun U ↦ ?_)
  refine (iInf_le _ ⟨U.1, U.2.1, by rw [hpoint]; exact U.2.2⟩).trans (iSup_mono fun ρ ↦ ?_)
  by_cases hρ : ρ ∈ U.1
  · rw [if_pos hρ, if_pos hρ]
    induction ρ using Quotient.inductionOn with
    | h σ =>
      refine iSup_mono fun n ↦ ?_
      by_cases hn : PureStateOrthogonalApproximation φ N' σ n
      · rw [if_pos hn, if_pos (hN' σ n hn)]
      · rw [if_neg hn]
        exact zero_le
  · rw [if_neg hρ, if_neg hρ]

/-- **State independence of upper multiplicity**: [if two pure states are represented by unit
vectors in equivalent irreducible representations](hyp:h), then [their upper multiplicities
agree](goal) (Archbold, Upper and lower multiplicity for irreducible representations of C*-algebras,
Proc. London Math. Soc. 69 (1994), Lemma 2.1). -/
theorem upperMultiplicityOfPureState_eq_of_unitary {A : Type u}
    [NonUnitalCStarAlgebra A] (φ ψ : PureStateRepresentative.{u, v} A)
    (h : φ.representation.1.UnitaryEquivalent ψ.representation.1) :
    upperMultiplicityOfPureState φ = upperMultiplicityOfPureState ψ :=
  (upperMultiplicityOfPureState_le_of_unitary φ ψ h).antisymm
    (upperMultiplicityOfPureState_le_of_unitary ψ φ
      (HilbertRepresentation.unitaryEquivalent_symm h))

/-- For [an irreducible representation](hyp:π), its [upper multiplicity](goal) is the upper
multiplicity of its chosen unit-vector pure-state representative.

The state-independence theorem above ensures that every such choice gives the same value. -/
noncomputable def upperMultiplicity {A : Type u} [NonUnitalCStarAlgebra A]
    (π : IrreducibleHilbertRepresentation.{u, v} A) : ℕ∞ :=
  upperMultiplicityOfPureState (canonicalPureStateRepresentative π)

/-- [The upper multiplicity of every irreducible representation is at least one](goal). -/
theorem one_le_upperMultiplicity {A : Type u} [NonUnitalCStarAlgebra A]
    (π : IrreducibleHilbertRepresentation.{u, v} A) : 1 ≤ upperMultiplicity π := by
  unfold upperMultiplicity
  exact one_le_upperMultiplicityOfPureState (canonicalPureStateRepresentative π)

/-- If [two irreducible representations are unitarily equivalent](hyp:h), then
[their upper multiplicities are equal](goal). -/
theorem upperMultiplicity_eq_of_unitary {A : Type u} [NonUnitalCStarAlgebra A]
    {π σ : IrreducibleHilbertRepresentation.{u, v} A}
    (h : π.1.UnitaryEquivalent σ.1) : upperMultiplicity π = upperMultiplicity σ := by
  unfold upperMultiplicity
  exact upperMultiplicityOfPureState_eq_of_unitary
    (canonicalPureStateRepresentative π) (canonicalPureStateRepresentative σ)
    (by simpa [canonicalPureStateRepresentative] using h)

end Papers.PedersenFellMooreRanks

