module
public import Papers.PedersenFellMooreRanks.Helpers.DualTopology
public import Papers.PedersenFellMooreRanks.Helpers.LiminaryDuals
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeights
public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicity
public import Papers.LiminaryCharacterization20261113.Helpers.PositiveLifts
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Dimension and positive-element weights
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Set
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A] -- @realizes A(complex nonunital C-star algebra)

/-- For [a complex C-star algebra](hyp:A), its [unitary dual](goal) is the space of
irreducible Hilbert-space representations identified up to unitary equivalence. -/
abbrev AlgebraUnitaryDual := AlgebraDual.{u, u} A
  -- @realizes \widehat{A}(irreducibles modulo unitary equivalence)

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [selected representation](goal) is a chosen irreducible representative of that point. -/
noncomputable def selectedAlgebraRepresentation (t : AlgebraDual.{u, u} A) :=
  Quotient.out t -- @realizes \pi(chosen irreducible Hilbert representation)

/-- For [a complex C-star algebra](hyp:A) and [an irreducible representation of it](hyp:π),
the [representation Hilbert space](goal) is the Hilbert space on which it acts. -/
abbrev representationHilbertSpace (π : IrreducibleHilbertRepresentation.{u, u} A) :=
  π.1.H -- @realizes \Hspace_\pi(complex Hilbert carrier)

/-- For [a complex C-star algebra](hyp:A) and [an irreducible representation of it](hyp:π),
the [representation class](goal) is its unitary-equivalence class in the unitary dual. -/
def algebraRepresentationClass (π : IrreducibleHilbertRepresentation.{u, u} A) :
    AlgebraDual.{u, u} A := Quotient.mk _ π -- @realizes [\pi](unitary equivalence class)

/-- For [a complex C-star algebra](hyp:A), [an element](hyp:a) is [positive](goal) if it
can be written as the adjoint of some element multiplied by that element. -/
def IsPositive (a : A) : Prop := ∃ b : A, a = star b * b -- @realizes a(positive element)

/-- [A complex C-star algebra](hyp:A) is [Type I](goal) if the image of every irreducible
Hilbert-space representation contains every compact operator on its representation space. -/
def IsTypeIAlgebra : Prop := ∀ π : IrreducibleHilbertRepresentation.{u, u} A,
  ∀ T : π.1.H →L[ℂ] π.1.H, IsCompactOperator T → ∃ a : A, π.1.ρ a = T

/-- [A complex C-star algebra](hyp:A) is [preliminary](goal) if every irreducible
Hilbert-space representation of it is finite-dimensional. -/
def IsPreliminaryAlgebra : Prop :=
  ∀ π : IrreducibleHilbertRepresentation.{u, u} A, FiniteDimensional ℂ π.1.H

variable {A} in
/-- [The two papers have the same notion of a type I algebra](goal). -/
lemma isTypeI_iff_isTypeIAlgebra :
    LiminaryCharacterization20261113.IsTypeI A ↔ IsTypeIAlgebra A :=
  ⟨fun h π ↦ h π.toLiminary, fun h π ↦ h (.ofLiminary π)⟩

variable {A} in
/-- [The dimension weight of the liminary paper is finite exactly when every irreducible
representation is finite-dimensional](goal). -/
lemma finiteWeight_iff_isPreliminaryAlgebra :
    LiminaryCharacterization20261113.FiniteWeight
      (LiminaryCharacterization20261113.dimensionWeight A) ↔
      IsPreliminaryAlgebra A := by
  constructor
  · intro h π
    by_contra hπ
    refine h (Quotient.mk _ π.toLiminary) ?_
    change LiminaryCharacterization20261113.Helpers.hilbertDimension π.1.H = ⊤
    exact if_neg hπ
  · intro h t
    induction t using Quotient.inductionOn with
    | h π =>
      have := h (.ofLiminary π)
      change LiminaryCharacterization20261113.Helpers.hilbertDimension π.H ≠ ⊤
      rw [LiminaryCharacterization20261113.Helpers.hilbertDimension,
        if_pos (show FiniteDimensional ℂ π.H from this)]
      exact ENat.natCast_ne_top _

/-- [A C*-algebra whose irreducible representations are all finite-dimensional](hyp:hA) [is of type
I](goal): Blackadar, *Operator Algebras* (2006), IV.1.3.3(ii), DOI 10.1007/3-540-28517-2. A
finite-dimensional irreducible representation is surjective onto the operators on its space. -/
-- @node: helper:blackadar-finite-irreducibles-liminal
theorem blackadar_finiteIrreducibles_are_liminal {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : IsPreliminaryAlgebra A) : IsTypeIAlgebra A :=
  isTypeI_iff_isTypeIAlgebra.mp (LiminaryCharacterization20261113.isTypeI_of_finiteWeight
    (finiteWeight_iff_isPreliminaryAlgebra.mpr hA))

/-- For [a complex C-star algebra](hyp:A), the [separable Type I property](goal) means
that [the algebra is separable](step:1) and [it is Type I](step:2). -/
def IsSeparableTypeIAlgebra : Prop := TopologicalSpace.SeparableSpace A ∧ IsTypeIAlgebra A

namespace Assumptions
-- @node: helper:legacy-pin-26
/-- For [a complex C-star algebra](hyp:A), the [legacy weight-context assumption](goal)
requires the algebra to be separable and Type I. -/
def pin_26 : Prop := IsSeparableTypeIAlgebra A -- @realizes A(separable Type I weight context)
end Assumptions

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [algebra dimension at that point](goal) is the dimension of a chosen representative's
Hilbert space, recorded as infinity when it is not finite-dimensional. -/
noncomputable def algebraDimension (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  HilbertRepresentation.hilbertDimension (Quotient.out t).1.H

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [natural-number algebra dimension](goal) is the representation dimension when finite,
and zero when the dimension is infinite. -/
noncomputable def naturalAlgebraDimension (t : AlgebraDual.{u, u} A) : ℕ :=
  (algebraDimension A t).toNat

-- @node: def:definition-5
/-- For [a complex C-star algebra](hyp:A) that [is separable and has only finite-dimensional
irreducible representations](hyp:_hA), its [Pedersen weight](goal) at [a point of the unitary
dual](hyp:t) is the natural-number dimension of that representation class. -/
noncomputable def pedersenWeight
    (_hA : TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A)
    (t : AlgebraDual.{u, u} A) : ℕ :=
  naturalAlgebraDimension A t -- @realizes w_A(dimension on a separable preliminary algebra)

-- @node: def:definition-6
/-- For [a complex C-star algebra](hyp:A) that [is separable and has only finite-dimensional
irreducible representations](hyp:hA), the [Pedersen rank data](goal) are the order-rank data
associated with its dimension weight on the unitary dual. -/
noncomputable def algebraPedersenData
    (hA : TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A) :=
  orderRankData (pedersenWeight A hA)

/-- For [a complex C-star algebra](hyp:A) and [an element](hyp:a) that [is positive](hyp:_ha),
the [positive-element rank](goal) at [a point of the unitary dual](hyp:t) is the dimension of
the closure of the element's operator range in a chosen representative, allowing infinity. -/
noncomputable def positiveElementRank (a : A) (_ha : IsPositive A a)
    (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  (Quotient.out t).1.closedRangeDimension a

-- @node: def:wa
/-- For [a complex C-star algebra](hyp:A) that [is separable and Type I](hyp:_hA), and
[an element](hyp:a) that [is positive](hyp:ha), the [positive-element weight](goal) at
[a point of the unitary dual](hyp:t) is the dimension of its closed operator range,
allowing infinity. -/
noncomputable def positiveElementWeight (_hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  positiveElementRank A a ha t -- @realizes w_a(closed operator-range dimension)

namespace Assumptions
-- @node: ass:f-le-p-algebra
/-- For [a complex C-star algebra](hyp:A), the [algebraic assumption for the rank
comparison](goal) requires [separability](step:1) and [finite-dimensionality of every
irreducible representation](step:2). -/
def f_le_p_algebra : Prop := TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A
-- @node: helper:legacy-homogeneous-dimension-reading
/-- For [a family of complex C-star algebras](hyp:D), the [homogeneous-dimension
assumption](goal) requires each algebra to have a single dimension, possibly infinite,
shared by all of its irreducible representation classes. -/
def pin_14 {ι : Type*} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] : Prop :=
  ∀ i, ∃ d : ℕ∞, ∀ t : AlgebraDual.{u, u} (D i), algebraDimension (D i) t = d

-- @node: helper:legacy-pin-30-homogeneous-family
/-- For [a family of complex C-star algebras](hyp:D), the [legacy homogeneous-family
assumption](goal) requires the dimension of irreducible representations to be constant
within each algebra in the family. -/
def pin_30 {ι : Type*} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] : Prop :=
  pin_14 D
end Assumptions

-- @node: hilbertDimension_eq_of_linearEquiv
/-- Given [a complex-linear equivalence between two inner-product spaces](hyp:e),
[their dimensions agree, with every infinite dimension recorded as infinity](goal). -/
lemma hilbertDimension_eq_of_linearEquiv {H K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : H ≃ₗ[ℂ] K) :
    HilbertRepresentation.hilbertDimension H = HilbertRepresentation.hilbertDimension K := by
  classical
  have hfinite : FiniteDimensional ℂ H ↔ FiniteDimensional ℂ K :=
    ⟨fun _ ↦ e.finiteDimensional, fun _ ↦ e.symm.finiteDimensional⟩
  unfold HilbertRepresentation.hilbertDimension
  rw [hfinite, e.finrank_eq]

-- @node: closedRangeDimension_eq_of_unitaryEquivalent
/-- If [two representations are unitarily equivalent](hyp:h), then for any algebra element
[the closures of its operator ranges in those representations have equal dimension](goal). -/
lemma closedRangeDimension_eq_of_unitaryEquivalent
    {π σ : HilbertRepresentation.{u, u} A} (h : π.UnitaryEquivalent σ) (a : A) :
    π.closedRangeDimension a = σ.closedRangeDimension a := by
  obtain ⟨U, hU⟩ := h
  let P := LinearMap.range (π.ρ a).toLinearMap
  let Q := LinearMap.range (σ.ρ a).toLinearMap
  have hrange : P.map U.toLinearEquiv.toLinearMap = Q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨U z, (hU a z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨π.ρ a (U.symm z), ⟨U.symm z, rfl⟩, ?_⟩
      simpa using hU a (U.symm z)
  have hclosure : P.topologicalClosure.map U.toLinearEquiv.toLinearMap =
      Q.topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change U.toHomeomorph '' closure (P : Set π.H) = closure (Q : Set σ.H)
    rw [U.toHomeomorph.image_closure]
    exact congrArg closure (congrArg (fun S : Submodule ℂ σ.H ↦ (S : Set σ.H)) hrange)
  exact hilbertDimension_eq_of_linearEquiv
    (U.toLinearEquiv.ofSubmodules P.topologicalClosure Q.topologicalClosure hclosure)

-- @node: algebraDimension_eq
/-- For any irreducible representation, [the algebra dimension of its unitary-equivalence
class equals the dimension of its Hilbert space, allowing infinity](goal). -/
lemma algebraDimension_eq (π : IrreducibleHilbertRepresentation.{u, u} A) :
    algebraDimension A (Quotient.mk _ π) = HilbertRepresentation.hilbertDimension π.1.H := by
  have h : (Quotient.out (Quotient.mk (irreducibleRepresentationSetoid A) π)).1.UnitaryEquivalent
      π.1 := @Quotient.exact _ (irreducibleRepresentationSetoid A) _ _
        (Quotient.out_eq (Quotient.mk _ π))
  obtain ⟨U, _⟩ := h
  exact hilbertDimension_eq_of_linearEquiv U.toLinearEquiv

-- @node: positiveElementRank_eq
/-- If [an algebra element is positive](hyp:ha), then in any irreducible representation
[its rank at that representation's equivalence class equals the dimension of its closed
operator range in the representation](goal). -/
lemma positiveElementRank_eq (a : A) (ha : IsPositive A a)
    (π : IrreducibleHilbertRepresentation.{u, u} A) :
    positiveElementRank A a ha (Quotient.mk _ π) = π.1.closedRangeDimension a := by
  exact closedRangeDimension_eq_of_unitaryEquivalent A
    (@Quotient.exact _ (irreducibleRepresentationSetoid A) _ _
      (Quotient.out_eq (Quotient.mk _ π))) a

-- @node: positiveElementWeight_eq
/-- If [the algebra is separable and Type I](hyp:hA) and [an element is positive](hyp:ha),
then in any irreducible representation [the element's weight at that representation's
equivalence class equals the dimension of its closed operator range](goal). -/
lemma positiveElementWeight_eq (hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) (π :
  IrreducibleHilbertRepresentation.{u, u} A) :
    positiveElementWeight A hA a ha (Quotient.mk _ π) = π.1.closedRangeDimension a := by
  exact positiveElementRank_eq A a ha π

variable {A} in
/-- [The two papers have the same positive elements](goal). -/
lemma isPositive_iff_positive (a : A) :
    IsPositive A a ↔ LiminaryCharacterization20261113.Positive a := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := a)).symm

variable {A} in
/-- [The two papers assign the same dimension to a point of the dual](goal). -/
lemma representationDimension_dualToLiminary (t : AlgebraDual.{u, u} A) :
    LiminaryCharacterization20261113.dimensionWeight A (dualToLiminary A t) =
      algebraDimension A t := by
  induction t using Quotient.inductionOn with
  | h π => exact (algebraDimension_eq A π).symm

variable {A} in
/-- For [a positive element](hyp:ha), [the two papers assign the same rank to a point of the
dual](goal). -/
lemma elementWeight_dualToLiminary (a : A) (ha : IsPositive A a) (t : AlgebraDual.{u, u} A) :
    LiminaryCharacterization20261113.elementWeight a (dualToLiminary A t) =
      positiveElementRank A a ha t := by
  induction t using Quotient.inductionOn with
  | h π => exact (positiveElementRank_eq A a ha π).symm

variable {A} in
/-- [A function that satisfies the weight inequality on the spectrum of the liminary
paper](hyp:hw) [satisfies it on the dual of this paper](goal). -/
lemma weight_inequality_of_liminary {w : LiminaryCharacterization20261113.Spectrum A → ℕ∞}
    (hw : LiminaryCharacterization20261113.WeightInequality w) :
    Assumptions.weight_inequality (AlgebraDual.{u, u} A) (w ∘ dualToLiminary A) := by
  intro z
  refine le_trans ?_ (hw (dualToLiminary A ∘ z))
  refine iSup_le fun F ↦ ?_
  let g : sequenceLimits (AlgebraDual.{u, u} A) z ↪
      LiminaryCharacterization20261113.sequenceLimits (dualToLiminary A ∘ z) :=
    ⟨fun t ↦ ⟨dualToLiminary A t.1,
      ((dualHomeomorphLiminary A).continuous.tendsto t.1).comp t.2⟩,
      fun s t h ↦ Subtype.ext ((dualToLiminary A).injective (congrArg Subtype.val h))⟩
  refine le_iSup_of_le (F.map g) ?_
  rw [Finset.sum_map]
  rfl

variable {A} in
/-- For [finitely many points of the dual](hyp:F) [with finite-dimensional
representations](hyp:hF), [some positive element has full rank at each of them](goal). -/
lemma exists_full_rank_element (F : Finset (AlgebraDual.{u, u} A))
    (hF : ∀ t ∈ F, FiniteDimensional ℂ (Quotient.out t).1.H) :
    ∃ a : A, ∃ ha : IsPositive A a, ∀ t ∈ F,
      positiveElementRank A a ha t = algebraDimension A t := by
  classical
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have h1 (t : AlgebraDual.{u, u} A) : ∃ b : A, t ∈ F → (Quotient.out t).1.ρ b = 1 := by
    by_cases ht : t ∈ F
    · have := hF t ht
      have : FiniteDimensional ℂ (Quotient.out t).toLiminary.H := hF t ht
      obtain ⟨b, hb⟩ :=
        LiminaryCharacterization20261113.finiteDimensional_representation_surjective
          (Quotient.out t).toLiminary 1
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose b hb using h1
  let a := ∑ t ∈ F, star (b t) * b t
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun t _ ↦ star_mul_self_nonneg (b t)
  have ha : IsPositive A a := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha0
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have := hF t ht
  let π := (Quotient.out t).1
  have hinj : Function.Injective (π.ρ a) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : 0 ≤ ∑ s ∈ F.erase t, star (b s) * b s :=
      Finset.sum_nonneg fun s _ ↦ star_mul_self_nonneg (b s)
    have h3 : π.ρ a = 1 + ∑ s ∈ F.erase t, star (π.ρ (b s)) * π.ρ (b s) := by
      rw [show a = star (b t) * b t + ∑ s ∈ F.erase t, star (b s) * b s from
        (Finset.add_sum_erase F _ ht).symm, map_add, map_mul, map_star, hb t ht, map_sum]
      simp only [star_one, mul_one, map_mul, map_star]
    have h4 : (0 : ℝ) = ‖x‖ ^ 2 + ∑ s ∈ F.erase t, ‖π.ρ (b s) x‖ ^ 2 := by
      have h5 : (inner ℂ x (π.ρ a x)).re = 0 := by rw [hx]; simp
      rw [← h5, h3]
      simp only [add_apply, one_apply_eq_self, inner_add_right,
        sum_apply, inner_sum, mul_apply_eq_comp,
        Complex.add_re, Complex.re_sum]
      congr 1
      · exact inner_self_eq_norm_sq (𝕜 := ℂ) x
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h6 : ‖x‖ ^ 2 ≤ 0 := by
      rw [h4]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ by positivity)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h6 (by positivity)))
  have hsurj : LinearMap.range (π.ρ a).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
  change HilbertRepresentation.hilbertDimension _ = _
  refine hilbertDimension_eq_of_linearEquiv ?_
  exact (LinearEquiv.ofEq _ ⊤ (by
    refine top_le_iff.mp ?_
    rw [← hsurj]
    exact Submodule.le_topologicalClosure _)).trans Submodule.topEquiv

variable {A} in
/-- [The rank of a positive element is at most the dimension of the representation](goal). -/
lemma positiveElementRank_le_algebraDimension (a : A) (ha : IsPositive A a)
    (t : AlgebraDual.{u, u} A) : positiveElementRank A a ha t ≤ algebraDimension A t := by
  rw [← elementWeight_dualToLiminary a ha, ← representationDimension_dualToLiminary]
  exact LiminaryCharacterization20261113.elementWeight_le_dimensionWeight _ _

/-- If [every irreducible representation is finite-dimensional](hyp:hA), then [the dimension
satisfies the weight inequality: for every sequence in the dual, the sum of the dimensions at its
limits is at most the lower limit of the dimensions along the sequence](goal).

Archbold and Somerset, “Transition probabilities and trace functions for C*-algebras,”
Mathematica Scandinavica 73 (1993), Theorem 2.4 and Corollary 2.5, DOI 10.7146/math.scand.a-12458.
For finitely many limits one positive element has full rank at all of them, and the inequality for
the rank of that element gives the inequality for the dimension. -/
theorem naturalAlgebraDimension_weight_inequality (hA : IsPreliminaryAlgebra A) :
    Assumptions.weight_inequality (AlgebraDual A)
      (fun t ↦ (naturalAlgebraDimension A t : ℕ∞)) := by
  have hcast (t : AlgebraDual.{u, u} A) :
      (naturalAlgebraDimension A t : ℕ∞) = algebraDimension A t := by
    refine ENat.natCast_toNat ?_
    have := hA (Quotient.out t)
    change HilbertRepresentation.hilbertDimension _ ≠ ⊤
    rw [HilbertRepresentation.hilbertDimension, if_pos this]
    exact ENat.natCast_ne_top _
  classical
  intro z
  refine iSup_le fun F ↦ ?_
  obtain ⟨a, ha, h1⟩ := exists_full_rank_element (F.map (Function.Embedding.subtype _))
    fun t _ ↦ hA (Quotient.out t)
  have h2 := weight_inequality_of_liminary
    (LiminaryCharacterization20261113.elementWeight_weightInequality_of_positive
      ((isPositive_iff_positive a).mp ha)) z
  refine le_trans ?_ (h2.trans (Filter.liminf_le_liminf (.of_forall fun i ↦ ?_)))
  · refine le_iSup_of_le F (Finset.sum_le_sum fun t ht ↦ ?_)
    change (naturalAlgebraDimension A t.1 : ℕ∞) ≤
      LiminaryCharacterization20261113.elementWeight a (dualToLiminary A t.1)
    rw [hcast, ← h1 t.1 (Finset.mem_map_of_mem _ ht)]
    exact (elementWeight_dualToLiminary a ha t.1).ge
  · change LiminaryCharacterization20261113.elementWeight a (dualToLiminary A (z i)) ≤
      (naturalAlgebraDimension A (z i) : ℕ∞)
    rw [hcast, elementWeight_dualToLiminary a ha]
    exact positiveElementRank_le_algebraDimension a ha (z i)

/-- For [a separable type I algebra](hyp:hA) and [a positive element](hyp:ha), [the rank of the
element satisfies the weight inequality: for every sequence in the dual, the sum of the ranks at
its limits is at most the lower limit of the ranks along the sequence](goal).

R. J. Archbold and D. W. B. Somerset, “Transition probabilities and trace functions for
C*-algebras,” Mathematica Scandinavica 73 (1993), Theorem 2.4 and Corollary 2.5,
DOI 10.7146/math.scand.a-12458. The trace estimate, applied to functional-calculus cutoffs of the
element, is proved in `Papers.LiminaryCharacterization20261113.Helpers.TraceEstimate`. -/
theorem positiveElementWeight_weight_inequality (hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) :
    Assumptions.weight_inequality (AlgebraDual.{u, u} A)
      (positiveElementWeight A hA a ha) := by
  have h := weight_inequality_of_liminary
    (LiminaryCharacterization20261113.elementWeight_weightInequality_of_positive
      ((isPositive_iff_positive a).mp ha))
  convert h using 1
  ext1 t
  exact (elementWeight_dualToLiminary a ha t).symm


end Papers.PedersenFellMooreRanks
