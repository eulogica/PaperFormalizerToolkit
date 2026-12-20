module

public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarStrictPositive
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Positive lifts and the ideal correction in rank-one reduction

A positive quotient element lifts by lifting a star-square factor. Adding a positive
ideal element preserves its quotient image. Strict positivity in the ideal supplies
full represented support on the ideal's open spectrum.
-/

public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: positive_preimage_of_surjective
/-- If [a star homomorphism between C*-algebras is surjective](hyp:hq) and [an element
of its target is positive](hyp:hp), then [that element has a positive preimage](goal). -/
lemma positive_preimage_of_surjective {B : Type v} [NonUnitalCStarAlgebra B]
    (q : A →⋆ₙₐ[ℂ] B) (hq : Function.Surjective q) {p : B} (hp : Positive p) :
    ∃ c : A, Positive c ∧ q c = p := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  obtain ⟨s, hs⟩ := hq r
  refine ⟨star s * s, star_mul_self_nonneg s, ?_⟩
  rw [map_mul, map_star, hs, ← hr]

-- @node: closedIdealQuotient_positive_lift
/-- If [a two-sided ideal is closed](hyp:hI) and [an element of the quotient is
positive](hyp:hp), then [there is a positive element of the algebra mapping to that
quotient element](goal). -/
lemma closedIdealQuotient_positive_lift (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) {p : ClosedIdealQuotient I hI} (hp : Positive p) :
    ∃ c : A, Positive c ∧ closedIdealQuotientMap I hI c = p :=
  positive_preimage_of_surjective _ (closedIdealQuotientMap_surjective I hI) hp

-- @node: closedIdealQuotient_positive_lift_add_ideal
/-- If [a two-sided ideal is closed](hyp:hI), [a quotient element is positive](hyp:hp),
and [an algebra element is positive](hyp:hj) and [belongs to the ideal](hyp:hjI), then
[the quotient element has a positive lift whose sum with the ideal element is also
positive and has the same quotient image](goal). -/
lemma closedIdealQuotient_positive_lift_add_ideal (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) {p : ClosedIdealQuotient I hI} (hp : Positive p)
    {j : A} (hj : Positive j) (hjI : j ∈ I) :
    ∃ c : A, Positive c ∧ closedIdealQuotientMap I hI c = p ∧
      Positive (c + j) ∧ closedIdealQuotientMap I hI (c + j) = p := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  obtain ⟨c, hc, hcp⟩ := closedIdealQuotient_positive_lift I hI hp
  refine ⟨c, hc, hcp, add_nonneg hc hj, ?_⟩
  rw [map_add, (closedIdealQuotientMap_eq_zero_iff I hI j).mpr hjI, add_zero, hcp]

-- @node: elementWeight_positive_lift_on_hull
/-- If [a two-sided ideal is closed](hyp:hI) and [an algebra element maps to a given
quotient element](hyp:hb), then [its representation weight at the ambient class
corresponding to any quotient class equals the quotient element's weight there](goal). -/
lemma elementWeight_positive_lift_on_hull (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) {p : ClosedIdealQuotient I hI} {b : A}
    (hb : closedIdealQuotientMap I hI b = p)
    (t : Spectrum (ClosedIdealQuotient I hI)) :
    elementWeight b (quotientDualHomeomorph I hI t).1 = elementWeight p t := by
  change elementRank b (quotientDualHomeomorph I hI t).1 = elementRank p t
  rw [elementRank_quotientDualHomeomorph, hb]

-- @node: strictlyPositiveIdeal_elementWeight_on_open
/-- If [a two-sided ideal is closed](hyp:hI), [an element is strictly positive in
that ideal](hyp:hj), and [an ambient
class lies in the ideal's open spectrum](hyp:ht), then [the element's ambient weight
at that class equals the representation dimension](goal). -/
lemma strictlyPositiveIdeal_elementWeight_on_open (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) {j : idealSubalgebra I hI}
    (hj : RepresentationWeightsStrictPositive j) (t : Spectrum A)
    (ht : t ∈ idealOpenSet I) : elementWeight (j : A) t = dimensionWeight A t := by
  let s := (idealDualHomeomorph I hI).symm ⟨t, ht⟩
  have hs : (idealDualHomeomorph I hI s).1 = t :=
    congrArg Subtype.val ((idealDualHomeomorph I hI).apply_symm_apply ⟨t, ht⟩)
  rw [← hs]
  change elementRank (j : A) (idealDualHomeomorph I hI s).1 =
    representationDimension (idealDualHomeomorph I hI s).1
  rw [elementRank_idealDualHomeomorph, representationDimension_idealDualHomeomorph]
  exact congrFun (elementWeight_eq_dimensionWeight_of_strictlyPositive hj) s

-- @node: ideal_elementWeight_eq_zero_off_open
/-- If [a two-sided ideal is closed](hyp:hI) and [an ambient representation class
lies outside the ideal's open spectrum](hyp:ht), then [every element of the ideal
has zero representation weight at that class](goal). -/
lemma ideal_elementWeight_eq_zero_off_open (I : TwoSidedIdeal A)
    (hI : IsClosed (I : Set A)) (j : idealSubalgebra I hI) (t : Spectrum A)
    (ht : t ∉ idealOpenSet I) : elementWeight (j : A) t = 0 := by
  apply (elementWeight_eq_zero_iff_mem_algebraKernel (j : A) t).mpr
  have hsubset : (I : Set A) ⊆ algebraKernel t := by
    by_contra h
    exact ht h
  exact hsubset j.property

-- @node: positive_add_represented_ker_le
/-- If [one algebra element is positive](hyp:hc) and [a second is positive](hyp:hj),
then in any irreducible Hilbert representation [the kernel of their represented sum
is contained in the kernel of the represented second element](goal). -/
lemma positive_add_represented_ker_le (π : HilbertRepresentation.{u, v} A)
    {c j : A} (hc : Positive c) (hj : Positive j) :
    (π.ρ (c + j)).ker ≤ (π.ρ j).ker := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hj
  intro x hx
  change π.ρ (c + j) x = 0 at hx
  have hinner := congrArg (fun y : π.H ↦ (inner ℂ y x).re) hx
  have hrr : (inner ℂ (π.ρ r x) (π.ρ r x)).re = ‖π.ρ r x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hss : (inner ℂ (π.ρ s x) (π.ρ s x)).re = ‖π.ρ s x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hnorm : ‖π.ρ r x‖ ^ 2 + ‖π.ρ s x‖ ^ 2 = 0 := by
    simpa only [hr, hs, map_add, map_mul, map_star, add_apply,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, inner_add_left, Complex.add_re, map_add,
      hrr, hss, inner_zero_left, map_zero, Complex.zero_re] using hinner
  have hsx : π.ρ s x = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖π.ρ r x‖, norm_nonneg (π.ρ s x)])
  change π.ρ j x = 0
  rw [hs, map_mul, map_star, mul_apply_eq_comp, hsx, map_zero]

-- @node: positive_add_represented_closedRange_le
/-- If [one algebra element is positive](hyp:hc) and [a second is positive](hyp:hj),
then in any irreducible Hilbert representation [the closure of the second element's
range is contained in the closure of the range of their sum](goal). -/
lemma positive_add_represented_closedRange_le (π : HilbertRepresentation.{u, v} A)
    {c j : A} (hc : Positive c) (hj : Positive j) :
    (π.ρ j).range.topologicalClosure ≤ (π.ρ (c + j)).range.topologicalClosure := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hjs : IsSelfAdjoint (π.ρ j) := (IsSelfAdjoint.of_nonneg hj).map π.ρ
  have hbs : IsSelfAdjoint (π.ρ (c + j)) :=
    (IsSelfAdjoint.of_nonneg (add_nonneg hc hj)).map π.ρ
  have hja : (π.ρ j).adjoint = π.ρ j := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hjs.star_eq]
  have hba : (π.ρ (c + j)).adjoint = π.ρ (c + j) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hbs.star_eq]
  have h := Submodule.orthogonal_le (positive_add_represented_ker_le π hc hj)
  simpa only [ContinuousLinearMap.orthogonal_ker, hja, hba] using h

-- @node: elementWeight_le_dimensionWeight
/-- For every algebra element and irreducible representation class, [the element's
representation weight is at most the dimension of that representation](goal). -/
lemma elementWeight_le_dimensionWeight (b : A) (t : Spectrum A) :
    elementWeight b t ≤ dimensionWeight A t := by
  refine Quotient.inductionOn t ?_
  intro π
  change hilbertDimension (π.ρ b).range.topologicalClosure ≤ hilbertDimension π.H
  have h := hilbertDimension_mono_of_le
    (show (π.ρ b).range.topologicalClosure ≤ ⊤ from le_top)
  exact h.trans_eq (hilbertDimension_eq_of_equiv
    (Submodule.topEquiv : (⊤ : Submodule ℂ π.H) ≃ₗ[ℂ] π.H))

-- @node: elementWeight_positive_add_eq_dimension
/-- If [one algebra element is positive](hyp:hc), [a second is positive](hyp:hj), and
[the second has representation weight equal to the representation dimension at a
given class](hyp:hfull), then [their sum also has weight equal to that dimension
at the same class](goal). -/
lemma elementWeight_positive_add_eq_dimension {c j : A} (hc : Positive c) (hj : Positive j)
    (t : Spectrum A) (hfull : elementWeight j t = dimensionWeight A t) :
    elementWeight (c + j) t = dimensionWeight A t := by
  have hlower : elementWeight j t ≤ elementWeight (c + j) t := by
    refine Quotient.inductionOn t ?_
    intro π
    exact hilbertDimension_mono_of_le (positive_add_represented_closedRange_le π hc hj)
  have hupper := elementWeight_le_dimensionWeight (c + j) t
  exact le_antisymm hupper (hfull ▸ hlower)

-- @node: positive_lift_with_full_ideal_support
/-- If [the algebra is separable](hyp:hSep), [a two-sided ideal is closed](hyp:hI),
and [a quotient element is positive](hyp:hp), then [it has a positive lift whose
representation weight equals the full representation dimension on the ideal's open
spectrum and equals the quotient element's weight at every corresponding class
on the complementary hull](goal). -/
lemma positive_lift_with_full_ideal_support (hSep : Separability A)
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {p : ClosedIdealQuotient I hI} (hp : Positive p) :
    ∃ b : A, Positive b ∧ closedIdealQuotientMap I hI b = p ∧
      (∀ t ∈ idealOpenSet I, elementWeight b t = dimensionWeight A t) ∧
      (∀ t : Spectrum (ClosedIdealQuotient I hI),
        elementWeight b (quotientDualHomeomorph I hI t).1 = elementWeight p t) := by
  have : TopologicalSpace.SeparableSpace A := hSep
  have : TopologicalSpace.SeparableSpace (idealSubalgebra I hI) :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  obtain ⟨j, hj⟩ := blackadar_separable_strictly_positive_exists
    (A := idealSubalgebra I hI)
    (show TopologicalSpace.SeparableSpace (idealSubalgebra I hI) from inferInstance)
  have hjpos : Positive (j : A) := by
    let := CStarAlgebra.spectralOrder (idealSubalgebra I hI)
    let := CStarAlgebra.spectralOrderedRing (idealSubalgebra I hI)
    let := CStarAlgebra.spectralOrder A
    let := CStarAlgebra.spectralOrderedRing A
    obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hj.1
    have heq := congrArg (fun z : idealSubalgebra I hI ↦ (z : A)) hs
    change (j : A) = star (s : A) * (s : A) at heq
    rw [Positive, heq]
    exact star_mul_self_nonneg _
  obtain ⟨c, hc, hcp, hb, hbp⟩ :=
    closedIdealQuotient_positive_lift_add_ideal I hI hp hjpos j.property
  refine ⟨c + j, hb, hbp, ?_, fun t ↦ elementWeight_positive_lift_on_hull I hI hbp t⟩
  intro t ht
  exact elementWeight_positive_add_eq_dimension hc hjpos t
    (strictlyPositiveIdeal_elementWeight_on_open I hI hj t ht)

end Papers.LiminaryCharacterization20261113
