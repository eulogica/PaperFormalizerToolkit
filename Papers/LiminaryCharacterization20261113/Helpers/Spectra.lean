module

public import Papers.LiminaryCharacterization20261113.Helpers.AlgebraConstructions
public import Papers.LiminaryCharacterization20261113.Helpers.Derivatives
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Papers.LiminaryCharacterization20261113.Helpers.RepresentationKernelEquivalence

/-! # Spectra, hereditary subalgebras, local sections, and ordinal ranks -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal

-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A] -- @realizes A(complex C*-algebra)

/-- For [a complex C*-algebra](hyp:A), its [spectrum](goal) is the space of unitary-equivalence
classes of nonzero nondegenerate irreducible Hilbert-space representations. -/
abbrev Spectrum := AlgebraDual.{u, u} A
  -- @realizes \widehat A(unitary classes of Hilbert representations)
/-- For [a complex C*-algebra](hyp:A), its [primitive spectrum](goal) consists of the kernels
of its nonzero nondegenerate irreducible Hilbert-space representations. -/
abbrev PrimitiveSpectrum := Helpers.PrimitiveSpectrum.{u, u} A
  -- @realizes \Prim(A)(primitive kernels with the Jacobson topology)

-- @node: def:spectral-topology
/-- For [a complex C*-algebra](hyp:A), the [topology on its spectrum](goal) is induced by
the map sending each representation class to its kernel, with the Jacobson topology on kernels. -/
@[instance_reducible]
def spectrumTopology : TopologicalSpace (Spectrum A) :=
  TopologicalSpace.induced primitiveKernelMap inferInstance
  -- @realizes \widehat A(inverse-image topology under the primitive-kernel map)

-- @node: ass:separability
/-- For [a complex C*-algebra](hyp:A), [separability](goal) means that a countable subset
is dense in the algebra. -/
def Separability : Prop := TopologicalSpace.SeparableSpace A

-- @node: ass:representations
/-- For [a complex C*-algebra](hyp:A), the [representation nondegeneracy property](goal)
requires every irreducible Hilbert-space representation to have [a nonzero carrier](step:1)
and [a dense linear span of all represented operators applied to vectors](step:2). -/
def RepresentationsNondegenerate : Prop :=
  ∀ π : HilbertRepresentation.{u, u} A, Nontrivial π.H ∧
    (Submodule.span ℂ (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2)).topologicalClosure = ⊤
    -- @realizes \pi(nonzero nondegenerate irreducible representation)
    -- @realizes H_\pi(complete complex inner product space of the representation)

/-- [Every irreducible Hilbert-space representation of a complex C*-algebra has a nonzero carrier
and a dense linear span of represented operators applied to vectors](goal); both properties belong
to the definition of a representation used here. -/
-- @node: representationsNondegenerate
lemma representationsNondegenerate : RepresentationsNondegenerate A :=
  fun π ↦ ⟨π.nontrivial, π.nondegenerate⟩

/-- For [a complex C*-algebra](hyp:A), the [type I property](goal) means that every compact
operator on the carrier of every irreducible representation is the image of an algebra element. -/
def IsTypeI : Prop :=
  ∀ π : HilbertRepresentation.{u, u} A, ∀ T : π.H →L[ℂ] π.H,
    IsCompactOperator T → ∃ a : A, π.ρ a = T

/-- If [the algebra is type I](hyp:hA), then [the map sending a unitary-equivalence class
of irreducible representations to its kernel is a homeomorphism onto the primitive spectrum](goal). -/
-- @node: spectrumKernelMap_isHomeomorph
lemma spectrumKernelMap_isHomeomorph (hA : IsTypeI A) :
    IsHomeomorph (primitiveKernelMap.{u, u} (A := A)) := by
  apply primitiveKernelMap_isHomeomorph_of_injective
  intro x y hxy
  obtain ⟨π, rfl⟩ := Quotient.exists_rep x
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep y
  apply Quotient.sound
  apply π.unitaryEquivalent_of_kernel_eq_of_compact σ (hA π)
  exact congrArg Subtype.val hxy

/-- For [a complex C*-algebra](hyp:A), [being liminary](goal) means that every algebra
element acts as a compact operator in every irreducible Hilbert-space representation. -/
def IsLiminary : Prop :=
  ∀ π : HilbertRepresentation.{u, u} A, ∀ a : A, IsCompactOperator (π.ρ a)

/-- For [a complex C*-algebra](hyp:A), its [dimension weight](goal) assigns to each
irreducible representation class the dimension of its Hilbert space, allowing infinity. -/
noncomputable def dimensionWeight : Spectrum A → RepresentationDimensionValue :=
  representationDimension
  -- @realizes w_A(extended dimension of the irreducible Hilbert carrier)

/-- For [an element of a complex C*-algebra](hyp:a), its [element weight](goal) assigns to
each irreducible representation class the dimension of the closed range of the represented
operator, allowing infinity. -/
noncomputable def elementWeight {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) : Spectrum A → OperatorRankValue := elementRank a
  -- @realizes w_a(extended dimension of the closed represented operator range)
  -- @realizes w_h(same rank function for a strictly positive element)
  -- @realizes w_b(same rank function for the locally chosen positive element)

/-- For [a complex C*-algebra](hyp:A), [being preliminary](goal) means [being type I](step:1)
and [having finite dimension at every irreducible representation class](step:2). -/
def IsPreliminary : Prop := IsTypeI A ∧ FiniteWeight (dimensionWeight A)

/-- For [a complex C*-algebra](hyp:A) and [a natural number](hyp:n), [homogeneity of that
dimension](goal) means that every irreducible representation has that Hilbert-space dimension. -/
def IsHomogeneous (n : ℕ) : Prop :=
  ∀ t : Spectrum A, dimensionWeight A t = n

variable {A}

/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), [positivity](goal) means
that the element is greater than or equal to zero in the canonical spectral order. -/
def Positive (a : A) : Prop := (CStarAlgebra.spectralOrder A).le 0 a
  -- @realizes a(positive element of its ambient C*-algebra, when Positive holds)

/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), the [associated hereditary
algebra](goal) is the norm closure of the star subalgebra generated by all products of
that element, an arbitrary algebra element, and that element again. -/
noncomputable def hereditaryAlgebra (a : A) : NonUnitalStarSubalgebra ℂ A :=
  (NonUnitalStarAlgebra.adjoin ℂ (Set.range fun x : A ↦ a * x * a)).topologicalClosure
  -- @realizes \Her(a)(norm closure of aAa)

/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), its [associated hereditary
algebra inherits a nonunital complex C*-algebra structure](goal) from the ambient algebra. -/
noncomputable instance hereditaryAlgebraCStar (a : A) :
    NonUnitalCStarAlgebra (hereditaryAlgebra a) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _
    (h_closed := NonUnitalStarSubalgebra.isClosed_topologicalClosure _)

/-- For [an element](hyp:h) of [a complex C*-algebra](hyp:A), [strict positivity](goal)
means [positivity in the spectral order](step:1) and [generation of the whole algebra
as its associated hereditary algebra](step:2). -/
def IsStrictlyPositiveCStar (h : A) : Prop := Positive h ∧ hereditaryAlgebra h = ⊤
  -- @realizes h(strictly positive element in the indicated algebra)

/-- For [a two-sided ideal](hyp:I) in [a complex C*-algebra](hyp:A), its [associated open
subset of the spectrum](goal) consists of representation classes whose kernels do not
contain the ideal. -/
def idealOpenSet (I : TwoSidedIdeal A) : Set (Spectrum A) := dualIdealOpen I
  -- @realizes I(closed two-sided ideal, with its associated open spectrum)

/-- For [a representation class](hyp:t) of [a complex C*-algebra](hyp:A), its [kernel
ideal](goal) is the two-sided ideal consisting of elements represented by the zero operator. -/
noncomputable def spectrumKernelIdeal (t : Spectrum A) : TwoSidedIdeal A :=
  Classical.choose (algebraKernel_isTwoSidedIdeal t)

/-- For [a subset of the spectrum](hyp:U) of [a complex C*-algebra](hyp:A), the [ideal
associated with that subset](goal) is the intersection of the representation kernels
at all points outside the subset. -/
noncomputable def idealOfSet (U : Set (Spectrum A)) : TwoSidedIdeal A :=
  ⨅ t : (Uᶜ : Set (Spectrum A)), spectrumKernelIdeal t.1

/-- [The ideal obtained by intersecting the representation kernels outside any subset
of the spectrum is closed in the algebra](goal). -/
lemma idealOfSet_isClosed (U : Set (Spectrum A)) :
    IsClosed (idealOfSet U : Set A) := by
  classical
  have hset : (idealOfSet U : Set A) =
      ⋂ t : (Uᶜ : Set (Spectrum A)), (spectrumKernelIdeal t.1 : Set A) := by
    ext x
    simp [idealOfSet, TwoSidedIdeal.mem_iInf]
  rw [hset]
  apply isClosed_iInter
  intro t
  rw [show (spectrumKernelIdeal t.1 : Set A) = Helpers.algebraKernel t.1 from
    Classical.choose_spec (Helpers.algebraKernel_isTwoSidedIdeal t.1)]
  exact Helpers.algebraKernel_isClosed t.1

-- @node: def:hereditary-section-algebra
/-- For [a subset of the spectrum](hyp:U) and [an element](hyp:a) of [a complex
C*-algebra](hyp:A), the [section hereditary algebra](goal) is the intersection of the
ideal associated with the subset and the hereditary algebra associated with the element. -/
noncomputable def sectionHereditaryAlgebra (U : Set (Spectrum A)) (a : A) :
    NonUnitalStarSubalgebra ℂ A :=
  idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) ⊓ hereditaryAlgebra a
  -- @realizes B(intersection of the ideal of U with Her(a))

/-- [The intersection of the ideal associated with a spectral subset and the hereditary
algebra associated with an element is closed in the ambient algebra](goal). -/
lemma sectionHereditaryAlgebra_isClosed (U : Set (Spectrum A)) (a : A) :
    IsClosed (sectionHereditaryAlgebra U a : Set A) := by
  change IsClosed ((idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) ⊓
    hereditaryAlgebra a : Set A))
  exact (Helpers.idealSubalgebra_isClosed (idealOfSet U) (idealOfSet_isClosed U)).inter
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _)

/-- For [a subset of the spectrum](hyp:U) and [an element](hyp:a) of [a complex
C*-algebra](hyp:A), the [section hereditary algebra inherits a nonunital complex
C*-algebra structure](goal) from the ambient algebra. -/
noncomputable instance sectionHereditaryAlgebraCStar (U : Set (Spectrum A)) (a : A) :
    NonUnitalCStarAlgebra (sectionHereditaryAlgebra U a) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _
    (h_closed := sectionHereditaryAlgebra_isClosed U a)

-- @node: ass:local-section-neighborhood
/-- For [a spectral point](hyp:t) and [a spectral subset](hyp:U) of [a complex
C*-algebra](hyp:A), the [local-section neighborhood property](goal) requires [the subset
to be open](step:1) and [the point to belong to it](step:2). -/
def LocalSectionNeighborhood (t : Spectrum A) (U : Set (Spectrum A)) : Prop :=
  IsOpen U ∧ t ∈ U
-- @node: ass:local-section-positive
/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), the [local-section positivity
property](goal) means that the element is positive in the spectral order. -/
def LocalSectionPositive (a : A) : Prop := Positive a
-- @node: ass:local-section-finite-support
/-- For [a spectral subset](hyp:U) and [an element](hyp:a) of [a complex C*-algebra](hyp:A),
the [local-section finite-support property](goal) requires, at every point of the subset,
[strictly positive represented closed-range dimension](step:1) and [finite represented
closed-range dimension](step:2). -/
def LocalSectionFiniteSupport (U : Set (Spectrum A)) (a : A) : Prop :=
  ∀ s ∈ U, 0 < elementWeight a s ∧ elementWeight a s < ⊤
  -- @realizes s(spectral point with positive finite rank on U)

-- @node: def:local-section
/-- For [a complex C*-algebra](hyp:A), [a spectral point](hyp:t), [a spectral subset](hyp:U),
and [an algebra element](hyp:a), the [local-section property](goal) requires [the subset
to be an open neighborhood of the point](step:1), [the element to be positive](step:2),
and [its represented closed-range dimension to be positive and finite throughout the subset](step:3). -/
structure LocalSection (A : Type u) [NonUnitalCStarAlgebra A]
    (t : Spectrum A) (U : Set (Spectrum A)) (a : A) : Prop where
  neighborhood : LocalSectionNeighborhood t U -- @realizes U(open neighborhood of t)
  positive : LocalSectionPositive a -- @realizes a(positive local-section element)
  finiteSupport : LocalSectionFiniteSupport U a -- @realizes w_a(positive and finite on U)

-- @node: def:local-section-ranks
/-- For [a spectral subset](hyp:U) and [an element](hyp:a) of [a complex C*-algebra](hyp:A),
the [section rank](goal) is the supremum of point ranks for the element's rank weight
restricted to the subset, computed within its positive-weight support. -/
noncomputable def sectionRank (U : Set (Spectrum A)) (a : A) : Ordinal.{u + 1} :=
  spaceRank (fun s : U ↦ elementWeight a s.1)

-- keep: This local-section analogue is needed for later section-length and rank arguments.
/-- For [a spectral subset](hyp:U) and [an element](hyp:a) of [a complex C*-algebra](hyp:A),
the [section length](goal) is the least ordinal at which iterated removal of points of local
constancy empties the positive-weight support of the element's rank weight on the subset,
with value zero if no such ordinal exists. -/
noncomputable def sectionLength (U : Set (Spectrum A)) (a : A) : Ordinal.{u + 1} :=
  spaceLength (fun s : U ↦ elementWeight a s.1)

-- @node: def:pedersen
/-- For [a complex C*-algebra](hyp:A), its [Pedersen rank](goal) is the supremum of the
point ranks for the representation-dimension weight, computed within its positive-weight support. -/
noncomputable def pedersenRank (A : Type u) [NonUnitalCStarAlgebra A] : Ordinal.{u + 1} :=
  spaceRank (dimensionWeight A) -- @realizes \rkP(supremum of dimension-weight point ranks)

/-- For [a complex C*-algebra](hyp:A), its [Pedersen length](goal) is the least ordinal
at which iterated removal of points of local constancy empties the positive support of
the representation-dimension weight, with value zero if no such ordinal exists. -/
noncomputable def pedersenLength (A : Type u) [NonUnitalCStarAlgebra A] : Ordinal.{u + 1} :=
  spaceLength (dimensionWeight A) -- @realizes \ellP(first empty dimension-weight derivative stage)

/-- For [a spectral point](hyp:t) of [a complex C*-algebra](hyp:A), its [Pedersen order](goal)
is the least ordinal stage at which it is removed by the local-constancy derivative of the
representation-dimension weight, with value zero if it is never removed. -/
noncomputable def pointPedersenOrder (t : Spectrum A) : Ordinal.{u + 1} :=
  pointOrder (dimensionWeight A) t -- @realizes t(spectral point for the point Pedersen order)

/-- For [a spectral point](hyp:t) of [a complex C*-algebra](hyp:A), its [Pedersen point
rank](goal) is the ordinal product of the first infinite ordinal and its Pedersen order,
followed by ordinal addition of its representation dimension converted to a natural number;
an infinite dimension is converted to zero. -/
noncomputable def pointPedersenRank (t : Spectrum A) : Ordinal.{u + 1} :=
  pointRank (dimensionWeight A) t

-- @node: def:element-weight-ranks
/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), its [element-weight rank](goal)
is the supremum of point ranks for its represented closed-range dimension weight,
computed within the positive-weight support. -/
noncomputable def elementWeightRank (a : A) : Ordinal.{u + 1} := spaceRank (elementWeight a)

/-- For [an element](hyp:a) of [a complex C*-algebra](hyp:A), its [element-weight length](goal)
is the least ordinal at which iterated local-constancy removal empties the positive support
of its represented closed-range dimension weight, with value zero if no such ordinal exists. -/
noncomputable def elementWeightLength (a : A) : Ordinal.{u + 1} := spaceLength (elementWeight a)

/-- For [a complex C*-algebra](hyp:A) that [is type I](hyp:_hA) and [a spectral point](hyp:t),
the [point Fell rank](goal) is the infimum of the section ranks over all open neighborhoods
of the point and positive elements with positive finite represented rank throughout those
neighborhoods; the infimum is infinity when no such local section exists. -/
noncomputable def pointFellRank (_hA : IsTypeI A) (t : Spectrum A) :
    WithTop Ordinal.{u + 1} :=
  ⨅ (U : Set (Spectrum A)) (a : A) (_hs : LocalSection A t U a),
    (sectionRank U a : WithTop Ordinal.{u + 1})

-- @node: def:fell-rank
/-- For [a complex C*-algebra](hyp:A) that [is type I](hyp:hA), its [Fell rank](goal) is
the supremum of its point Fell ranks over the entire spectrum, allowing infinity. -/
noncomputable def fellRank (hA : IsTypeI A) : WithTop Ordinal.{u + 1} :=
  ⨆ t : Spectrum A, pointFellRank hA t
  -- @realizes \rkF(supremum of local-section infima; empty infimum is top)

-- @node: def:fell-level-set
/-- For [a complex C*-algebra](hyp:A) that [is type I](hyp:hA) and [an ordinal bound](hyp:γ)
that [is below the first uncountable ordinal](hyp:_hγ), the [Fell level set](goal)
consists of spectral points whose point Fell rank is at most that bound. -/
noncomputable def fellLevelSet (hA : IsTypeI A) (γ : Ordinal.{u + 1})
    (_hγ : γ < omegaOne) : Set (Spectrum A) :=
  {t | pointFellRank hA t ≤ (γ : WithTop Ordinal.{u + 1})}
  -- @realizes F_\gamma(A)(pointwise Fell rank bounded by gamma)
  -- @realizes \gamma(ordinal bound restricted by the parameter γ < omegaOne)

/-- For [a complex C*-algebra](hyp:A) that [is type I](hyp:hA) and [an ordinal bound](hyp:γ)
that [is below the first uncountable ordinal](hyp:hγ), the [Fell level ideal](goal)
is the intersection of the representation kernels at points whose Fell rank exceeds the bound. -/
noncomputable def fellLevelIdeal (hA : IsTypeI A) (γ : Ordinal.{u + 1})
    (hγ : γ < omegaOne) : TwoSidedIdeal A :=
  idealOfSet (fellLevelSet hA γ hγ)
  -- @realizes I_\gamma(A)(ideal associated to the Fell sublevel set)

-- @node: ass:intro-ccr-type-i
/-- For [a complex C*-algebra](hyp:A), the [introductory CCR type I assumption](goal)
requires [separability](step:1) and [the type I property](step:2). -/
def IntroCcrTypeI (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Separability A ∧ IsTypeI A
-- @node: ass:intro-finite-domain
/-- For [a complex C*-algebra](hyp:A) and [a natural number](hyp:n), the [introductory
finite-domain assumption](goal) requires [the algebra to be nonzero](step:1),
[to have a countable dense subset](step:2), [to be type I with every irreducible
representation finite-dimensional](step:3), and [the natural number to be at least one](step:4). -/
def IntroFiniteDomain (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) : Prop :=
  Nontrivial A ∧ Separability A ∧ IsPreliminary A ∧ 1 ≤ n
-- @node: ass:representation-weights-domain
/-- For [a complex C*-algebra](hyp:A) and [an element of it](hyp:a), the
[representation-weights domain assumption](goal) requires [the algebra to be type I](step:1)
and [the element to be positive in the spectral order](step:2). -/
def RepresentationWeightsDomain (a : A) : Prop := IsTypeI A ∧ Positive a
-- @node: ass:representation-weights-strict-positive
/-- For [a complex C*-algebra](hyp:A) and [an element of it](hyp:h), the
[strict-positivity assumption for representation weights](goal) means that the element
is positive and its associated hereditary algebra is the whole algebra. -/
def RepresentationWeightsStrictPositive (h : A) : Prop := IsStrictlyPositiveCStar h
-- @node: ass:hereditary-section-strict-positive
/-- For [a complex C*-algebra](hyp:A), [a subset of its spectrum](hyp:U),
[an algebra element](hyp:a), and [an element of the corresponding section hereditary
algebra](hyp:b), the [section strict-positivity assumption](goal) means that the last
element is positive and generates the whole section algebra as its hereditary algebra. -/
def HereditarySectionStrictPositive (U : Set (Spectrum A)) (a : A)
    (b : sectionHereditaryAlgebra U a) : Prop := IsStrictlyPositiveCStar b
  -- @realizes b(strictly positive in the constructed section algebra)
-- @node: ass:element-hereditary-domain
/-- For [a complex C*-algebra](hyp:A) and [an element of it](hyp:a), the
[element-hereditary domain assumption](goal) requires [the algebra to be type I](step:1),
[the element to be positive](step:2), and [its represented operators to have
finite-dimensional closed ranges in every irreducible representation](step:3). -/
def ElementHereditaryDomain (a : A) : Prop :=
  IsTypeI A ∧ Positive a ∧ FiniteWeight (elementWeight a)
-- @node: ass:element-hereditary-strict-positive
/-- For [a complex C*-algebra](hyp:A) and [an element of it](hyp:h), the
[element-hereditary strict-positivity assumption](goal) requires [the algebra to be
type I with all irreducible representations finite-dimensional](step:1) and [the element
to be positive and generate the whole algebra as its hereditary algebra](step:2). -/
def ElementHereditaryStrictPositive (h : A) : Prop :=
  IsPreliminary A ∧ IsStrictlyPositiveCStar h
-- @node: ass:pedersen-locality-ideal
/-- For [a complex C*-algebra](hyp:A) and [a two-sided ideal in it](hyp:I), the
[Pedersen-locality ideal assumption](goal) requires [the algebra to be type I with
all irreducible representations finite-dimensional](step:1) and [the ideal to be
closed in the norm topology](step:2). -/
def PedersenLocalityIdeal (I : TwoSidedIdeal A) : Prop :=
  IsPreliminary A ∧ IsClosed (I : Set A)
-- @node: ass:homogeneous-filtration-domain
/-- For [a complex C*-algebra](hyp:A), the [homogeneous-filtration domain assumption](goal)
means that the algebra is type I and every irreducible representation is finite-dimensional. -/
def HomogeneousFiltrationDomain (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  IsPreliminary A
-- @node: ass:fell-locality-ideal
/-- For [a complex C*-algebra](hyp:A) and [a two-sided ideal in it](hyp:I), the
[Fell-locality ideal assumption](goal) requires [the algebra to be type I](step:1)
and [the ideal to be closed in the norm topology](step:2). -/
def FellLocalityIdeal (I : TwoSidedIdeal A) : Prop := IsTypeI A ∧ IsClosed (I : Set A)
-- @node: ass:fell-locality-preliminary
/-- For [a complex C*-algebra](hyp:A), the [preliminary assumption for Fell locality](goal)
means that the algebra is type I and every irreducible representation is finite-dimensional. -/
def FellLocalityPreliminary (A : Type u) [NonUnitalCStarAlgebra A] : Prop := IsPreliminary A
-- @node: ass:rank-one-order
/-- For [a complex C*-algebra](hyp:A), [a point of its spectrum](hyp:t),
[a spectral subset](hyp:U), [an algebra element](hyp:a), [membership of the point in
the subset](hyp:ht), and [an ordinal](hyp:α), the [rank-one order condition](goal) says
that this ordinal is the point's removal stage under the local-constancy derivative
of the element's represented closed-range dimension restricted to the subset,
with stage zero assigned if the point is never removed. -/
def RankOneOrder (t : Spectrum A) (U : Set (Spectrum A)) (a : A)
    (ht : t ∈ U) (α : Ordinal.{u + 1}) : Prop :=
  α = pointOrder (fun s : U ↦ elementWeight a s.1) ⟨t, ht⟩
-- @node: ass:ccr-domain
/-- For [a complex C*-algebra](hyp:A), the [CCR domain assumption](goal) means that
the algebra has a countable dense subset and is type I. -/
def CcrDomain (A : Type u) [NonUnitalCStarAlgebra A] : Prop := IntroCcrTypeI A
-- @node: ass:preliminary-domain
/-- For [a complex C*-algebra](hyp:A), the [preliminary domain assumption](goal)
means that the algebra has a countable dense subset. -/
def PreliminaryDomain (A : Type u) [NonUnitalCStarAlgebra A] : Prop := Separability A
-- @node: ass:compact-spectrum
-- This reading uses finite-subcover compactness, with no Hausdorff requirement.
/-- For [a complex C*-algebra](hyp:A), the [nonzero compact-spectrum assumption](goal)
requires [the algebra to be nonzero](step:1) and [its space of primitive ideals to
be compact in the Jacobson topology](step:2). -/
def CompactSpectrumNonzero (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ CompactSpace (PrimitiveSpectrum A)
-- @node: ass:compact-spectrum-preliminary
/-- For [a complex C*-algebra](hyp:A), the [preliminary assumption for compact-spectrum
arguments](goal) means that the algebra is type I and every irreducible representation
is finite-dimensional. -/
def CompactSpectrumPreliminary (A : Type u) [NonUnitalCStarAlgebra A] : Prop := IsPreliminary A
-- @node: ass:compact-spectrum-liminary
/-- For [a complex C*-algebra](hyp:A), the [liminary assumption for compact-spectrum
arguments](goal) means that every algebra element acts as a compact operator in
every irreducible Hilbert-space representation. -/
def CompactSpectrumLiminary (A : Type u) [NonUnitalCStarAlgebra A] : Prop := IsLiminary A
-- @node: ass:fell-ideals-type-i
/-- For [a complex C*-algebra](hyp:A), the [type I assumption for Fell ideals](goal)
means that every compact operator on the Hilbert space of any irreducible representation
is the image of an algebra element. -/
def FellIdealsTypeI (A : Type u) [NonUnitalCStarAlgebra A] : Prop := IsTypeI A
-- @node: ass:fell-ideals-ordinal
/-- For [an ordinal](hyp:γ), the [ordinal assumption for Fell ideals](goal) means
that the ordinal is smaller than the first uncountable ordinal. -/
def FellIdealsOrdinal (γ : Ordinal.{u + 1}) : Prop := γ < omegaOne
-- @node: ass:finite-pedersen-domain
/-- For [a complex C*-algebra](hyp:A) and [a natural number](hyp:n), the
[finite-Pedersen domain assumption](goal) requires [the algebra to be nonzero](step:1),
[to be type I with every irreducible representation finite-dimensional](step:2),
and [the natural number to be at least one](step:3). -/
def FinitePedersenDomain (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) : Prop :=
  Nontrivial A ∧ IsPreliminary A ∧ 1 ≤ n
-- @node: ass:finite-pedersen-dimensions
/-- For [a complex C*-algebra](hyp:A) and [a natural-number dimension bound](hyp:n),
the [finite-Pedersen dimension condition](goal) requires the Hilbert-space dimension
of every irreducible representation to be at most this bound. -/
def FinitePedersenDimensions (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) : Prop :=
  ∀ t : Spectrum A, dimensionWeight A t ≤ n

end Papers.LiminaryCharacterization20261113
