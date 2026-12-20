module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights

/-!
# Positive local sections and Fell ranks
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Set
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A]

-- @node: def:definition-8
/-- For [a nonunital C-star algebra](hyp:A) and [a point of its representation dual](hyp:t),
a [positive local section](goal) consists of [a certificate that the algebra is separable
and Type I](step:1) and [an open neighbourhood of the point together with a positive algebra
element whose weight is strictly positive and finite throughout that neighbourhood, with
a second-countable topology there for which the restricted function is a weight](step:2). -/
structure PositiveLocalSection (t : AlgebraDual.{u, u} A) where
  algebra_domain : Assumptions.pin_26 A -- @realizes A(separable Type I section algebra)
  data : {Ua : Set (AlgebraDual.{u, u} A) × {a : A // IsPositive A a} // -- @realizes (U,a)(carrier)
    IsOpen Ua.1 ∧ t ∈ Ua.1 ∧ -- @realizes U(open neighbourhood of t)
      (∀ s ∈ Ua.1, 0 < positiveElementWeight A algebra_domain Ua.2.1 Ua.2.2 s ∧
        positiveElementWeight A algebra_domain Ua.2.1 Ua.2.2 s < ⊤) ∧ -- @realizes (U,a)(finite)
      ∃ hU : SecondCountableTopology Ua.1,
        Weight Ua.1 (fun x ↦ positiveElementWeight A algebra_domain Ua.2.1 Ua.2.2 x.1) hU}
        -- @realizes (U,a)(restricted rank function is a weight)

namespace PositiveLocalSection
variable {A} {t : AlgebraDual.{u, u} A}
/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), its [domain](goal) is its open neighbourhood
of that point. -/
def U (s : PositiveLocalSection A t) := s.data.1.1 -- @realizes U(section neighborhood)
/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), its [section element](goal) is the positive
algebra element chosen in the section. -/
def element (s : PositiveLocalSection A t) := s.data.1.2.1 -- @realizes a(section element)
/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A) and [a point in its domain](hyp:x), the
[section weight](goal) is the positive element's weight at that point, expressed
as a natural number. -/
noncomputable def weight (s : PositiveLocalSection A t) (x : s.U) : ℕ :=
  (positiveElementWeight A s.algebra_domain s.element s.data.1.2.2 x.1).toNat
  -- @realizes w_U(restriction of section weight)
end PositiveLocalSection

-- @node: def:local-section-ranks
/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), the [local order and rank data](goal) collect
the [point orders](step:1), [point ranks](step:2), [space order](step:3), and
[space rank](step:4) computed using the section weight. -/
noncomputable def localSectionOrderRank {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) := orderRankData s.weight

/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), its [section rank](goal) is the supremum
of the point ranks on its domain, computed using its section weight. -/
noncomputable def sectionRank {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :=
  spaceRank s.weight -- @realizes r(U,a)(rank with the restricted positive-element weight)

/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), its [section order](goal) is the infimum
of the ordinal stages at which the derivative for its section weight is empty. -/
noncomputable def sectionOrder {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :=
  spaceOrder s.weight -- @realizes o(U,a)(least empty restricted derivative)

/-- For [a positive local section](hyp:s) at [a dual point](hyp:t) of
[a nonunital C-star algebra](hyp:A), the [section point order](goal) is the infimum
of the ordinal stages whose weight strata contain that distinguished point. -/
noncomputable def sectionPointOrder {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t) :=
  pointOrder s.weight ⟨t, s.data.2.2.1⟩ -- @realizes o_{(U,a)}(t)(order in the local section)

-- @node: helper:legacy-pin-27
/-- For [an index type](hyp:ι) and [an ordinal-valued family indexed by it](hyp:f),
the [extended ordinal infimum](goal) is [the ordinal infimum of the family's range
when the index type is nonempty](step:1), and [external infinity otherwise](step:2). -/
noncomputable def ordinalInfimum {ι : Type (u + 1)} (f : ι → Ordinal.{u + 1}) :
    WithTop Ordinal.{u + 1} := by
  classical
  exact if Nonempty ι then (sInf (range f) : Ordinal.{u + 1}) else ⊤

/-- For [a nonunital C-star algebra](hyp:A) [assumed separable and Type I](hyp:_hA)
and [a point of its representation dual](hyp:t), the [pointwise Fell rank](goal)
is the infimum of the ranks of all positive local sections at that point,
with external infinity assigned when no such section exists. -/
noncomputable def pointFellRank (_hA : Assumptions.pin_26 A)
    (t : AlgebraDual.{u, u} A) : WithTop Ordinal.{u + 1} :=
  ordinalInfimum (fun s : PositiveLocalSection A t ↦ spaceRank s.weight)
  -- @realizes \Frank(infimum of section ranks with external infinity)

/-- For [a nonunital C-star algebra](hyp:A) [assumed separable and Type I](hyp:hA),
the [algebra's Fell rank](goal) is [external infinity if any dual point has infinite
Fell rank](step:1), and [the ordinal supremum of all pointwise Fell ranks otherwise](step:2). -/
noncomputable def algebraFellRank (hA : Assumptions.pin_26 A) : WithTop Ordinal.{u + 1} := by
  -- @realizes \Frank(supremum of pointwise ranks with external infinity)
  classical
  exact if ∃ t : AlgebraDual.{u, u} A, pointFellRank A hA t = ⊤ then ⊤
  else ((⨆ t : AlgebraDual.{u, u} A, (pointFellRank A hA t).untopD 0) : Ordinal.{u + 1})

-- @node: def:definition-9
/-- For [a nonunital C-star algebra](hyp:A) [assumed separable and Type I](hyp:hA),
the [Fell rank data](goal) pair [the function assigning a Fell rank to each dual
point](step:1) with [the algebra's Fell rank](step:2). -/
noncomputable def fellRankData (hA : Assumptions.pin_26 A) :=
  (pointFellRank A hA, algebraFellRank A hA)

namespace Assumptions
-- @node: ass:frank-equivalent-algebra
/-- For [a nonunital C-star algebra](hyp:A), the [algebra assumption for the Fell rank
equivalence](goal) says that the algebra is separable and Type I. -/
def frank_equivalent_algebra : Prop := IsSeparableTypeIAlgebra A
-- @node: ass:frank-equivalent-point
/-- For [a nonunital C-star algebra](hyp:A) and [a point of its representation dual](hyp:t),
the [point assumption for the Fell rank equivalence](goal) says that the point belongs
to the whole dual space. -/
def frank_equivalent_point (t : AlgebraDual.{u, u} A) : Prop := t ∈ (univ : Set _)
-- @node: ass:equivalent-subalgebra-algebra
/-- For [a nonunital C-star algebra](hyp:A), the [algebra assumption for the subalgebra
equivalence](goal) says that the algebra is separable and Type I. -/
def equivalent_subalgebra_algebra : Prop := IsSeparableTypeIAlgebra A
-- @node: ass:frank-estimate-algebra
/-- For [a nonunital C-star algebra](hyp:A), the [algebra assumption for the Fell rank
estimate](goal) says that the algebra is separable and Type I. -/
def frank_estimate_algebra : Prop := IsSeparableTypeIAlgebra A
-- @node: ass:frank-form-algebra
/-- For [a nonunital C-star algebra](hyp:A), the [algebra assumption for the Fell rank
formula](goal) says that the algebra is separable and Type I. -/
def frank_form_algebra : Prop := IsSeparableTypeIAlgebra A
-- @node: ass:frank-form-sections
/-- For [a nonunital C-star algebra](hyp:A) and [a point of its representation dual](hyp:t),
the [section assumption for the Fell rank formula](goal) says that at least one positive
local section exists at that point. -/
def frank_form_sections (t : AlgebraDual.{u, u} A) : Prop := Nonempty (PositiveLocalSection A t)
-- @node: ass:mu-char-objects
/-- For [a nonunital C-star algebra](hyp:A), [a natural number](hyp:k), and
[a point of its representation dual](hyp:t), the [multiplicity characterization
assumption](goal) requires [the number to be strictly positive](step:1) and
[the point to belong to the whole dual space](step:2). -/
def mu_char_objects (k : ℕ) (t : AlgebraDual.{u, u} A) : Prop := 0 < k ∧ t ∈ (univ : Set _)
-- @node: ass:mu-rank-objects
/-- For [a nonunital C-star algebra](hyp:A), [a point of its representation dual](hyp:t),
and [an irreducible Hilbert-space representation](hyp:π), the [multiplicity rank
assumption](goal) requires [the algebra to be separable and Type I](step:1) and
[the point to equal the equivalence class of that representation](step:2). -/
def mu_rank_objects (t : AlgebraDual.{u, u} A) (π : IrreducibleHilbertRepresentation.{u, u} A) :
    Prop := IsSeparableTypeIAlgebra A ∧ t = Quotient.mk _ π
-- @node: ass:mu-rank-finite-multiplicity
/-- For [a nonunital C-star algebra](hyp:A), [an irreducible Hilbert-space
representation](hyp:π), and [a natural number](hyp:M), the [finite upper multiplicity
assumption](goal) says that the representation's upper multiplicity equals that number. -/
def mu_rank_finite_multiplicity (π : IrreducibleHilbertRepresentation.{u, u} A) (M : ℕ) : Prop :=
  upperMultiplicity π = (M : ℕ∞)
-- @node: helper:legacy-pin-24
/-- For [a nonunital C-star algebra](hyp:A) and [a point of its representation dual](hyp:t),
the [empty-section convention](goal) says that if no positive local section exists
at the point, the extended infimum of its point ranks over all such sections is
external infinity. -/
def pin_24 (t : AlgebraDual.{u, u} A) : Prop :=
  IsEmpty (PositiveLocalSection A t) →
    ordinalInfimum (fun s : PositiveLocalSection A t ↦
      pointRank s.weight ⟨t, s.data.2.2.1⟩) = ⊤

/-- For a nonunital C-star algebra and [a point of its representation dual](hyp:t),
[if no positive local section exists there, the extended infimum of the point's
ranks over such sections is external infinity](goal). -/
lemma pin_24_holds (t : AlgebraDual.{u, u} A) : pin_24 A t := by
  classical
  intro hEmpty
  have hNoSections : ¬ Nonempty (PositiveLocalSection A t) := fun h ↦
    hEmpty.false (Classical.choice h)
  simp [pin_24, ordinalInfimum, hNoSections]
/-- For [a nonunital C-star algebra](hyp:A) and [a point of its representation dual](hyp:t),
the [retained section-infimum convention](goal) says that if no positive local section
exists at the point, the extended infimum of its point ranks over such sections is
external infinity. -/
-- @node: pin_28
def pin_28 (t : AlgebraDual.{u, u} A) : Prop := pin_24 A t

-- keep: Preserve pin_28_holds as the proved inhabitant of the retained pinned-reading API in Sections; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- For a nonunital C-star algebra and [a point of its representation dual](hyp:t),
[the retained convention holds: if no positive local section exists there, the extended
infimum of the point's ranks over such sections is external infinity](goal). -/
lemma pin_28_holds (t : AlgebraDual.{u, u} A) : pin_28 A t := pin_24_holds A t

-- @node: helper:legacy-pin-25
/-- For [a nonunital C-star algebra](hyp:A), [a dual point](hyp:t),
[a positive local section at that point](hyp:s), and [an irreducible Hilbert-space
representation](hyp:π), the [section membership condition](goal) says that the
representation's equivalence class belongs to the section's open domain. -/
def pin_25 {t : AlgebraDual.{u, u} A} (s : PositiveLocalSection A t)
    (π : IrreducibleHilbertRepresentation.{u, u} A) : Prop :=
  Quotient.mk _ π ∈ s.U -- @realizes [\pi](class belongs to the section domain)
end Assumptions



end Papers.PedersenFellMooreRanks
