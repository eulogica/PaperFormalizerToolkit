module
public import Papers.PedersenFellMooreRanks.Helpers.Induced
public import Papers.PedersenFellMooreRanks.Helpers.CitedGroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.SectionEstimate
public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation

/-!
# Restriction and weak containment
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

-- @node: closedSubgroup_locallyCompact
/-- If [a subgroup is closed](hyp:hH) in a locally compact Hausdorff topological group,
then [the subgroup is locally compact in its inherited topology](goal). -/
lemma closedSubgroup_locallyCompact (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    LocallyCompactSpace H := hH.locallyCompactSpace

/-- For [a locally compact Hausdorff topological group](hyp:G) and [a subgroup](hyp:H)
[that is closed](hyp:hH), the [closed-subgroup dual](goal) is obtained by [equipping the
subgroup with its inherited locally compact structure](step:1) and [taking its irreducible
unitary representations up to unitary equivalence](step:2). -/
def ClosedSubgroupDual (H : Subgroup G) (hH : IsClosed (H : Set G)) :=
  letI : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hH
  UnitaryDual H

/-- For [a locally compact Hausdorff topological group](hyp:G), [a unitary
representation](hyp:π), and [a family of classes in the unitary dual](hyp:X), [weak containment
in that family](goal) means that every element of the full group C*-algebra annihilated by the
integrated representations of chosen representatives of all family members is also annihilated
by the integrated representation of the given representation. -/
def groupWeaklyContained (π : GroupUnitaryRepresentation G) (X : Set (UnitaryDual G)) : Prop :=
  HilbertRepresentation.WeaklyContained (groupIntegratedRepresentation G π)
    ((fun σ : UnitaryDual G ↦ groupIntegratedRepresentation G (Quotient.out σ).1) '' X)

/-- For [a locally compact Hausdorff topological group](hyp:G), [a subgroup](hyp:H)
[that is closed](hyp:hH), [a class in the group's unitary dual](hyp:q), and [a family of classes
in the subgroup's unitary dual](hyp:X), [restriction weak containment](goal) is defined by
[using the subgroup's inherited locally compact structure](step:1) and [requiring the restriction
of a chosen representative of the given class to be weakly contained in the family](step:2). -/
def restrictionWeaklyContained (H : Subgroup G) (hH : IsClosed (H : Set G))
    (q : UnitaryDual G) (X : Set (ClosedSubgroupDual G H hH)) : Prop :=
  letI : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hH
  groupWeaklyContained H (restrictUnitary (Quotient.out q).1 H.subtype continuous_subtype_val) X

/-- A homeomorphism transports closure membership to the image set. -/
private lemma homeomorph_mem_closure_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) (x : X) :
    x ∈ closure S ↔ e x ∈ closure (e '' S) := by
  constructor
  · intro hx
    rw [mem_closure_iff] at hx
    rw [mem_closure_iff]
    intro V hV hex
    have hpre : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
    obtain ⟨y, hyV, hyS⟩ := hx (e ⁻¹' V) hpre hex
    exact ⟨e y, by simpa using hyV, ⟨y, hyS, rfl⟩⟩
  · intro hx
    rw [mem_closure_iff] at hx
    rw [mem_closure_iff]
    intro U hU hxU
    let V := e.symm ⁻¹' U
    have hV : IsOpen V := hU.preimage e.symm.continuous
    have hex : e x ∈ V := by
      change e.symm (e x) ∈ U
      simpa using hxU
    obtain ⟨z, hzV, hzImage⟩ := hx V hV hex
    rcases hzImage with ⟨y, hyS, rfl⟩
    have hyU : y ∈ U := by simpa [V] using hzV
    exact ⟨y, hyU, hyS⟩

/-- [A chosen representative of a class in the unitary dual is weakly contained in a family
of classes if and only if the given class belongs to the closure of that family](goal). -/
lemma groupWeaklyContained_iff_mem_closure
    (q : UnitaryDual G) (X : Set (UnitaryDual G)) :
    groupWeaklyContained G (Quotient.out q).1 X ↔ q ∈ closure X := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists G
  have hker (r : UnitaryDual G) :
      (Quotient.out (e r)).1.kernel =
        (groupIntegratedRepresentation G (Quotient.out r).1).kernel := by
    obtain ⟨hπ, hEq⟩ := he (Quotient.out r)
    let s := irreducibleRepresentationSetoid (GroupAlgebra G)
    let πr : IrreducibleHilbertRepresentation (GroupAlgebra G) :=
      ⟨groupIntegratedRepresentation G (Quotient.out r).1, hπ⟩
    have hrEq : e r = Quotient.mk s πr := by
      calc
        e r = e (Quotient.mk (irreducibleGroupRepresentationSetoid G) (Quotient.out r)) :=
          congrArg e (Quotient.out_eq r).symm
        _ = Quotient.mk s πr := hEq
    have hrepEq : Quotient.mk s (Quotient.out (e r)) = Quotient.mk s πr := by
      calc
        Quotient.mk s (Quotient.out (e r)) = e r := Quotient.out_eq _
        _ = Quotient.mk s πr := hrEq
    exact HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact hrepEq)
  have hweak :
      groupWeaklyContained G (Quotient.out q).1 X ↔
        HilbertRepresentation.WeaklyContained (Quotient.out (e q)).1
          ((fun t : AlgebraDual (GroupAlgebra G) ↦ (Quotient.out t).1) '' (e '' X)) := by
    change
      HilbertRepresentation.WeaklyContained
          (groupIntegratedRepresentation G (Quotient.out q).1)
          ((fun r : UnitaryDual G ↦ groupIntegratedRepresentation G (Quotient.out r).1) '' X) ↔
        HilbertRepresentation.WeaklyContained (Quotient.out (e q)).1
          ((fun t : AlgebraDual (GroupAlgebra G) ↦ (Quotient.out t).1) '' (e '' X))
    constructor
    · intro h a hall
      have hall' : ∀ σ : HilbertRepresentation (GroupAlgebra G),
          σ ∈ ((fun r : UnitaryDual G ↦
            groupIntegratedRepresentation G (Quotient.out r).1) '' X) →
          a ∈ σ.kernel := by
        intro σ hσ
        rcases hσ with ⟨r, hr, rfl⟩
        have hmem :
            (Quotient.out (e r)).1 ∈
              ((fun t : AlgebraDual (GroupAlgebra G) ↦ (Quotient.out t).1) '' (e '' X)) :=
          ⟨e r, ⟨r, hr, rfl⟩, rfl⟩
        have h' := hall _ hmem
        rw [hker r] at h'
        exact h'
      rw [hker q]
      exact h a hall'
    · intro h a hall
      have hall' : ∀ σ : HilbertRepresentation (GroupAlgebra G),
          σ ∈ ((fun t : AlgebraDual (GroupAlgebra G) ↦ (Quotient.out t).1) '' (e '' X)) →
          a ∈ σ.kernel := by
        intro σ hσ
        rcases hσ with ⟨t, ht, rfl⟩
        rcases ht with ⟨r, hr, rfl⟩
        have h' := hall _ ⟨r, hr, rfl⟩
        rw [← hker r] at h'
        exact h'
      have hq := h a hall'
      rw [hker q] at hq
      exact hq
  have hweakDual :
      groupWeaklyContained G (Quotient.out q).1 X ↔
        WeaklyContained (e q) (e '' X) :=
    hweak.trans (weaklyContained_iff_representatives (A := GroupAlgebra G)
      (e q) (e '' X)).symm
  exact hweakDual.trans
    ((weaklyContained_iff_mem_closure (A := GroupAlgebra G) (e q) (e '' X)).trans
      (homeomorph_mem_closure_image e X q).symm)

/-- If a unitary representation π of G is weakly contained in a family of classes, then [its
restriction to a closed subgroup H is weakly contained in the family of restrictions](goal)
(Bekka, de la Harpe and Valette 2008, Proposition F.3.4, for a pair of representations). By
`CoefficientApproximation.kernel_le_iff_approximation`, weak containment is approximation of
diagonal coefficients on compact sets, and a compact set of H is compact in G. -/
theorem restrictionWeakContainment_preserved_by_family
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (π : GroupUnitaryRepresentation G) (S : Set (UnitaryDual G)) :
    letI : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hH
    groupWeaklyContained G π S →
    HilbertRepresentation.WeaklyContained
      (groupIntegratedRepresentation H
        (restrictUnitary π H.subtype continuous_subtype_val))
      ((fun σ : UnitaryDual G ↦
        groupIntegratedRepresentation H
          (restrictUnitary (Quotient.out σ).1 H.subtype continuous_subtype_val)) '' S) := by
  let : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hH
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  intro h1
  let τ (i : S) : GroupUnitaryRepresentation G := (Quotient.out i.1).1
  have h2 := (CoefficientApproximation.kernel_le_iff_approximation τ π).mp fun a ha ↦
    h1 a (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact ha ⟨σ, hσ⟩)
  refine fun a ha ↦ (CoefficientApproximation.kernel_le_iff_approximation
    (fun i : S ↦ restrictUnitary (τ i) H.subtype continuous_subtype_val)
      (restrictUnitary π H.subtype continuous_subtype_val)).mpr (fun ξ Q hQ ε hε ↦ ?_) a
        fun i ↦ ha _ ⟨i.1, i.2, rfl⟩
  obtain ⟨n, i, η, hη⟩ := h2 ξ (Subtype.val '' Q) (hQ.image continuous_subtype_val) ε hε
  exact ⟨n, i, η, fun g hg ↦ hη g (mem_image_of_mem _ hg)⟩

-- @node: lem:restriction-continuous
/-- For a subgroup [satisfying the restriction continuity assumption, meaning that it is
closed](hyp:hH), [the classes in the ambient group's unitary dual whose chosen representatives
restrict to representations weakly contained in a fixed family of subgroup-dual classes form
a closed set](goal). -/
lemma restrictionWeakContainment_isClosed (H : Subgroup G)
    (hH : Assumptions.restriction_continuous_groups G H)
    (X : Set (ClosedSubgroupDual G H hH)) :
    IsClosed {q : UnitaryDual G | restrictionWeaklyContained G H hH q X} := by
  classical
  letI : LocallyCompactSpace H := closedSubgroup_locallyCompact G H hH
  let Y : Set (UnitaryDual G) :=
    {r | restrictionWeaklyContained G H hH r X}
  change IsClosed Y
  apply isClosed_of_closure_subset
  intro q hq
  have hY (r : UnitaryDual G) (hr : r ∈ Y) :
      groupWeaklyContained H
        (restrictUnitary (Quotient.out r).1 H.subtype continuous_subtype_val) X := by
    simpa [Y, restrictionWeaklyContained] using hr
  have hG : groupWeaklyContained G (Quotient.out q).1 Y :=
    (groupWeaklyContained_iff_mem_closure G q Y).2 hq
  have hres := restrictionWeakContainment_preserved_by_family G H hH
    (Quotient.out q).1 Y hG
  change groupWeaklyContained H
    (restrictUnitary (Quotient.out q).1 H.subtype continuous_subtype_val) X
  change HilbertRepresentation.WeaklyContained
    (groupIntegratedRepresentation H
      (restrictUnitary (Quotient.out q).1 H.subtype continuous_subtype_val))
    ((fun s : UnitaryDual H ↦
      groupIntegratedRepresentation H (Quotient.out s).1) '' X)
  intro a ha
  apply hres a
  intro σ hσ
  rcases hσ with ⟨r, hrY, rfl⟩
  exact hY r hrY a ha

end Papers.PedersenFellMooreRanks
