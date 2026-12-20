module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Both full-group transforms preserve a left-invariant subgroup. The difference-class
case takes the difference of the comeagre transforms of its two multiplicative terms. -/
-- @node: thm:corollary-relativize
theorem corollary_relativize (H : PolishSubgroup G) (a b : CountableOrdinal) (L : Subgroup G)
    (hHL : H.subgroup ≤ L) (_hL : @MeasurableSet G (borel G) (L : Set G)) :
    let S := soleckiStage H a
    letI : TopologicalSpace S.subgroup := S.topology
    let C := S.subgroup.subtype ⁻¹' (L : Set G)
    (BorelHierarchy.IsSigma G (1 + a.val + b.val) (L : Set G) →
      BorelHierarchy.IsSigma S.subgroup (1 + b.val) C) ∧
    (BorelHierarchy.IsPi G (1 + a.val + b.val) (L : Set G) →
      BorelHierarchy.IsPi S.subgroup (1 + b.val) C) ∧
    (BorelHierarchy.IsDifferencePi G (1 + a.val + b.val) (L : Set G) →
      BorelHierarchy.IsDifferencePi S.subgroup (1 + b.val) C) := by
  let S := soleckiStage H a
  let : TopologicalSpace S.subgroup := S.topology
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let U : Set H.subgroup := univ
  have hInv (g : H.subgroup) (x : G) : g • x ∈ L ↔ x ∈ L := by
    change (g : G) * x ∈ L ↔ x ∈ L
    constructor
    · intro hg
      simpa only [inv_mul_cancel_left] using (L.mul_mem (L.inv_mem (hHL g.property)) hg)
    · exact L.mul_mem (hHL g.property)
  have hU : ¬IsMeagre U := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  have hDelta : VaughtTransforms.delta U (L : Set G) = (L : Set G) := by
    ext x
    change (¬IsMeagre {g : H.subgroup | g ∈ U ∧ g • x ∈ L}) ↔ x ∈ L
    simp only [hInv]
    by_cases hx : x ∈ L
    · simpa [hx] using hU
    · simp [hx, IsMeagre.empty]
  have hStar : VaughtTransforms.star U (L : Set G) = (L : Set G) :=
    PolishSubgroup.star_univ_subgroup H L hHL
  obtain ⟨hSigma, hPi⟩ := relativize H a b U isOpen_univ
  refine ⟨fun h ↦ hDelta ▸ hSigma _ h, fun h ↦ hStar ▸ hPi _ h, ?_⟩
  rintro ⟨P, Q, hP, hQ, hEq⟩
  refine ⟨S.subgroup.subtype ⁻¹' VaughtTransforms.star U P,
    S.subgroup.subtype ⁻¹' VaughtTransforms.star U Q, hPi P hP, hPi Q hQ, ?_⟩
  rw [← preimage_sdiff]
  congr 1
  ext x
  have hSections (g : H.subgroup) : (g • x ∈ P ∧ g • x ∉ Q) ↔ x ∈ L := by
    have h := hInv g x
    change g • x ∈ (L : Set G) ↔ x ∈ L at h
    rwa [hEq] at h
  change x ∈ L ↔ IsMeagre {g : H.subgroup | g ∈ U ∧ g • x ∉ P} ∧
    ¬IsMeagre {g : H.subgroup | g ∈ U ∧ g • x ∉ Q}
  constructor
  · intro hx
    have hAll (g : H.subgroup) := (hSections g).mpr hx
    constructor
    · apply IsMeagre.empty.mono
      intro g hg
      exact (hg.2 (hAll g).1).elim
    · intro hQ'
      have hSubset : U ⊆ {g : H.subgroup | g ∈ U ∧ g • x ∉ Q} :=
        fun g hg ↦ ⟨hg, (hAll g).2⟩
      exact hU (hQ'.mono hSubset)
  · rintro ⟨hP', hQ'⟩
    by_contra hx
    apply hQ' (hP'.mono ?_)
    intro g hg
    exact ⟨hg.1, fun hp ↦ hx ((hSections g).mp ⟨hp, hg.2⟩)⟩

end Papers.ComplexityPolishSubgroups20261115
