module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetSigmaTwoCriterion
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set Filter Topology BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
  [polishG : PolishSpace G]

/-- A multiplicative Borel reduction bound for an ordinary subgroup. -/
theorem isPi_of_measurable_coset_reduction
    {Y : Type*} [tY : TopologicalSpace Y] [polishY : PolishSpace Y]
    (K : Subgroup G) (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (R : Set (Y × Y)) (hR : IsPi (Y × Y) α.val R)
    (f : G → Y) (hf : @Measurable G Y (@borel G tG) (@borel Y tY) f)
    (hRed : ∀ x y : G, x⁻¹ * y ∈ K ↔ (f x, f y) ∈ R) :
    IsPi G α.val (K : Set G) := by
  let : MeasurableSpace G := borel G
  let : MeasurableSpace Y := borel Y
  let : BorelSpace G := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hCG, hCD, hCont⟩ := exists_dense_isGδ_continuousOn_of_measurable hf
  have hC := residual_of_dense_Gδ hCG hCD
  have hPair : ContinuousOn (Prod.map f f) (C ×ˢ C) := hCont.prodMap hCont
  have hp : Continuous (fun p : (C ×ˢ C : Set (G × G)) ↦ Prod.map f f p.val) :=
    continuousOn_iff_continuous_domRestrict.mp hPair
  obtain ⟨B, hB, hBTrace⟩ := (hR.preimage hp).exists_ambient
  have hAgree (x y : G) (hx : x ∈ C) (hy : y ∈ C) : (x, y) ∈ B ↔ x⁻¹ * y ∈ K := by
    have hp : (x, y) ∈ C ×ˢ C := ⟨hx, hy⟩
    have h := Set.ext_iff.mp hBTrace ⟨(x, y), hp⟩
    exact h.trans (hRed x y).symm
  have hOnSquare (x u : G) (hx : x ∈ C) (hxu : x * u ∈ C) :
      (x, x * u) ∈ B ↔ u ∈ K := by
    rw [hAgree x (x * u) hx hxu, inv_mul_cancel_left]
  have hTransform : IsPi (G × G) α.val (VaughtTransforms.star (univ : Set G) B) :=
    VaughtTransforms.isPi_star α hα univ isOpen_univ ⟨1, mem_univ _⟩ B hB
  have hSection : Continuous (fun x : G ↦ ((1 : G), x)) := continuous_const.prodMk continuous_id
  have hEq : (fun x : G ↦ ((1 : G), x)) ⁻¹' VaughtTransforms.star (univ : Set G) B =
      (K : Set G) := by
    ext u
    change IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • (1, u) ∉ B} ↔ u ∈ K
    have hSquare := residual_square_section C hC u
    constructor
    · intro hM
      by_contra hu
      apply (not_isMeagre_of_mem_residual hSquare)
      refine hM.mono ?_
      rintro x ⟨hx, hxu⟩
      refine ⟨mem_univ _, ?_⟩
      change (x * 1, x * u) ∉ B
      rw [mul_one, hOnSquare x u hx hxu]
      exact hu
    · intro hu
      have hM : IsMeagre (C ∩ (fun x : G ↦ x * u) ⁻¹' C)ᶜ := by
        change (C ∩ (fun x : G ↦ x * u) ⁻¹' C)ᶜᶜ ∈ residual G
        rwa [compl_compl]
      refine hM.mono ?_
      rintro x ⟨_, hx⟩ ⟨hCx, hCxu⟩
      apply hx
      change (x * 1, x * u) ∈ B
      rw [mul_one, hOnSquare x u hCx hCxu]
      exact hu
  rw [← hEq]
  exact hTransform.preimage hSection

/-- Proposition 7.3 for Borel subgroups with no intrinsic topology premise. -/
-- @node: prop:prop-borel-multiplicative
lemma prop_borel_multiplicative (K : Subgroup G)
    (_hK : @MeasurableSet G (@borel G tG) (K : Set G))
    (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    PotentialComplexity.Pi α.val (relation K) ↔ IsPi G α.val (K : Set G) := by
  refine ⟨?_, potentialPi_of_isPi K α.val⟩
  rintro ⟨t, hPolish, hBorel, hClass⟩
  exact isPi_of_measurable_coset_reduction (tG := tG) (polishG := polishG)
    (tY := t) (polishY := hPolish) K α hα (relation K) hClass id
    (PotentialComplexity.measurable_identity_of_borel_eq tG t hBorel) (fun _ _ ↦ Iff.rfl)

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
