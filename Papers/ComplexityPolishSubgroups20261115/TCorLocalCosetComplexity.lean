module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LocalCosetSection
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace BorelHierarchy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A relative bound at the identity globalizes by subgroup translations and
the open complement of the closure. It uses open-cover gluing for all three
classes, including classes at the first level. -/
theorem localCosetClass_of_identity_neighborhood (H : Subgroup G)
    {α : Ordinal.{0}} (hα : 0 < α) (c : LocalBorelClass)
    {V : Set G} (hV : IsOpen V) (h1 : (1 : G) ∈ V)
    (hLocal : c.Holds V α (Subtype.val ⁻¹' (H : Set G))) :
    c.Holds G α (H : Set G) := by
  let : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let W : Option H → Set G
    | none => (closure (H : Set G))ᶜ
    | some h => (fun x : G ↦ (h : G)⁻¹ * x) ⁻¹' V
  have hOpen (i : Option H) : IsOpen (W i) := by
    cases i with
    | none => exact isClosed_closure.isOpen_compl
    | some h => exact hV.preimage (continuous_const.mul continuous_id)
  have hCover (x : G) : ∃ i, x ∈ W i := by
    by_cases hx : x ∈ closure (H : Set G)
    · let T := (fun y : G ↦ y⁻¹ * x) ⁻¹' V
      have hT : IsOpen T := hV.preimage (continuous_inv.mul continuous_const)
      have hxT : x ∈ T := by
        change x⁻¹ * x ∈ V
        rwa [inv_mul_cancel]
      obtain ⟨h, hhT, hhH⟩ := mem_closure_iff.mp hx T hT hxT
      exact ⟨some ⟨h, hhH⟩, hhT⟩
    · exact ⟨none, hx⟩
  apply localBorelClass_of_open_cover hα c W hOpen hCover
  intro i
  cases i with
  | none =>
    have he : Subtype.val ⁻¹' (H : Set G) = (∅ : Set (W none)) := by
      ext x
      constructor
      · intro hx
        exact x.property (subset_closure hx)
      · exact False.elim
    rw [he]
    exact c.empty_of_pos _ hα
  | some h =>
    let f (x : W (some h)) : V := ⟨(h : G)⁻¹ * x.val, x.property⟩
    have hf : Continuous f := (continuous_const.mul continuous_subtype_val).subtype_mk _
    have hF := hLocal.preimage hf
    have he : f ⁻¹' (Subtype.val ⁻¹' (H : Set G) : Set V) =
        (Subtype.val ⁻¹' (H : Set G) : Set (W (some h))) := by
      ext x
      change (h : G)⁻¹ * x.val ∈ H ↔ x.val ∈ H
      constructor
      · intro hx
        have h' := H.mul_mem h.property hx
        simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h'
      · exact H.mul_mem (H.inv_mem h.property)
    rwa [he] at hF

/-- The exact equivalence for an arbitrary nonempty open U and any of the
three actual pointclasses at positive countable levels. -/
theorem localCosetClass_iff (H : Subgroup G) {U : Set G} (hU : IsOpen U) (hne : U.Nonempty)
    (α : CountableOrdinal) (hα : 1 ≤ α.val) (c : LocalBorelClass) :
    c.Potential α.val (localCosetCarrier H U) ↔ c.Holds G α.val (H : Set G) := by
  constructor
  · intro h
    obtain ⟨V, hV, h1, hLocal⟩ := exists_localCosetClass_of_potential H hU hne c α hα h
    exact localCosetClass_of_identity_neighborhood H (zero_lt_one.trans_le hα) c hV h1 hLocal
  · intro h
    let : PolishSpace U := hU.polishSpace
    let f : U × U → G := fun p ↦ (p.1 : G)⁻¹ * (p.2 : G)
    have hf : Continuous f :=
      (continuous_subtype_val.comp continuous_fst).inv.mul
        (continuous_subtype_val.comp continuous_snd)
    exact ⟨inferInstance, inferInstance, rfl, h.preimage hf⟩

/-- Corollary 3.5 for the actual restriction of the left-coset relation to U. -/
-- @node: thm:cor-local-coset-complexity
theorem cor_local_coset_complexity (H : PolishSubgroup G) {U : Set G}
    (hU : IsOpen U) (hne : U.Nonempty) (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    (PotentialComplexity.Sigma α.val (localCosetCarrier H.subgroup U) ↔
      IsSigma G α.val (H.subgroup : Set G)) ∧
    (PotentialComplexity.Pi α.val (localCosetCarrier H.subgroup U) ↔
      IsPi G α.val (H.subgroup : Set G)) ∧
    (PotentialComplexity.DifferencePi α.val (localCosetCarrier H.subgroup U) ↔
      IsDifferencePi G α.val (H.subgroup : Set G)) :=
  ⟨localCosetClass_iff H.subgroup hU hne α hα .sigma,
    localCosetClass_iff H.subgroup hU hne α hα .pi,
    localCosetClass_iff H.subgroup hU hne α hα .differencePi⟩

end Papers.ComplexityPolishSubgroups20261115
