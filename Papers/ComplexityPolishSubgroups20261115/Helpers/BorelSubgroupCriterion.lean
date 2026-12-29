module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BorelSubgroupMultiplicative

/-!
# The potential complexity of the coset relation of a Borel subgroup

Proposition 3.1 of the arXiv version: for a Borel subgroup of a Polish group and for each of the
classes `Σ_α`, `Π_α` and `D(Π_α)`, the coset relation is potentially in the class if and only if the
subgroup is in the class. The proof is the same for the three classes: on a comeagre square the
relation agrees with a set of the class in the given topology, and the subgroup is recovered from
this set by category quantifiers.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set Filter Topology BorelHierarchy VaughtTransforms
open scoped Ordinal

variable {G : Type*} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
  [polishG : PolishSpace G]

omit polishG in
/-- A set that agrees with the coset relation on a comeagre square determines the subgroup: an
element belongs to it if and only if almost all the translates of its pair are in the set, and also
if and only if the translates that are in the set do not form a meagre set. -/
theorem mem_subgroup_iff_of_agree {K : Subgroup G} {C : Set G} (hC : C ∈ residual G)
    {B : Set (G × G)} (hB : ∀ x ∈ C, ∀ y ∈ C, (x, y) ∈ B ↔ x⁻¹ * y ∈ K) (u : G) :
    (u ∈ K → ((1 : G), u) ∈ star (univ : Set G) B) ∧
      (((1 : G), u) ∈ delta (univ : Set G) B → u ∈ K) := by
  have hSquare := residual_square_section C hC u
  have hOn (x : G) (hx : x ∈ C ∩ (fun x : G ↦ x * u) ⁻¹' C) : (x * 1, x * u) ∈ B ↔ u ∈ K := by
    rw [mul_one, hB x hx.1 _ hx.2, inv_mul_cancel_left]
  have hM : IsMeagre (C ∩ (fun x : G ↦ x * u) ⁻¹' C)ᶜ := by
    rwa [IsMeagre, compl_compl]
  constructor
  · intro hu
    change IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • ((1 : G), u) ∉ B}
    exact hM.mono fun x hx hxC ↦ hx.2 ((hOn x hxC).mpr hu)
  · intro h
    by_contra hu
    refine h (hM.mono ?_)
    rintro x ⟨-, hx⟩ hxC
    exact hu ((hOn x hxC).mp hx)

omit [IsTopologicalGroup G] in
theorem star_subset_delta (B : Set (G × G)) : star (univ : Set G) B ⊆ delta (univ : Set G) B := by
  intro p hp h
  have h1 : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • p ∉ B} := hp
  have h2 : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • p ∈ B} := h
  refine not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty ((h1.union h2).mono ?_)
  intro x _
  by_cases hx : x • p ∈ B
  · exact Or.inr ⟨trivial, hx⟩
  · exact Or.inl ⟨trivial, hx⟩

omit [Group G] [IsTopologicalGroup G] in
/-- A Borel map is continuous on a comeagre square. -/
theorem exists_residual_continuous_square {Y : Type*} [tY : TopologicalSpace Y] [PolishSpace Y]
    {f : G → Y} (hf : @Measurable G Y (@borel G tG) (@borel Y tY) f) :
    ∃ C ∈ residual G, Continuous fun p : (C ×ˢ C : Set (G × G)) ↦ Prod.map f f p.val := by
  let : MeasurableSpace G := borel G
  let : MeasurableSpace Y := borel Y
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hCG, hCD, hCont⟩ := exists_dense_isGδ_continuousOn_of_measurable hf
  exact ⟨C, residual_of_dense_Gδ hCG hCD,
    continuousOn_iff_continuous_domRestrict.mp (hCont.prodMap hCont)⟩

/-- An additive Borel reduction bound for an ordinary subgroup. -/
theorem isSigma_of_measurable_coset_reduction {Y : Type*} [tY : TopologicalSpace Y] [PolishSpace Y]
    (K : Subgroup G) (α : CountableOrdinal) (hα : 1 ≤ α.val) (E : Set (Y × Y))
    (hE : IsSigma (Y × Y) α.val E) (f : G → Y)
    (hf : @Measurable G Y (@borel G tG) (@borel Y tY) f)
    (hRed : ∀ x y : G, x⁻¹ * y ∈ K ↔ (f x, f y) ∈ E) : IsSigma G α.val (K : Set G) := by
  obtain ⟨C, hC, hCont⟩ := exists_residual_continuous_square hf
  obtain ⟨B, hB, hBTrace⟩ := (hE.preimage hCont).exists_ambient
  have hAgree : ∀ x ∈ C, ∀ y ∈ C, (x, y) ∈ B ↔ x⁻¹ * y ∈ K := fun x hx y hy ↦
    (Set.ext_iff.mp hBTrace ⟨(x, y), hx, hy⟩).trans (hRed x y).symm
  have hEq : (fun x : G ↦ ((1 : G), x)) ⁻¹' delta (univ : Set G) B = (K : Set G) := by
    ext u
    exact ⟨(mem_subgroup_iff_of_agree hC hAgree u).2,
      fun hu ↦ star_subset_delta B ((mem_subgroup_iff_of_agree hC hAgree u).1 hu)⟩
  rw [← hEq]
  exact (isSigma_delta α hα univ isOpen_univ ⟨1, mem_univ _⟩ B hB).preimage
    (continuous_const.prodMk continuous_id)

/-- A Borel reduction bound for an ordinary subgroup, for the difference classes. -/
theorem isDifferencePi_of_measurable_coset_reduction {Y : Type*} [tY : TopologicalSpace Y]
    [PolishSpace Y] (K : Subgroup G) (α : CountableOrdinal) (hα : 1 ≤ α.val) (E : Set (Y × Y))
    (hE : IsDifferencePi (Y × Y) α.val E) (f : G → Y)
    (hf : @Measurable G Y (@borel G tG) (@borel Y tY) f)
    (hRed : ∀ x y : G, x⁻¹ * y ∈ K ↔ (f x, f y) ∈ E) : IsDifferencePi G α.val (K : Set G) := by
  obtain ⟨C, hC, hCont⟩ := exists_residual_continuous_square hf
  obtain ⟨B, ⟨P, R, hP, hR, rfl⟩, hBTrace⟩ := (hE.preimage hCont).exists_ambient
  have hAgree : ∀ x ∈ C, ∀ y ∈ C, (x, y) ∈ P \ R ↔ x⁻¹ * y ∈ K := fun x hx y hy ↦
    (Set.ext_iff.mp hBTrace ⟨(x, y), hx, hy⟩).trans (hRed x y).symm
  have hs : Continuous fun x : G ↦ ((1 : G), x) := continuous_const.prodMk continuous_id
  refine ⟨(fun x : G ↦ ((1 : G), x)) ⁻¹' star (univ : Set G) P,
    (fun x : G ↦ ((1 : G), x)) ⁻¹' star (univ : Set G) R,
    (isPi_star α hα univ isOpen_univ ⟨1, mem_univ _⟩ P hP).preimage hs,
    (isPi_star α hα univ isOpen_univ ⟨1, mem_univ _⟩ R hR).preimage hs, ?_⟩
  ext u
  have hu := mem_subgroup_iff_of_agree hC hAgree u
  constructor
  · intro huK
    have h1 : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • ((1 : G), u) ∉ P \ R} := hu.1 huK
    refine ⟨IsMeagre.mono (fun x hx ↦ ?_) h1, fun h2 ↦ ?_⟩
    · exact ⟨trivial, fun h ↦ hx.2 h.1⟩
    have h2' : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • ((1 : G), u) ∉ R} := h2
    refine not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty ((h1.union h2').mono ?_)
    intro x _
    by_cases hx : x • ((1 : G), u) ∈ R
    · exact Or.inl ⟨trivial, fun h ↦ h.2 hx⟩
    · exact Or.inr ⟨trivial, hx⟩
  · rintro ⟨h1, h2⟩
    refine hu.2 fun h3 ↦ h2 ?_
    have h1' : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • ((1 : G), u) ∉ P} := h1
    have h3' : IsMeagre {x : G | x ∈ (univ : Set G) ∧ x • ((1 : G), u) ∈ P \ R} := h3
    refine (h1'.union h3').mono ?_
    rintro x ⟨-, hx⟩
    by_cases hP' : x • ((1 : G), u) ∈ P
    · exact Or.inr ⟨trivial, hP', hx⟩
    · exact Or.inl ⟨trivial, hP'⟩

/-- **Proposition 3.1** of the arXiv version, for the additive classes. -/
theorem potentialSigma_iff_isSigma_of_borel (K : Subgroup G)
    (_hK : @MeasurableSet G (@borel G tG) (K : Set G)) (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    PotentialComplexity.Sigma α.val (relation K) ↔ IsSigma G α.val (K : Set G) := by
  refine ⟨?_, potentialSigma_of_isSigma K α.val⟩
  rintro ⟨t, hPolish, hBorel, hClass⟩
  exact isSigma_of_measurable_coset_reduction (tG := tG) (polishG := polishG) (tY := t) K α hα
    (relation K) hClass id (PotentialComplexity.measurable_identity_of_borel_eq tG t hBorel)
    fun _ _ ↦ Iff.rfl

/-- **Proposition 3.1** of the arXiv version, for the difference classes. -/
theorem potentialDifferencePi_iff_isDifferencePi_of_borel (K : Subgroup G)
    (_hK : @MeasurableSet G (@borel G tG) (K : Set G)) (α : CountableOrdinal) (hα : 1 ≤ α.val) :
    PotentialComplexity.DifferencePi α.val (relation K) ↔ IsDifferencePi G α.val (K : Set G) := by
  refine ⟨?_, potentialDifferencePi_of_isDifferencePi K α.val⟩
  rintro ⟨t, hPolish, hBorel, hClass⟩
  exact isDifferencePi_of_measurable_coset_reduction (tG := tG) (polishG := polishG) (tY := t) K α
    hα (relation K) hClass id (PotentialComplexity.measurable_identity_of_borel_eq tG t hBorel)
    fun _ _ ↦ Iff.rfl

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms CosetComplexity.potentialDifferencePi_iff_isDifferencePi_of_borel
