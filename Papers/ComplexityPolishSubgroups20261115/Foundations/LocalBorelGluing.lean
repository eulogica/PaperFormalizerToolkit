module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelativeExtension
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set TopologicalSpace Order

/-- The three actual pointclasses considered in the local coset theorem. -/
inductive LocalBorelClass where
  | sigma
  | pi
  | differencePi

namespace LocalBorelClass

def Holds (c : LocalBorelClass) (X : Type*) [TopologicalSpace X]
    (α : Ordinal.{0}) (A : Set X) : Prop :=
  match c with
  | .sigma => IsSigma X α A
  | .pi => IsPi X α A
  | .differencePi => IsDifferencePi X α A

theorem Holds.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : LocalBorelClass} {α : Ordinal.{0}} {A : Set Y} (h : c.Holds Y α A)
    {f : X → Y} (hf : Continuous f) : c.Holds X α (f ⁻¹' A) := by
  cases c
  · exact IsSigma.preimage h hf
  · exact IsPi.preimage h hf
  · exact IsDifferencePi.preimage h hf

theorem Holds.exists_ambient {X : Type*} [TopologicalSpace X]
    {c : LocalBorelClass} {α : Ordinal.{0}} {S : Set X} {A : Set S} (h : c.Holds S α A) :
    ∃ B : Set X, c.Holds X α B ∧ Subtype.val ⁻¹' B = A := by
  cases c
  · exact IsSigma.exists_ambient h
  · exact IsPi.exists_ambient h
  · exact IsDifferencePi.exists_ambient h

theorem empty_of_pos (c : LocalBorelClass) (X : Type*) [TopologicalSpace X]
    {α : Ordinal.{0}} (hα : 0 < α) : c.Holds X α ∅ := by
  have hEmpty : IsPi X α ∅ := by
    change IsSigma X α (∅ : Set X)ᶜ
    rw [compl_empty]
    exact IsSigma.univ_of_pos hα
  cases c
  · exact IsSigma.empty_of_pos hα
  · exact hEmpty
  · exact ⟨∅, ∅, hEmpty, hEmpty, (empty_sdiff _).symm⟩

end LocalBorelClass

theorem IsSigma.image_openSubtype_of_pos {X : Type*} [PseudoMetricSpace X]
    {α : Ordinal.{0}} (hα : 0 < α) {U : Set X} (hU : IsOpen U) {A : Set U}
    (hA : IsSigma U α A) : IsSigma X α (Subtype.val '' A) := by
  obtain ⟨B, hB, hEq⟩ := hA.exists_ambient
  have hImage : Subtype.val '' A = B ∩ U := by
    rw [← hEq]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, hx, rfl⟩
  rw [hImage]
  exact hB.inter_of_pos hα (IsSigma.mono (IsSigma.openSet hU) zero_lt_one
    (Order.one_le_iff_ne_zero.mpr hα.ne'))

theorem IsSigma.iUnion_countable_of_pos {X ι : Type*} [TopologicalSpace X] [Countable ι]
    {α : Ordinal.{0}} (hα : 0 < α) {A : ι → Set X} (hA : ∀ i, IsSigma X α (A i)) :
    IsSigma X α (⋃ i, A i) := by
  by_cases hOne : α = 1
  · subst α
    exact IsSigma.openSet (isOpen_iUnion fun i ↦ (isSigma_one_iff X).mp (hA i))
  have hOneLt := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr hα.ne') (Ne.symm hOne)
  choose F q hF hEq using fun i ↦ (hA i).exists_iUnion_lowerPi hOneLt
  simp_rw [hEq]
  have hUnion : (⋃ i, ⋃ n, F i n) = ⋃ p : ι × ℕ, F p.1 p.2 := by
    ext x
    simp only [mem_iUnion, Prod.exists]
  rw [hUnion]
  exact IsSigma.iUnion_lowerPi hα (fun p : ι × ℕ ↦ F p.1 p.2) (fun p ↦ q p.1 p.2)
    (fun p ↦ hF p.1 p.2)

/-- The set satisfying all relative Pi conditions on a countable open cover
is itself Pi. Its complement is a union of open-subspace additive pieces. -/
theorem isPi_forall_open_requirement {X ι : Type*} [PseudoMetricSpace X] [Countable ι]
    {α : Ordinal.{0}} (hα : 0 < α)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (P : ∀ i, Set (U i))
    (hP : ∀ i, IsPi (U i) α (P i)) :
    IsPi X α {x | ∀ (i : ι) (hx : x ∈ U i), (⟨x, hx⟩ : U i) ∈ P i} := by
  classical
  change IsSigma X α {x | ∀ (i : ι) (hx : x ∈ U i), (⟨x, hx⟩ : U i) ∈ P i}ᶜ
  have hEq :
      {x | ∀ (i : ι) (hx : x ∈ U i), (⟨x, hx⟩ : U i) ∈ P i}ᶜ =
        ⋃ i, Subtype.val '' (P i)ᶜ := by
    ext x
    constructor
    · intro hx
      change ¬ ∀ (i : ι) (hi : x ∈ U i), (⟨x, hi⟩ : U i) ∈ P i at hx
      push Not at hx
      obtain ⟨i, hxi, h⟩ := hx
      exact mem_iUnion.mpr ⟨i, ⟨⟨x, hxi⟩, h, rfl⟩⟩
    · intro hx hh
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy (hh i y.property)
  rw [hEq]
  exact IsSigma.iUnion_countable_of_pos hα fun i ↦
    IsSigma.image_openSubtype_of_pos hα (hU i) (hP i)

/-- The three pointclasses are local for countable open covers. For differences,
glue the two multiplicative witnesses by imposing all the requirements on each
point. On the first global witness, failure of the second condition is independent
of the choice of patch. -/
theorem localBorelClass_of_countable_open_cover {X ι : Type*} [PseudoMetricSpace X] [Countable ι]
    {α : Ordinal.{0}} (hα : 0 < α) (c : LocalBorelClass)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    (A : Set X) (hA : ∀ i, c.Holds (U i) α (Subtype.val ⁻¹' A)) :
    c.Holds X α A := by
  classical
  cases c with
  | sigma =>
    change IsSigma X α A
    have hEq : A = ⋃ i, Subtype.val '' (Subtype.val ⁻¹' A : Set (U i)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := hCover x
        exact mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
      · intro hx
        obtain ⟨_, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact hy
    rw [hEq]
    exact IsSigma.iUnion_countable_of_pos hα fun i ↦
      IsSigma.image_openSubtype_of_pos hα (hU i) (hA i)
  | pi =>
    change IsPi X α A
    have h := isPi_forall_open_requirement hα U hU
      (fun i ↦ Subtype.val ⁻¹' A) hA
    convert h using 1
    ext x
    constructor
    · exact fun hx _ _ ↦ hx
    · intro hx
      obtain ⟨i, hi⟩ := hCover x
      exact hx i hi
  | differencePi =>
    change IsDifferencePi X α A
    have hLocal (i : ι) : IsDifferencePi (U i) α (Subtype.val ⁻¹' A) := hA i
    choose P Q hP hQ hEq using hLocal
    let P₀ : Set X := {x | ∀ (i : ι) (hx : x ∈ U i), (⟨x, hx⟩ : U i) ∈ P i}
    let Q₀ : Set X := {x | ∀ (i : ι) (hx : x ∈ U i), (⟨x, hx⟩ : U i) ∈ Q i}
    refine ⟨P₀, Q₀, isPi_forall_open_requirement hα U hU P hP,
      isPi_forall_open_requirement hα U hU Q hQ, ?_⟩
    ext x
    have hTrace (i : ι) (hi : x ∈ U i) :
        x ∈ A ↔ (⟨x, hi⟩ : U i) ∈ P i ∧ (⟨x, hi⟩ : U i) ∉ Q i := by
      change (⟨x, hi⟩ : U i) ∈ Subtype.val ⁻¹' A ↔ _
      rw [hEq]
      rfl
    constructor
    · intro hx
      refine ⟨fun i hi ↦ ((hTrace i hi).mp hx).1, fun h ↦ ?_⟩
      obtain ⟨i, hi⟩ := hCover x
      exact ((hTrace i hi).mp hx).2 (h i hi)
    · intro hx
      by_contra hNot
      apply hx.2
      intro i hi
      by_contra hQnot
      exact hNot ((hTrace i hi).mpr ⟨hx.1 i hi, hQnot⟩)

/-- Countable extraction from an arbitrary open cover preserves the same
gluing argument and covers all three pointclasses. -/
theorem localBorelClass_of_open_cover {X ι : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] {α : Ordinal.{0}} (hα : 0 < α)
    (c : LocalBorelClass) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hCover : ∀ x : X, ∃ i, x ∈ U i) (A : Set X)
    (hA : ∀ i, c.Holds (U i) α (Subtype.val ⁻¹' A)) : c.Holds X α A := by
  obtain ⟨I, hI, hEq⟩ := isOpen_iUnion_countable U hU
  let : Countable I := hI.to_subtype
  apply localBorelClass_of_countable_open_cover hα c (fun i : I ↦ U i.val)
    (fun i ↦ hU i.val) _ A (fun i ↦ hA i.val)
  intro x
  have hx : x ∈ ⋃ i ∈ I, U i := by
    rw [hEq]
    exact mem_iUnion.mpr (hCover x)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
  exact ⟨⟨i, hiI⟩, hxi⟩

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy
