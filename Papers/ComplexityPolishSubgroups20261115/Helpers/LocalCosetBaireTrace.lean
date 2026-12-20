module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.LocalBorelGluing
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireRestriction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace BorelHierarchy

namespace BorelHierarchy.LocalBorelClass

/-- The existing same-space potential definition for any of the three classes. -/
def Potential (c : LocalBorelClass) {X : Type*} [TopologicalSpace X]
    (α : Ordinal.{0}) (A : Set (X × X)) : Prop :=
  let originalBorel := borel X
  ∃ t : TopologicalSpace X, letI : TopologicalSpace X := t
    PolishSpace X ∧ borel X = originalBorel ∧ c.Holds (X × X) α A

end BorelHierarchy.LocalBorelClass

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The actual restriction of the left-coset equivalence relation to the subtype U. -/
-- @node: def:local-coset-restriction
def localCosetRel (H : Subgroup G) (U : Set G) : Setoid U :=
  Setoid.comap Subtype.val
    ⟨fun x y ↦ (x, y) ∈ CosetComplexity.relation H, CosetComplexity.relation_equivalence H⟩

def localCosetCarrier (H : Subgroup G) (U : Set G) : Set (U × U) :=
  {p | (localCosetRel H U).r p.1 p.2}

omit [TopologicalSpace G] in
theorem localCosetCarrier_eq_preimage (H : Subgroup G) (U : Set G) :
    localCosetCarrier H U =
      (fun p : U × U ↦ ((p.1 : G), (p.2 : G))) ⁻¹' CosetComplexity.relation H :=
  rfl

/-- A separate type presentation for the topology that witnesses potential complexity. -/
def LocalCosetTopoCopy (U : Set G) (_ : TopologicalSpace U) : Type _ := U

instance (U : Set G) (t : TopologicalSpace U) : TopologicalSpace (LocalCosetTopoCopy U t) := t

variable [IsTopologicalGroup G] [PolishSpace G]

omit [Group G] [IsTopologicalGroup G] in
/-- The comeagre continuity theorem on the actual open subtype. -/
-- @node: lem:local-coset-baire-continuity
lemma borel_continuousOn_residual_open {U : Set G} (hU : IsOpen U)
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {f : U → Y} (hf : @Measurable U Y (borel U) (borel Y) f) :
    ∃ C : Set U, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
  let : PolishSpace U := hU.polishSpace
  let : MeasurableSpace U := borel U
  let : MeasurableSpace Y := borel Y
  let : BorelSpace U := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  exact exists_dense_isGδ_continuousOn_of_measurable hf

omit [Group G] [IsTopologicalGroup G] [PolishSpace G] in
/-- Extend a relatively dense Gδ in an open subset to an ambient dense Gδ.
Adding the complement of the closure of U to each open lift preserves its
trace on U and gives ambient density. -/
theorem extend_dense_Gδ_from_open {U : Set G} {C : Set U}
    (hG : IsGδ C) (hDense : Dense C) :
    ∃ D : Set G, D ∈ residual G ∧ ∀ x : U, (x : G) ∈ D ↔ x ∈ C := by
  obtain ⟨O, hO, hEq⟩ := hG.eq_iInter_nat
  choose B hB hBO using fun n ↦ isOpen_induced_iff.mp (hO n)
  let F (n : ℕ) := B n ∪ (closure U)ᶜ
  have hFopen (n : ℕ) : IsOpen (F n) := (hB n).union isClosed_closure.isOpen_compl
  have hFdense (n : ℕ) : Dense (F n) := by
    have hUin : U ⊆ closure (B n) := by
      intro x hx
      have hODense : Dense (O n) := hDense.mono (by rw [hEq]; exact iInter_subset _ n)
      have hImg := image_closure_subset_closure_image (s := O n)
        (continuous_subtype_val : Continuous (Subtype.val : U → G))
        ⟨⟨x, hx⟩, hODense ⟨x, hx⟩, rfl⟩
      apply closure_mono _ hImg
      rintro _ ⟨y, hy, rfl⟩
      rw [← hBO n] at hy
      exact hy
    intro x
    by_cases hx : x ∈ closure U
    · exact closure_mono (subset_union_left) (closure_minimal hUin isClosed_closure hx)
    · exact subset_closure (Or.inr hx)
  refine ⟨⋂ n, F n, ?_, ?_⟩
  · exact countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hFopen n) (hFdense n)
  · intro x
    rw [hEq]
    simp only [mem_iInter]
    refine forall_congr' fun n ↦ ?_
    change (x : G) ∈ B n ∪ (closure U)ᶜ ↔ x ∈ O n
    rw [← hBO n, mem_preimage, mem_union, mem_compl_iff]
    exact or_iff_left (not_not_intro (subset_closure x.property))

omit [IsTopologicalGroup G] in
/-- A potential local complexity bound gives an ambient binary set of that
same actual class, agreeing with the coset relation on a residual trace in U. -/
theorem exists_localCoset_ambientTrace (H : Subgroup G) {U : Set G} (hU : IsOpen U)
    (c : LocalBorelClass) (α : Ordinal.{0}) (hPotential : c.Potential α (localCosetCarrier H U)) :
    ∃ D : Set G, D ∈ residual G ∧ ∃ B : Set (G × G), c.Holds (G × G) α B ∧
      ∀ x ∈ U, ∀ y ∈ U, x ∈ D → y ∈ D →
        ((x, y) ∈ B ↔ (x, y) ∈ CosetComplexity.relation H) := by
  let t₀ : TopologicalSpace U := inferInstance
  obtain ⟨t, hPolish, hBorel, hClass⟩ := hPotential
  let : TopologicalSpace U := t₀
  let Y := LocalCosetTopoCopy U t
  let : TopologicalSpace Y := t
  let : PolishSpace Y := hPolish
  let f : U → Y := fun x ↦ x
  have hf : @Measurable U Y (borel U) (borel Y) f :=
    PotentialComplexity.measurable_identity_of_borel_eq t₀ t hBorel
  obtain ⟨C, hC, hd, hCont⟩ := borel_continuousOn_residual_open hU hf
  obtain ⟨D, hD, hTrace⟩ := extend_dense_Gδ_from_open hC hd
  let J : Set (G × G) := (U ∩ D) ×ˢ (U ∩ D)
  let f₁ (p : J) : U := ⟨p.val.1, p.property.1.1⟩
  let f₂ (p : J) : U := ⟨p.val.2, p.property.2.1⟩
  have hf₁ : Continuous f₁ := continuous_subtype_val.fst.subtype_mk _
  have hf₂ : Continuous f₂ := continuous_subtype_val.snd.subtype_mk _
  have h₁ : MapsTo f₁ univ C := fun p _ ↦
    (hTrace (f₁ p)).mp p.property.1.2
  have h₂ : MapsTo f₂ univ C := fun p _ ↦
    (hTrace (f₂ p)).mp p.property.2.2
  let g (p : J) : Y × Y := (f (f₁ p), f (f₂ p))
  have hg : Continuous g :=
    (hCont.comp_continuous hf₁ (fun p ↦ h₁ (mem_univ p))).prodMk
      (hCont.comp_continuous hf₂ (fun p ↦ h₂ (mem_univ p)))
  let A : Set (Y × Y) := localCosetCarrier H U
  have hA : c.Holds (Y × Y) α A := hClass
  obtain ⟨B, hB, hEq⟩ := (hA.preimage hg).exists_ambient
  refine ⟨D, hD, B, hB, ?_⟩
  intro x hx y hy hxd hyd
  let p : J := ⟨(x, y), ⟨⟨hx, hxd⟩, ⟨hy, hyd⟩⟩⟩
  change p ∈ Subtype.val ⁻¹' B ↔ _
  rw [hEq]
  rfl

end Papers.ComplexityPolishSubgroups20261115
