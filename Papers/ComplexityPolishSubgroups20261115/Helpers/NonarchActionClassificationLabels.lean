module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationRepresentation

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Set Filter Topology TopologicalSpace

universe u v

/-- An enumeration of basic opens, with the empty set available even for an empty space. -/
theorem exists_open_basis_sequence (X : Type v) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ j, IsOpen (B j)) ∧
      ∀ (x : X) W, W ∈ 𝓝 x → ∃ j, x ∈ B j ∧ B j ⊆ W := by
  let C := insert (∅ : Set X) (countableBasis X)
  have hC : C.Countable := (countable_countableBasis X).insert _
  have hNE : C.Nonempty := ⟨∅, mem_insert _ _⟩
  obtain ⟨B, hB⟩ := hC.exists_eq_range hNE
  refine ⟨B, ?_, ?_⟩
  · intro j
    have hj : B j ∈ C := hB ▸ mem_range_self j
    rcases mem_insert_iff.mp hj with h | h
    · rw [h]
      exact isOpen_empty
    · exact isOpen_of_mem_countableBasis h
  · intro x W hW
    obtain ⟨V, hV, hx, hVW⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hW
    obtain ⟨j, rfl⟩ : V ∈ range B := hB ▸ mem_insert_of_mem ∅ hV
    exact ⟨j, hx, hVW⟩

variable {G : Type u} [Group G] [TopologicalSpace G]
  {X : Type v} [TopologicalSpace X] [MulAction G X]

/-- At the coset of a group element, this label is the translate of the
open-subgroup saturation of the given set. The formula ranges over all
representatives of the coset. -/
def cosetOpenLabel {U : ℕ → OpenSubgroup G} (B : Set X) (q : Cosets U) : Set X :=
  {x | ∃ g : G, (QuotientGroup.mk g : G ⧸ (U q.1).toSubgroup) = q.2 ∧ g⁻¹ • x ∈ B}

theorem isOpen_cosetOpenLabel [ContinuousSMul G X] {U : ℕ → OpenSubgroup G}
    {B : Set X} (hB : IsOpen B) (q : Cosets U) : IsOpen (cosetOpenLabel B q) := by
  have hEq : cosetOpenLabel B q =
      ⋃ g : G, ⋃ (_ : (QuotientGroup.mk g : G ⧸ (U q.1).toSubgroup) = q.2),
        (fun x : X ↦ g⁻¹ • x) ⁻¹' B := by
    ext x
    simp [cosetOpenLabel]
  rw [hEq]
  exact isOpen_iUnion fun g ↦ isOpen_iUnion fun _ ↦ hB.preimage (continuous_const_smul g⁻¹)

omit [TopologicalSpace X] in
theorem mem_cosetOpenLabel_smul_iff {U : ℕ → OpenSubgroup G}
    (B : Set X) (h : G) (q : Cosets U) (x : X) :
    h • x ∈ cosetOpenLabel B (h • q) ↔ x ∈ cosetOpenLabel B q := by
  change (∃ g : G, (QuotientGroup.mk g : G ⧸ (U q.1).toSubgroup) =
    h • q.2 ∧ g⁻¹ • (h • x) ∈ B) ↔ _
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨h⁻¹ * g, ?_, ?_⟩
    · have he := congrArg (fun z : G ⧸ (U q.1).toSubgroup ↦ h⁻¹ • z) hg
      simpa [MulAction.Quotient.smul_mk, smul_eq_mul] using he
    · simpa [mul_inv_rev, mul_smul] using hx
  · rintro ⟨g, hg, hx⟩
    refine ⟨h * g, ?_, ?_⟩
    · have he := congrArg (fun z : G ⧸ (U q.1).toSubgroup ↦ h • z) hg
      simpa [MulAction.Quotient.smul_mk, smul_eq_mul] using he
    · simpa [mul_inv_rev, mul_smul] using hx

omit [TopologicalSpace X] in
theorem mem_cosetOpenLabel_base_iff (U : ℕ → OpenSubgroup G) (n : ℕ) (B : Set X) (x : X) :
    x ∈ cosetOpenLabel B (baseCoset U n) ↔ ∃ g : G, g ∈ U n ∧ g⁻¹ • x ∈ B := by
  change (∃ g : G, ((g : G) : G ⧸ (U n).toSubgroup) = QuotientGroup.mk 1 ∧ g⁻¹ • x ∈ B) ↔ _
  simp only [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  rfl

/-- The labels already distinguish points when read on the distinguished
identity cosets. Joint continuity gives a small subgroup and open set whose
saturation contains one point and excludes the other. -/
theorem eq_of_baseCoset_labels [ContinuousSMul G X] [T1Space X]
    (U : ℕ → OpenSubgroup G) (hBasis : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V)
    (B : ℕ → Set X) (hB : ∀ (x : X) W, W ∈ 𝓝 x → ∃ j, x ∈ B j ∧ B j ⊆ W)
    {x y : X}
    (hLabel : ∀ n j, x ∈ cosetOpenLabel (B j) (baseCoset U n) ↔
      y ∈ cosetOpenLabel (B j) (baseCoset U n)) :
    x = y := by
  by_contra hxy
  let O : Set X := {y}ᶜ
  let D : Set (G × X) := (fun p : G × X ↦ p.1 • p.2) ⁻¹' O
  have hO : IsOpen O := isClosed_singleton.isOpen_compl
  have hD : IsOpen D := hO.preimage continuous_smul
  have hxD : ((1 : G), x) ∈ D := by simpa [D, O] using hxy
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hD.mem_nhds hxD)
  obtain ⟨n, hn⟩ := hBasis V hV
  obtain ⟨j, hx, hj⟩ := hB x W hW
  have hAtX : x ∈ cosetOpenLabel (B j) (baseCoset U n) :=
    (mem_cosetOpenLabel_base_iff U n _ x).mpr ⟨1, (U n).one_mem, by simpa using hx⟩
  obtain ⟨g, hg, hy⟩ := (mem_cosetOpenLabel_base_iff U n _ y).mp ((hLabel n j).mp hAtX)
  have hHit : (g, g⁻¹ • y) ∈ D := hVW ⟨hn hg, hj hy⟩
  have hyO : y ∈ O := by simpa [D] using hHit
  exact hyO rfl

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
