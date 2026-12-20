module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureCodes
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Logic.Denumerable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

open Set Filter Topology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A countable family of open subgroups cofinal in the neighborhoods of the identity. -/
theorem exists_openSubgroup_sequence [NonarchimedeanGroup G] [FirstCountableTopology G] :
    ∃ U : ℕ → OpenSubgroup G, ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V := by
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose U hU using fun n : ℕ ↦
    NonarchimedeanGroup.is_nonarchimedean (V n) (hV.1.mem_iff.mpr ⟨n, trivial, Subset.rfl⟩)
  refine ⟨U, fun W hW ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := hV.1.mem_iff.mp hW
  exact ⟨n, (hU n).trans hn⟩

/-- The disjoint union of the actual left-coset spaces of the chosen open subgroups. -/
abbrev Cosets (U : ℕ → OpenSubgroup G) := Σ n, G ⧸ (U n).toSubgroup

abbrev baseCoset (U : ℕ → OpenSubgroup G) (n : ℕ) : Cosets U :=
  ⟨n, QuotientGroup.mk 1⟩

instance cosetAction (U : ℕ → OpenSubgroup G) : MulAction G (Cosets U) where
  smul g q := ⟨q.1, g • q.2⟩
  one_smul q := congrArg (Sigma.mk q.1) (one_smul G q.2)
  mul_smul g h q := congrArg (Sigma.mk q.1) (mul_smul g h q.2)

theorem smul_baseCoset_eq_iff (U : ℕ → OpenSubgroup G) (g : G) (n : ℕ) :
    g • baseCoset U n = baseCoset U n ↔ g ∈ U n := by
  change (⟨n, (g • QuotientGroup.mk 1 : G ⧸ (U n).toSubgroup)⟩ : Cosets U) =
    ⟨n, QuotientGroup.mk 1⟩ ↔ g ∈ U n
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, Sigma.mk.inj_iff, heq_eq_eq,
    true_and, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  rfl

/-- The disjoint union is countably infinite, even when each quotient is finite. -/
noncomputable def cosetEnumeration [IsTopologicalGroup G] [SecondCountableTopology G]
    (U : ℕ → OpenSubgroup G) : Cosets U ≃ ℕ := by
  letI : ∀ n, Countable (G ⧸ (U n).toSubgroup) := fun n ↦ by
    let _ := QuotientGroup.discreteTopology (U n).isOpen
    exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  letI : Infinite (Cosets U) := Infinite.of_injective (baseCoset U)
    (fun _ _ h ↦ congrArg Sigma.fst h)
  exact Classical.choice (inferInstance : Nonempty (Cosets U ≃ ℕ))

variable [IsTopologicalGroup G] [SecondCountableTopology G]

/-- The permutation representation is the left-coset action with the vertices
renamed by the fixed enumeration. -/
noncomputable def cosetRepresentation (U : ℕ → OpenSubgroup G) : G →* Equiv.Perm ℕ where
  toFun g := (cosetEnumeration U).symm.trans
    ((MulAction.toPerm g : Equiv.Perm (Cosets U)).trans (cosetEnumeration U))
  map_one' := by
    ext n
    simp
  map_mul' g h := by
    ext n
    simp [Equiv.Perm.mul_apply, mul_smul]

theorem cosetRepresentation_apply (U : ℕ → OpenSubgroup G) (g : G) (q : Cosets U) :
    cosetRepresentation U g (cosetEnumeration U q) = cosetEnumeration U (g • q) := by
  simp [cosetRepresentation]

theorem cosetRepresentation_fix_base_iff (U : ℕ → OpenSubgroup G) (g : G) (n : ℕ) :
    cosetRepresentation U g (cosetEnumeration U (baseCoset U n)) =
      cosetEnumeration U (baseCoset U n) ↔ g ∈ U n := by
  rw [cosetRepresentation_apply, (cosetEnumeration U).injective.eq_iff, smul_baseCoset_eq_iff]

theorem continuous_cosetRepresentation_coordinate (U : ℕ → OpenSubgroup G) (k : ℕ) :
    Continuous (fun g : G ↦ cosetRepresentation U g k) := by
  let e := cosetEnumeration U
  let q := e.symm k
  let _ := QuotientGroup.discreteTopology (U q.1).isOpen
  have hq : Continuous (fun g : G ↦ g • q.2) := continuous_id.smul continuous_const
  have he : Continuous (fun z : G ⧸ (U q.1).toSubgroup ↦ e ⟨q.1, z⟩) :=
    continuous_of_discreteTopology
  apply (he.comp hq).congr
  intro g
  change e (g • q) = cosetRepresentation U g k
  have h := cosetRepresentation_apply U g q
  simpa only [q, e, Equiv.apply_symm_apply] using h.symm

theorem continuous_cosetRepresentation (U : ℕ → OpenSubgroup G) :
    Continuous (cosetRepresentation U) := by
  have hForward : IsInducing (fun σ : Equiv.Perm ℕ ↦ (σ : ℕ → ℕ)) :=
    ⟨permPairTopology_eq_forwardPointwise⟩
  apply hForward.continuous_iff.mpr
  exact continuous_pi (continuous_cosetRepresentation_coordinate U)

/-- Stabilizers of the enumerated base cosets recover the original topology. -/
theorem cosetRepresentation_isInducing (U : ℕ → OpenSubgroup G)
    (hBasis : ∀ V ∈ 𝓝 (1 : G), ∃ n, (U n : Set G) ⊆ V) :
    IsInducing (cosetRepresentation U) := by
  rw [IsTopologicalGroup.isInducing_iff_nhds_one]
  apply le_antisymm
  · have h := (continuous_cosetRepresentation U).continuousAt (x := (1 : G))
    exact (by simpa only [ContinuousAt, map_one] using h :
      Tendsto (cosetRepresentation U) (𝓝 1) (𝓝 1)).le_comap
  · apply Filter.le_def.mpr
    intro V hV
    obtain ⟨n, hn⟩ := hBasis V hV
    let k := cosetEnumeration U (baseCoset U n)
    let W : Set (Equiv.Perm ℕ) := (fun σ : Equiv.Perm ℕ ↦ σ k) ⁻¹' {k}
    have hOpen : IsOpen W := (isOpen_discrete ({k} : Set ℕ)).preimage (continuous_perm_apply k)
    have hOne : (1 : Equiv.Perm ℕ) ∈ W := rfl
    exact Filter.mem_comap.mpr ⟨W, hOpen.mem_nhds hOne, fun g hg ↦
      hn ((cosetRepresentation_fix_base_iff U g n).mp hg)⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
