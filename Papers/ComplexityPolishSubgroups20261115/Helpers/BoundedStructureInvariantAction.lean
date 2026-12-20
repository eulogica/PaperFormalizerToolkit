module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BoundedStructureClasswiseEmbedding
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GaoPolishActionTopologyStatement

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set

/-- The actual permutation action restricted to an invariant subset. -/
@[instance_reducible]
def boundedRestrictedAction {α : CountableOrdinal} (C : Set (BoundedCode α))
    (hC : ∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) : MulAction (Equiv.Perm ℕ) C where
  smul σ c := ⟨σ • c.val, hC c.val c.property σ⟩
  one_smul c := Subtype.ext (one_smul _ c.val)
  mul_smul σ τ c := Subtype.ext (mul_smul σ τ c.val)

theorem continuous_boundedRestrictedAction {α : CountableOrdinal} (C : Set (BoundedCode α))
    (hC : ∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) :
    letI := boundedRestrictedAction C hC
    Continuous (fun p : Equiv.Perm ℕ × C ↦ p.1 • p.2) := by
  let _ := boundedRestrictedAction C hC
  have hInclusion : Continuous (fun p : Equiv.Perm ℕ × C ↦ (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_bounded_relabel α).comp hInclusion).subtype_mk
    (fun p ↦ hC p.2.val p.2.property p.1)

set_option maxHeartbeats 800000 in
/-- The restriction is a Borel action on the induced standard Borel space. -/
theorem standardBorel_and_measurable_boundedRestrictedAction {α : CountableOrdinal}
    (C : Set (BoundedCode α)) (hMeas : MeasurableSet C)
    (hC : ∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) :
    letI := boundedRestrictedAction C hC
    letI : MeasurableSpace (Equiv.Perm ℕ) := borel _
    StandardBorelSpace C ∧ Measurable (fun p : Equiv.Perm ℕ × C ↦ p.1 • p.2) := by
  let _ := boundedRestrictedAction C hC
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel _
  let _ : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
  let _ : PolishSpace MembershipCode := polish
  let _ : StandardBorelSpace (BoundedCode α) := (measurableSet_valid α).standardBorel
  exact ⟨hMeas.standardBorel, (continuous_boundedRestrictedAction C hC).measurable⟩

/-- The published Polish realization applies to the same action and Borel structure.
The source proposition is an explicit input to this bridge. -/
theorem exists_polish_topology_for_boundedRestrictedAction
    (hGao : Literature.Gao446Statement.{0, 0}) {α : CountableOrdinal}
    (C : Set (BoundedCode α)) (hMeas : MeasurableSet C)
    (hC : ∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) :
    letI := boundedRestrictedAction C hC
    ∃ τ : TopologicalSpace C, @PolishSpace C τ ∧
      @borel C τ = inferInstanceAs (MeasurableSpace C) ∧
      @ContinuousSMul (Equiv.Perm ℕ) C _ _ τ := by
  let _ := boundedRestrictedAction C hC
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel _
  let _ : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
  obtain ⟨hStandard, hAction⟩ := standardBorel_and_measurable_boundedRestrictedAction C hMeas hC
  let _ : StandardBorelSpace C := hStandard
  exact hGao (Equiv.Perm ℕ) C hAction

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
