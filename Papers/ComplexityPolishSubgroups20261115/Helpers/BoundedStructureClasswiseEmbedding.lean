module

public import Papers.ComplexityPolishSubgroups20261115.CountableStructureCodes
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitClasswiseReductions

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode

open Set

/-- The equivalence relation of the actual relabeling action on bounded codes. -/
def boundedOrbitSetoid (α : CountableOrdinal) : Setoid (BoundedCode α) where
  r c d := ∃ σ : Equiv.Perm ℕ, σ • c = d
  iseqv := {
    refl := fun c ↦ ⟨1, one_smul _ c⟩
    symm := by
      rintro c d ⟨σ, h⟩
      exact ⟨σ⁻¹, by rw [← h, inv_smul_smul]⟩
    trans := by
      rintro c d e ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact ⟨τ * σ, by rw [mul_smul, hσ, hτ]⟩ }

variable {H X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [PolishSpace H] [MulAction H X]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
  [ContinuousSMul H X]

/-- The actual relabeling saturation of a Borel reduction from a Polish group action is
Borel and invariant. On the saturation the reverse reduction inverts the forward
reduction on classes. -/
theorem boundedOrbit_classwise_embedding (α : CountableOrdinal) (f : X → BoundedCode α)
    (hf : Measurable f)
    (hRed : ∀ x x', (∃ g : H, g • x = x') ↔ (boundedOrbitSetoid α).r (f x) (f x')) :
    let F := boundedOrbitSetoid α
    let C : Set (BoundedCode α) := {c | ∃ x, F.r (f x) c}
    let forward : X → C := fun x ↦ ⟨f x, ⟨x, F.iseqv.refl _⟩⟩
    MeasurableSet C ∧
      (∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) ∧ Measurable forward ∧
      ∃ g : C → X, Measurable g ∧ (∀ c, F.r (forward (g c)).val c.val) ∧
        (∀ x, ∃ h : H, h • g (forward x) = x) ∧
        (∀ c d, (∃ h : H, h • g c = g d) ↔ F.r c.val d.val) := by
  let _ : PolishSpace MembershipCode := polish
  have hStandard : StandardBorelSpace (BoundedCode α) := (measurableSet_valid α).standardBorel
  obtain ⟨t, hBorel, hPolish⟩ := hStandard.polish
  obtain ⟨hC, hInvariant, hForward, g, hg, hInvTarget, hInvSource, hReverse⟩ :=
    @measurable_classwise_embedding_orbit H X (BoundedCode α)
      _ _ _ _ _ _ _ _ _ _ _ _ _ t _ hBorel hPolish
      (boundedOrbitSetoid α) (measurableSet_boundedOrbit α) f hf hRed
  exact ⟨hC, fun c hc σ ↦ hInvariant c hc (σ • c) ⟨σ, rfl⟩,
    hForward, g, hg, hInvTarget, hInvSource, hReverse⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.MembershipCode
