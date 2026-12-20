module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitClasswiseEmbedding

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set

variable {H X Y : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [PolishSpace H] [MulAction H X]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
  [ContinuousSMul H X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]

/-- The reverse Borel map on the invariant saturation reduces the restricted
relation to the source orbit relation and inverts the original map on classes. -/
theorem measurable_classwise_embedding_orbit (F : Setoid Y)
    (hF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (f : X → Y) (hf : Measurable f)
    (hfRed : ∀ x x', (∃ g : H, g • x = x') ↔ F.r (f x) (f x')) :
    let C : Set Y := {y | ∃ x, F.r (f x) y}
    let forward : X → C := fun x ↦ ⟨f x, ⟨x, F.iseqv.refl _⟩⟩
    MeasurableSet C ∧ (∀ y ∈ C, ∀ z, F.r y z → z ∈ C) ∧ Measurable forward ∧
      ∃ g : C → X, Measurable g ∧ (∀ y, F.r (forward (g y)).val y.val) ∧
        (∀ x, ∃ h : H, h • g (forward x) = x) ∧
        (∀ y z, (∃ h : H, h • g y = g z) ↔ F.r y.val z.val) := by
  let C : Set Y := {y | ∃ x, F.r (f x) y}
  let forward : X → C := fun x ↦ ⟨f x, ⟨x, F.iseqv.refl _⟩⟩
  obtain ⟨hC, g, hg, hInv⟩ := measurable_saturation_and_select_orbit F hF f hf hfRed
  have hSat : ∀ y ∈ C, ∀ z, F.r y z → z ∈ C := by
    rintro y ⟨x, hx⟩ z hyz
    exact ⟨x, F.iseqv.trans hx hyz⟩
  have hForward : Measurable forward := hf.subtype_mk
  refine ⟨hC, hSat, hForward, g, hg, hInv, fun x ↦ (hfRed _ _).mpr (hInv (forward x)), ?_⟩
  intro y z
  rw [hfRed]
  exact ⟨fun h ↦ F.iseqv.trans (F.iseqv.symm (hInv y)) (F.iseqv.trans h (hInv z)),
    fun h ↦ F.iseqv.trans (hInv y) (F.iseqv.trans h (F.iseqv.symm (hInv z)))⟩

end Papers.ComplexityPolishSubgroups20261115
