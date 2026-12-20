module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BoundedStructureClasswiseEmbedding
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set CountableStructures CountableStructures.MembershipCode

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The actual classwise embedding used in Theorem 7.7. It constructs the Borel
selection for this continuous coset action and bounded-code target. -/
-- @node: lem:classwise-borel-embedding
theorem classwiseBorelEmbedding_intrinsicCoset {N K : PolishSubgroup G}
    (hNK : N.subgroup ≤ K.subgroup) (α : CountableOrdinal) (f : K.subgroup → BoundedCode α)
    (hf : @Measurable K.subgroup (BoundedCode α) (@borel K.subgroup K.topology) _ f)
    (hRed : ∀ x y, (x, y) ∈ relation (PolishSubgroup.inclusion hNK).range ↔
      (boundedOrbitSetoid α).r (f x) (f y)) :
    letI : MeasurableSpace K.subgroup := @borel K.subgroup K.topology
    let i := PolishSubgroup.inclusion hNK
    let F := boundedOrbitSetoid α
    let C : Set (BoundedCode α) := {c | ∃ x, F.r (f x) c}
    let forward : K.subgroup → C := fun x ↦ ⟨f x, ⟨x, F.iseqv.refl _⟩⟩
    MeasurableSet C ∧ (∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C) ∧ Measurable forward ∧
      ∃ g : C → K.subgroup, Measurable g ∧
        (∀ c, F.r (forward (g c)).val c.val) ∧
        (∀ x, (g (forward x), x) ∈ relation i.range) ∧
        (∀ c d, F.r c.val d.val ↔ (g c, g d) ∈ relation i.range) := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : PolishSpace N.subgroup := N.polish
  let _ : PolishSpace K.subgroup := K.polish
  let _ : IsTopologicalGroup N.subgroup := N.topologicalGroup
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let _ : MeasurableSpace N.subgroup := borel _
  let _ : MeasurableSpace K.subgroup := borel _
  let _ : BorelSpace N.subgroup := ⟨rfl⟩
  let _ : BorelSpace K.subgroup := ⟨rfl⟩
  let i := PolishSubgroup.inclusion hNK
  let _ := rightCosetAction i
  let _ : ContinuousSMul N.subgroup K.subgroup := ⟨continuous_intrinsic_rightCosetAction hNK⟩
  have hOrbit (x y : K.subgroup) :
      (∃ g : N.subgroup, g • x = y) ↔ (boundedOrbitSetoid α).r (f x) (f y) :=
    (rightCosetAction_orbit_iff i x y).trans (hRed x y)
  obtain ⟨hC, hInv, hForward, g, hg, hTarget, hSource, hReverse⟩ :=
    boundedOrbit_classwise_embedding α f hf hOrbit
  exact ⟨hC, hInv, hForward, g, hg, hTarget,
    fun x ↦ (rightCosetAction_orbit_iff i _ _).mp (hSource x),
    fun c d ↦ (hReverse c d).symm.trans (rightCosetAction_orbit_iff i _ _)⟩

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
