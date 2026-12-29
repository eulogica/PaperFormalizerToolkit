module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OrbitClasswiseReductions

/-!
# Borel reductions from coset relations are classwise embeddings

The lemma of Kechris and Macdonald (*Borel equivalence relations and cardinal algebras*, Lemma 3.8)
for the coset relation of a Polish subgroup: a Borel reduction to a Borel equivalence relation on a
standard Borel space has a Borel inverse, up to the equivalence relations, on the saturation of its
range, and this saturation is Borel.
-/

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem classwiseBorelEmbedding_coset {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y] (F : Setoid Y)
    (hF : MeasurableSet {p : Y × Y | F.r p.1 p.2}) (f : K.subgroup → Y)
    (hf : @Measurable K.subgroup Y (@borel K.subgroup K.topology) _ f)
    (hRed : ∀ x y, (x, y) ∈ relation (PolishSubgroup.inclusion hNK).range ↔ F.r (f x) (f y)) :
    letI : MeasurableSpace K.subgroup := @borel K.subgroup K.topology
    let i := PolishSubgroup.inclusion hNK
    let C : Set Y := {y | ∃ x, F.r (f x) y}
    let forward : K.subgroup → C := fun x ↦ ⟨f x, ⟨x, F.iseqv.refl _⟩⟩
    MeasurableSet C ∧ (∀ y ∈ C, ∀ z, F.r y z → z ∈ C) ∧ Measurable forward ∧
      ∃ g : C → K.subgroup, Measurable g ∧
        (∀ y, F.r (f (g y)) y.val) ∧
        (∀ x, (g (forward x), x) ∈ relation i.range) ∧
        (∀ y z, F.r y.val z.val ↔ (g y, g z) ∈ relation i.range) := by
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
  let _ := upgradeStandardBorel Y
  let i := PolishSubgroup.inclusion hNK
  let _ := rightCosetAction i
  let _ : ContinuousSMul N.subgroup K.subgroup := ⟨continuous_intrinsic_rightCosetAction hNK⟩
  have hOrbit (x y : K.subgroup) : (∃ g : N.subgroup, g • x = y) ↔ F.r (f x) (f y) :=
    (rightCosetAction_orbit_iff i x y).trans (hRed x y)
  obtain ⟨hC, hInv, hForward, g, hg, hTarget, hSource, hReverse⟩ :=
    measurable_classwise_embedding_orbit F hF f hf hOrbit
  exact ⟨hC, hInv, hForward, g, hg, hTarget,
    fun x ↦ (rightCosetAction_orbit_iff i _ _).mp (hSource x),
    fun c d ↦ (hReverse c d).symm.trans (rightCosetAction_orbit_iff i _ _)⟩

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Papers.ComplexityPolishSubgroups20261115 in
#print axioms CosetComplexity.classwiseBorelEmbedding_coset
