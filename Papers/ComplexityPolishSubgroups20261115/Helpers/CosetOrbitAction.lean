module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Papers.ComplexityPolishSubgroups20261115.CountableStructureCodes

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

variable {A B : Type*} [Group A] [Group B]

/-- The left action of the source group by right translation by inverse images. -/
@[instance_reducible]
def rightCosetAction (i : A →* B) : MulAction A B where
  smul a b := b * (i a)⁻¹
  one_smul b := by
    change b * (i 1)⁻¹ = b
    simp
  mul_smul a a' b := by
    change b * (i (a * a'))⁻¹ = (b * (i a')⁻¹) * (i a)⁻¹
    simp [mul_inv_rev, mul_assoc]

theorem rightCosetAction_orbit_iff (i : A →* B) (x y : B) :
    letI := rightCosetAction i
    (∃ g : A, g • x = y) ↔ (x, y) ∈ relation i.range := by
  let _ := rightCosetAction i
  constructor
  · rintro ⟨a, rfl⟩
    change x⁻¹ * (x * (i a)⁻¹) ∈ i.range
    exact ⟨a⁻¹, by simp⟩
  · rintro ⟨a, ha⟩
    change i a = x⁻¹ * y at ha
    refine ⟨a⁻¹, ?_⟩
    change x * (i a⁻¹)⁻¹ = y
    simp [ha]

theorem continuous_rightCosetAction_smul (i : A →* B)
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B] (hi : Continuous i) :
    letI := rightCosetAction i
    Continuous (fun p : A × B ↦ p.1 • p.2) := by
  exact continuous_snd.mul (hi.comp continuous_fst).inv

open PolishSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- For intrinsic Polish subgroups, the range of the inclusion is exactly the
corresponding subgroup of the intermediate group. -/
theorem mem_inclusion_range_iff {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup)
    (x : K.subgroup) : x ∈ (inclusion h).range ↔ (x : G) ∈ H.subgroup := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

theorem continuous_intrinsic_rightCosetAction {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) :
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace K.subgroup := K.topology
    letI := rightCosetAction (inclusion h)
    Continuous (fun p : H.subgroup × K.subgroup ↦ p.1 • p.2) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  exact continuous_rightCosetAction_smul _ (continuous_subgroup_inclusion h)

/-- The actual orbit relation on the intermediate intrinsic group is the
restriction of the prescribed coset relation. -/
theorem intrinsic_rightCosetOrbit_iff {H K : PolishSubgroup G}
    (h : H.subgroup ≤ K.subgroup) (x y : K.subgroup) :
    letI := rightCosetAction (inclusion h)
    (∃ g : H.subgroup, g • x = y) ↔ ((x : G), (y : G)) ∈ relation H.subgroup := by
  rw [rightCosetAction_orbit_iff]
  exact mem_inclusion_range_iff h (x⁻¹ * y)

theorem measurableSet_intrinsicCosetRelation {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) :
    letI : TopologicalSpace K.subgroup := K.topology
    @MeasurableSet (K.subgroup × K.subgroup) (borel _) (relation (inclusion h).range) := by
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : MeasurableSpace (K.subgroup × K.subgroup) := borel _
  let _ : BorelSpace (K.subgroup × K.subgroup) := ⟨rfl⟩
  let _ : MeasurableSpace G := borel _
  let _ : BorelSpace G := ⟨rfl⟩
  let difference : K.subgroup × K.subgroup → G := fun p ↦ (p.1.val)⁻¹ * p.2.val
  have hIncl := K.continuous_inclusion
  have hCont : Continuous difference :=
    (hIncl.comp continuous_fst).inv.mul (hIncl.comp continuous_snd)
  have hEq : relation (inclusion h).range = difference ⁻¹' (H.subgroup : Set G) := by
    ext p
    exact mem_inclusion_range_iff h (p.1⁻¹ * p.2)
  rw [hEq]
  exact H.borel_carrier.preimage hCont.measurable

open CountableStructures

/-- The Borel inclusion reduces the intrinsic coset relation to its ambient
counterpart, so it preserves classifiability by countable structures. -/
theorem countableStructuresClassifiable_intrinsicCoset {H K : PolishSubgroup G}
    (h : H.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation H.subgroup)) :
    @CountableStructuresClassifiability K.subgroup (@borel K.subgroup K.topology)
      (fun x y ↦ (x, y) ∈ relation (inclusion h).range) := by
  obtain ⟨L, hFn, hRel, f, hf, hReduce⟩ := hAmbient
  refine ⟨L, hFn, hRel, f ∘ Subtype.val, hf.comp K.measurable_inclusion, ?_⟩
  intro x y
  exact (mem_inclusion_range_iff h (x⁻¹ * y)).trans (hReduce x.val y.val)

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
