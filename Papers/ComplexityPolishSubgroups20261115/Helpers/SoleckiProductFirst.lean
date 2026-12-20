module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceStageFunctoriality
public import Mathlib.Topology.NhdsWithin

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

noncomputable section

variable {ι : Type*} [Countable ι] {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]

namespace PolishSubgroup

variable (H : ∀ i, PolishSubgroup (G i))

/-- The actual product topology of the intrinsic Polish subgroup topologies. -/
@[instance_reducible]
def intrinsicPiTopology : TopologicalSpace (∀ i, (H i).subgroup) := by
  letI : ∀ i, TopologicalSpace (H i).subgroup := fun i ↦ (H i).topology
  infer_instance

omit [Countable ι] in
theorem intrinsicPiTopologicalGroup :
    letI := intrinsicPiTopology H
    IsTopologicalGroup (∀ i, (H i).subgroup) := by
  letI : ∀ i, TopologicalSpace (H i).subgroup := fun i ↦ (H i).topology
  exact @Pi.topologicalGroup ι (fun i ↦ (H i).subgroup) _ _
    (fun i ↦ (H i).topologicalGroup)

theorem intrinsicPiPolish :
    letI := intrinsicPiTopology H
    PolishSpace (∀ i, (H i).subgroup) := by
  letI : ∀ i, TopologicalSpace (H i).subgroup := fun i ↦ (H i).topology
  letI : ∀ i, PolishSpace (H i).subgroup := fun i ↦ (H i).polish
  infer_instance

/-- The canonical coordinatewise inclusion in the ambient product. -/
def countableProductInclusion : (∀ i, (H i).subgroup) →* (∀ i, G i) where
  toFun x i := x i
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Countable ι] in
theorem countableProductInclusion_injective : Function.Injective (countableProductInclusion H) := by
  intro x y h
  exact funext fun i ↦ Subtype.ext (congrFun h i)

omit [Countable ι] in
theorem continuous_countableProductInclusion :
    @Continuous _ _ (intrinsicPiTopology H) inferInstance (countableProductInclusion H) := by
  letI : ∀ i, TopologicalSpace (H i).subgroup := fun i ↦ (H i).topology
  exact continuous_pi fun i ↦ (H i).continuous_inclusion.comp (continuous_apply i)

/-- The Polish subgroup of the ambient countable product, equipped with the
product of the intrinsic subgroup topologies. -/
def countableProduct : PolishSubgroup (∀ i, G i) := by
  letI := intrinsicPiTopology H
  letI := intrinsicPiTopologicalGroup H
  letI := intrinsicPiPolish H
  exact ofContinuousInjectiveHom (countableProductInclusion H)
    (continuous_countableProductInclusion H) (countableProductInclusion_injective H)

@[simp] theorem mem_countableProduct (x : ∀ i, G i) :
    x ∈ (countableProduct H).subgroup ↔ ∀ i, x i ∈ (H i).subgroup := by
  change x ∈ (countableProductInclusion H).range ↔ _
  constructor
  · rintro ⟨y, rfl⟩ i
    exact (y i).property
  · intro hx
    exact ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩

theorem countableProduct_carrier :
    ((countableProduct H).subgroup : Set (∀ i, G i)) =
      univ.pi (fun i ↦ ((H i).subgroup : Set (G i))) := by
  ext x
  simp only [SetLike.mem_coe, mem_countableProduct, mem_univ_pi]

/-- The coordinate product of the intrinsic spaces is homeomorphic to the
literal subgroup product, with the same ambient evaluations. -/
def countableProductHomeomorph :
    @Homeomorph (∀ i, (H i).subgroup) (countableProduct H).subgroup
      (intrinsicPiTopology H) (countableProduct H).topology := by
  letI := intrinsicPiTopology H
  letI := intrinsicPiTopologicalGroup H
  letI := intrinsicPiPolish H
  exact rangeHomeomorph (countableProductInclusion H)
    (continuous_countableProductInclusion H) (countableProductInclusion_injective H)

@[simp] theorem coe_countableProductHomeomorph_apply (x : ∀ i, (H i).subgroup) :
    ((countableProductHomeomorph H x : (countableProduct H).subgroup) : ∀ i, G i) =
      fun i ↦ (x i : G i) := by
  letI := intrinsicPiTopology H
  letI := intrinsicPiTopologicalGroup H
  letI := intrinsicPiPolish H
  exact coe_rangeHomeomorph_apply (countableProductInclusion H)
    (continuous_countableProductInclusion H) (countableProductInclusion_injective H) x

/-- Products preserve coordinatewise inclusions as literal subgroup inclusions. -/
theorem countableProduct_mono {K : ∀ i, PolishSubgroup (G i)}
    (h : ∀ i, (H i).subgroup ≤ (K i).subgroup) :
    (countableProduct H).subgroup ≤ (countableProduct K).subgroup := by
  intro x hx
  exact (mem_countableProduct K x).mpr fun i ↦ h i ((mem_countableProduct H x).mp hx i)

end PolishSubgroup

/-- The coordinate projection, bundled only for the map-of-pairs argument. -/
def soleckiProductProjection (i : ι) : (∀ j, G j) →* G i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

open PolishSubgroup Solecki

omit [Countable ι] in
private theorem productInclusion_image_pi (H : ∀ i, PolishSubgroup (G i))
    (U : ∀ i, Set (H i).subgroup) :
    countableProductInclusion H '' univ.pi U =
      univ.pi (fun i ↦ (fun y : (H i).subgroup ↦ (y : G i)) '' U i) := by
  ext x
  simp only [mem_univ_pi]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, (mem_univ_pi.mp hy) i, rfl⟩
  · intro hx
    choose y hU hEq using hx
    exact ⟨y, mem_univ_pi.mpr hU, funext hEq⟩

/-- The first Solecki carrier of the countable product is the literal
coordinatewise product of the first carriers. In the reverse direction a
finite intrinsic box gives simultaneous left and right witnesses. -/
theorem mem_firstCarrier_countableProduct (H : ∀ i, PolishSubgroup (G i)) (x : ∀ i, G i) :
    x ∈ firstCarrier (countableProduct H) ↔ ∀ i, x i ∈ firstCarrier (H i) := by
  constructor
  · intro hx i
    let f := soleckiProductProjection (G := G) i
    have hf : Continuous f := continuous_apply i
    have hm : MapsTo f ((countableProduct H).subgroup : Set (∀ i, G i))
        ((H i).subgroup : Set (G i)) :=
      fun x hx ↦ (mem_countableProduct H x).mp hx i
    exact firstCarrier_mapsTo (countableProduct H) (H i) f
      ((countableProduct H).restrictHom (H i) f hm) hf
      ((countableProduct H).continuous_restrictHom (H i) f hf hm) (fun _ ↦ rfl) hx
  · intro hx V hV hOne
    classical
    letI : ∀ i, TopologicalSpace (H i).subgroup := fun i ↦ (H i).topology
    let : TopologicalSpace (countableProduct H).subgroup := (countableProduct H).topology
    let e := countableProductHomeomorph H
    have hOpen : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
    have heOne : e 1 = 1 :=
      Subtype.ext (coe_countableProductHomeomorph_apply H 1)
    have hOnePre : (1 : ∀ i, (H i).subgroup) ∈ e ⁻¹' V := by
      change e 1 ∈ V
      rwa [heOne]
    obtain ⟨s, W, hW, hs⟩ := isOpen_pi_iff.mp hOpen 1 hOnePre
    let U (i : ι) : Set (H i).subgroup := if i ∈ s then W i else univ
    have hUOpen (i : ι) : IsOpen (U i) := by
      by_cases hi : i ∈ s
      · simpa only [U, if_pos hi] using (hW i hi).1
      · simp only [U, if_neg hi, isOpen_univ]
    have hUOne (i : ι) : (1 : (H i).subgroup) ∈ U i := by
      by_cases hi : i ∈ s
      · have hWi : (1 : (H i).subgroup) ∈ W i := (hW i hi).2
        simpa only [U, if_pos hi] using hWi
      · simp only [U, if_neg hi, mem_univ]
    have hVSub : univ.pi U ⊆ e ⁻¹' V := by
      intro y hy
      apply hs
      intro i hi
      simpa only [U, if_pos (show i ∈ s from hi)] using mem_univ_pi.mp hy i
    have hClosure :
        univ.pi (fun i ↦ ambientClosure (H i) (U i)) ⊆
          ambientClosure (countableProduct H) V := by
      change univ.pi (fun i ↦ closure ((fun y : (H i).subgroup ↦ (y : G i)) '' U i)) ⊆ _
      rw [← closure_pi_set, ← productInclusion_image_pi H U]
      apply closure_mono
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨e y, hVSub hy, coe_countableProductHomeomorph_apply H y⟩
    choose a b hLeft hRight using fun i ↦ hx i (U i) (hUOpen i) (hUOne i)
    refine ⟨e a, e b, ?_, ?_⟩
    · apply hClosure
      apply mem_univ_pi.mpr
      intro i
      rw [coe_countableProductHomeomorph_apply H a]
      exact hLeft i
    · apply hClosure
      apply mem_univ_pi.mpr
      intro i
      rw [coe_countableProductHomeomorph_apply H b]
      exact hRight i

/-- In the first stage, equality holds as bundled Polish subgroups. -/
theorem soleckiFirst_countableProduct (H : ∀ i, PolishSubgroup (G i)) :
    soleckiFirstPolishSubgroup (countableProduct H) =
      countableProduct (fun i ↦ soleckiFirstPolishSubgroup (H i)) := by
  apply eq_of_subgroup_eq
  ext x
  rw [mem_countableProduct]
  simpa only [← SetLike.mem_coe, soleckiFirstPolishSubgroup_carrier]
    using mem_firstCarrier_countableProduct H x

end

end Papers.ComplexityPolishSubgroups20261115
