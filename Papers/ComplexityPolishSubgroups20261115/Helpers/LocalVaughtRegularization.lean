module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtStarCover
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtCountableOperations
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiClosedTransform
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter TopologicalSpace Topology VaughtTransforms CosetComplexity

private lemma isMeagre_sdiff_iff_subset_closure {X : Type*} [TopologicalSpace X]
    [BaireSpace X] {T U : Set X} (hT : IsGδ T) (hU : IsOpen U) :
    IsMeagre (U \ T) ↔ U ⊆ closure T := by
  constructor
  · intro h x hx
    by_contra hxT
    have hOpen : IsOpen (U ∩ (closure T)ᶜ) := hU.inter isClosed_closure.isOpen_compl
    apply not_isMeagre_of_isOpen hOpen ⟨x, hx, hxT⟩
    apply h.mono
    intro y hy
    change y ∈ U ∧ y ∉ T
    exact ⟨hy.1, fun hz ↦ hy.2 (subset_closure hz)⟩
  · intro h
    obtain ⟨O, hO, hEq⟩ := hT.eq_iInter_nat
    have hPiece (n : ℕ) : IsMeagre (closure T ∩ (O n)ᶜ) := by
      apply IsNowhereDense.isMeagre
      change interior (closure (closure T ∩ (O n)ᶜ)) = ∅
      rw [(isClosed_closure.inter (hO n).isClosed_compl).closure_eq]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxT : x ∈ closure T := (interior_subset hx).1
      obtain ⟨y, hyInt, hyT⟩ := mem_closure_iff.mp hxT _ isOpen_interior hx
      exact (interior_subset hyInt).2 (mem_iInter.mp (hEq ▸ hyT) n)
    apply (isMeagre_iUnion hPiece).mono
    intro x hx
    refine mem_iUnion.mpr ?_
    have hxO : x ∉ ⋂ n, O n := hEq ▸ hx.2
    obtain ⟨n, hn⟩ := not_forall.mp (fun hAll ↦ hxO (mem_iInter.mpr hAll))
    exact ⟨n, h hx.1, hn⟩

private lemma isGδ_star_local {A X : Type*} [TopologicalSpace A] [BaireSpace A]
    [SecondCountableTopology A] [TopologicalSpace X] [SMul A X] [ContinuousSMul A X]
    {U : Set A} {B : Set X} (hU : IsOpen U) (hB : IsGδ B) : IsGδ (star U B) := by
  obtain ⟨O, hO, rfl⟩ := hB.eq_iInter_nat
  rw [star_iInter]
  apply IsGδ.iInter
  intro n
  have hEq : star U (O n) = ⋂ W : BasicWithin U, delta (U ∩ (W.1 : Set A)) (O n) := by
    ext x
    let T : Set A := {h | h • x ∈ O n}
    have hT : IsOpen T := (hO n).preimage (continuous_id.smul continuous_const)
    change IsMeagre (U \ T) ↔ x ∈ ⋂ W : BasicWithin U, delta (U ∩ (W.1 : Set A)) (O n)
    rw [isMeagre_sdiff_iff_subset_closure hT.isGδ hU, mem_iInter]
    constructor
    · intro h W
      have hW := hU.inter (isOpen_of_mem_countableBasis W.1.2)
      obtain ⟨w, hw⟩ := W.property
      exact not_isMeagre_of_isOpen (hW.inter hT) (mem_closure_iff.mp (h hw.1) _ hW hw)
    · intro h x' hx'
      apply mem_closure_iff.mpr
      intro Z hZ hxZ
      obtain ⟨W, hW, hxW, hWZ⟩ :=
        (isBasis_countableBasis A).exists_subset_of_mem_open (show x' ∈ U ∩ Z from ⟨hx', hxZ⟩)
          (hU.inter hZ)
      let w : BasicWithin U := ⟨⟨W, hW⟩, ⟨x', hx', hxW⟩⟩
      obtain ⟨y, hy⟩ := nonempty_of_not_isMeagre (h w)
      exact ⟨y, (hWZ hy.1.2).2, hy.2⟩
  rw [hEq]
  exact IsGδ.iInter_of_isOpen fun W ↦
    isOpen_delta_of_isOpen (hU.inter (isOpen_of_mem_countableBasis W.1.2)) (hO n)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A countable ambient `Gδ` cover of a Polish subgroup gives an ambient `Gδ` set in the
subgroup which contains an intrinsic identity neighborhood. This uses the right-translation
Vaught transforms of the given pieces. -/
theorem exists_isGδ_intrinsic_identity_nhds_of_cover (H : PolishSubgroup G) (B : ℕ → Set G)
    (hB : ∀ j, IsGδ (B j)) (hCover : (H.subgroup : Set G) = ⋃ j, B j) :
    ∃ A : Set G, IsGδ A ∧ A ⊆ (H.subgroup : Set G) ∧
      (fun x : H.subgroup ↦ (x : G)) ⁻¹' A ∈ @nhds H.subgroup H.topology 1 := by
  classical
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ : MulAction H.subgroup G := rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨continuous_rightCosetAction_smul H.subgroup.subtype H.continuous_inclusion⟩
  let C (j : ℕ) : Set H.subgroup := (fun x : H.subgroup ↦ (x : G)) ⁻¹' B j
  have hC (j : ℕ) : IsGδ (C j) := IsGδ.preimage H.continuous_inclusion (hB j)
  let U (i : countableBasis H.subgroup) : Set H.subgroup := i.val
  have hU (i : countableBasis H.subgroup) : IsOpen (U i) := isOpen_of_mem_countableBasis i.property
  have hUne (i : countableBasis H.subgroup) : (U i).Nonempty :=
    nonempty_of_mem_countableBasis i.property
  let A (p : ℕ × countableBasis H.subgroup) : Set G := star (U p.2) (B p.1)
  have hA (p : ℕ × countableBasis H.subgroup) : IsGδ (A p) := isGδ_star_local (hU p.2) (hB p.1)
  have hAH (p : ℕ × countableBasis H.subgroup) : A p ⊆ (H.subgroup : Set G) := by
    intro x hx
    have hxBad : IsMeagre {g : H.subgroup | g ∈ U p.2 ∧ x * (g : G)⁻¹ ∉ B p.1} := hx
    by_contra hxH
    apply not_isMeagre_of_isOpen (hU p.2) (hUne p.2)
    apply hxBad.mono
    intro g hg
    refine ⟨hg, ?_⟩
    intro hgB
    have hgH : x * (g : G)⁻¹ ∈ (H.subgroup : Set G) := by
      rw [hCover]
      exact mem_iUnion.mpr ⟨p.1, hgB⟩
    have hxH' := H.subgroup.mul_mem hgH g.property
    apply hxH
    change x ∈ H.subgroup
    simpa only [inv_mul_cancel_right] using hxH'
  let A' (p : ℕ × countableBasis H.subgroup) : Set H.subgroup :=
    (fun x : H.subgroup ↦ (x : G)) ⁻¹' A p
  have hA'Closed (p : ℕ × countableBasis H.subgroup) : IsClosed (A' p) := by
    let E (h : H.subgroup) : Set H.subgroup :=
      (fun x : H.subgroup ↦ x * h⁻¹) ⁻¹' closure (C p.1)
    have hEq : A' p = ⋂ h : U p.2, E h.val := by
      ext x
      let f : H.subgroup → H.subgroup := fun h ↦ x * h⁻¹
      have hf : Continuous f := continuous_const.mul continuous_inv
      have hfOpen : IsOpenMap f := (isOpenMap_mul_left x).comp (isOpenMap_inv H.subgroup)
      have hT : IsGδ (f ⁻¹' C p.1) := IsGδ.preimage hf (hC p.1)
      change IsMeagre (U p.2 \ f ⁻¹' C p.1) ↔ x ∈ ⋂ h : U p.2, E h.val
      rw [isMeagre_sdiff_iff_subset_closure hT (hU p.2), ← hfOpen.preimage_closure_eq_closure_preimage hf,
        mem_iInter]
      exact ⟨fun hx h ↦ hx h.property, fun hx h hU' ↦ hx ⟨h, hU'⟩⟩
    rw [hEq]
    exact isClosed_iInter fun _ ↦ isClosed_closure.preimage (continuous_id.mul continuous_const)
  have hA'Cover : ⋃ p, A' p = univ := by
    apply eq_univ_of_forall
    intro x
    let T (j : ℕ) : Set H.subgroup := (fun h : H.subgroup ↦ x * h⁻¹) ⁻¹' C j
    have hTCover : ⋃ j, T j = univ := by
      apply eq_univ_of_forall
      intro h
      have hh : ((x * h⁻¹ : H.subgroup) : G) ∈ (H.subgroup : Set G) := (x * h⁻¹).property
      rw [hCover] at hh
      obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨j, hj⟩
    have hOne : ∃ j, ¬ IsMeagre (T j) := by
      by_contra! hall
      apply not_isMeagre_of_isOpen (X := H.subgroup) isOpen_univ univ_nonempty
      rw [← hTCover]
      exact isMeagre_iUnion hall
    obtain ⟨j, hj⟩ := hOne
    have hTs : IsGδ (T j) := IsGδ.preimage (continuous_const.mul continuous_inv) (hC j)
    have hBM : BaireMeasurableSet (T j) := by
      let _ : MeasurableSpace H.subgroup := borel H.subgroup
      let _ : BorelSpace H.subgroup := ⟨rfl⟩
      exact hTs.measurableSet.baireMeasurableSet
    obtain ⟨W, hW, ⟨w, hw⟩, hBad⟩ :=
      exists_open_of_baireMeasurable_nonmeagre hBM hj
    obtain ⟨V, hV, _, hVW⟩ := (isBasis_countableBasis H.subgroup).exists_subset_of_mem_open hw hW
    let i : countableBasis H.subgroup := ⟨V, hV⟩
    have hStar : IsMeagre (U i \ T j) := by
      apply hBad.mono
      intro h hh
      change h ∈ W ∧ h ∉ T j
      exact ⟨hVW hh.1, hh.2⟩
    exact mem_iUnion.mpr ⟨(j, i), hStar⟩
  obtain ⟨p, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hA'Closed hA'Cover
  refine ⟨(fun y : G ↦ (x : G) * y) ⁻¹' A p,
    IsGδ.preimage (continuous_const.mul continuous_id) (hA p), ?_, ?_⟩
  · intro y hy
    have hyH := H.subgroup.mul_mem (H.subgroup.inv_mem x.property) (hAH p hy)
    change y ∈ H.subgroup
    simpa only [inv_mul_cancel_left] using hyH
  · have hOpen : IsOpen ((fun y : H.subgroup ↦ x * y) ⁻¹' interior (A' p)) :=
      isOpen_interior.preimage (continuous_const.mul continuous_id)
    refine Filter.mem_of_superset (hOpen.mem_nhds (by simpa using hx)) ?_
    intro y hy
    have hy' : x * y ∈ interior (A' p) := hy
    have hyA : x * y ∈ A' p := interior_subset hy'
    exact hyA

end Papers.ComplexityPolishSubgroups20261115
