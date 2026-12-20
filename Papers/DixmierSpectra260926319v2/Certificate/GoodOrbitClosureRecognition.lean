module

public import Papers.DixmierSpectra260926319v2.Certificate.EffrosClosureTests
public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureCategory
public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureBorel

/-!
# Recognition of good orbit closures in the full Effros space

The good closures are exactly the nonempty invariant topologically transitive
closed sets on whose square all pieces of the fixed orbit cover are nowhere dense.
This realizes the previously defined good-closure carrier as the Borel subset
of the full Effros space in the manuscript.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [t : TopologicalSpace X]

/-- Good orbit closures inside the full Effros space. -/
def goodEffrosClosures (G : Type*) [Group G] [MulAction G X] : Set (Closeds X) :=
  {C | ∃ x : X, x ∉ locallyClosedOrbitLocus G ∧ (C : Set X) = closure (MulAction.orbit G x)}

/-- The hit-generated structure of the good-closure carrier is exactly the
subspace structure inherited from the full Effros space. -/
def goodOrbitClosureEffrosMeasurableEquiv :
    GoodOrbitClosure G t ≃ᵐ (goodEffrosClosures G : Set (Closeds X)) := by
  let toClosed (C : GoodOrbitClosure G t) : Closeds X := ⟨C.val, by
    obtain ⟨x, _, hC⟩ := C.property
    rw [hC]
    exact isClosed_closure⟩
  let e : GoodOrbitClosure G t ≃ (goodEffrosClosures G : Set (Closeds X)) :=
    { toFun := fun C ↦ ⟨toClosed C, C.property⟩
      invFun := fun C ↦ ⟨(C.val : Set X), C.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Closeds.ext rfl) }
  have hTo : Measurable toClosed := by
    apply measurable_generateFrom
    rintro _ ⟨U, hU, rfl⟩
    exact GoodOrbitClosure.measurableSet_hit (G := G) hU
  refine ⟨e, hTo.subtype_mk, ?_⟩
  apply measurable_generateFrom
  rintro _ ⟨U, hU, rfl⟩
  exact measurable_subtype_coe (measurableSet_effrosOpenHit hU)

section Action

variable [TopologicalSpace G] [ContinuousSMul G X] [PolishSpace X]

/-- A nonempty closed invariant transitive subspace of a Polish action has a dense orbit,
with density given here by its closure in the ambient space. -/
theorem exists_orbitClosure_eq_of_transitiveOn {C : Set X} (hClosed : IsClosed C)
    (hNonempty : C.Nonempty) (hInvariant : ∀ g : G, MapsTo (fun x ↦ g • x) C C)
    (hTrans : orbitTransitiveOn G C) :
    ∃ a : X, C = closure (MulAction.orbit G a) := by
  classical
  letI : PolishSpace C := hClosed.polishSpace
  letI : Nonempty C := ⟨⟨hNonempty.choose, hNonempty.choose_spec⟩⟩
  letI : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let tests (V : countableBasis X) : Set C :=
    if (V.val ∩ C).Nonempty then
      (Subtype.val : C → X) ⁻¹' {x : X | ∃ g : G, g • x ∈ V.val}
    else univ
  have hVO (V : countableBasis X) : IsOpen V.val :=
    (isBasis_countableBasis X).isOpen V.property
  have hOpen (V : countableBasis X) : IsOpen (tests V) := by
    by_cases h : (V.val ∩ C).Nonempty
    · simpa only [tests, if_pos h] using
        ((orbit_hit_isOpen (G := G) (hVO V)).preimage
          (continuous_subtype_val : Continuous (Subtype.val : C → X)))
    · simpa only [tests, if_neg h] using (isOpen_univ : IsOpen (univ : Set C))
  have hDense (V : countableBasis X) : Dense (tests V) := by
    by_cases h : (V.val ∩ C).Nonempty
    · apply dense_iff_inter_open.2
      intro W hW hWne
      obtain ⟨U, hU, hPull⟩ := (isOpen_induced_iff (f := (Subtype.val : C → X))).1 hW
      obtain ⟨z, hz⟩ := hWne
      have hzU : z.val ∈ U := by
        change z ∈ (Subtype.val : C → X) ⁻¹' U
        rw [hPull]
        exact hz
      obtain ⟨g, x, hxU, hxC, hg⟩ := hTrans U V.val hU (hVO V) ⟨z.val, hzU, z.property⟩ h
      let xc : C := ⟨x, hxC⟩
      have hxPull : xc ∈ (Subtype.val : C → X) ⁻¹' U := hxU
      refine ⟨xc, hPull ▸ hxPull, ?_⟩
      simpa only [tests, if_pos h, Set.mem_preimage, Set.mem_ofPred_eq] using
        (show ∃ g : G, g • xc.val ∈ V.val from ⟨g, hg⟩)
    · simpa only [tests, if_neg h] using (dense_univ : Dense (univ : Set C))
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen hOpen hDense).nonempty
  refine ⟨a.val, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    apply mem_closure_iff.2
    intro U hU hxU
    obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).isOpen_iff.1 hU x hxU
    let v : countableBasis X := ⟨V, hV⟩
    have hHit : (v.val ∩ C).Nonempty := ⟨x, hxV, hx⟩
    have haV : ∃ g : G, g • a.val ∈ V := by
      simpa only [tests, if_pos hHit, Set.mem_preimage, Set.mem_ofPred_eq] using Set.mem_iInter.1 ha v
    obtain ⟨g, hg⟩ := haV
    exact ⟨g • a.val, hVU hg, MulAction.mem_orbit_iff.2 ⟨g, rfl⟩⟩
  · apply closure_minimal ?_ hClosed
    intro z hz
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hz
    exact hInvariant g a.property

private theorem nonlocal_of_meagre_relation {C : Set X} {a : X}
    (hC : C = closure (MulAction.orbit G a))
    (hMeagre : IsMeagre {p : C × C | p.2.val ∈ MulAction.orbit G p.1.val}) :
    a ∉ locallyClosedOrbitLocus G := by
  subst C
  exact not_isLocallyClosed_orbit_of_meagre_relation a hMeagre

/-- The open-hit conditions of TeX 3626–3646 characterize the good closures. -/
theorem mem_goodEffrosClosures_iff [MeasurableSpace X] [BorelSpace X]
    (K : ClosedOrbitCover G X) (C : Closeds X) :
    C ∈ goodEffrosClosures G ↔
      (C : Set X).Nonempty ∧
      (∀ g : G, MapsTo (fun x ↦ g • x) (C : Set X) C) ∧
      orbitTransitiveOn G (C : Set X) ∧
      ∀ n, IsNowhereDense (relationOnClosed (C : Set X) (K.piece n)) := by
  let S : Set X := C
  letI : PolishSpace S := C.isClosed.polishSpace
  let E : Set (S × S) := {p | p.2.val ∈ MulAction.orbit G p.1.val}
  have hE : E = ⋃ n, relationOnClosed S (K.piece n) := by
    ext p
    rw [Set.mem_iUnion]
    change p.2.val ∈ MulAction.orbit G p.1.val ↔ ∃ n, (p.1.val, p.2.val) ∈ K.piece n
    exact K.covers p.1.val p.2.val
  constructor
  · rintro ⟨a, ha, hC⟩
    have haC : a ∈ S := by
      change a ∈ (C : Set X)
      rw [hC]
      exact subset_closure (MulAction.mem_orbit_self a)
    refine ⟨⟨a, haC⟩, ?_, ?_, ?_⟩
    · intro g x hx
      exact hC.symm ▸ (MulAction.mapsTo_smul_orbit g a).closure (continuous_const_smul g) (hC ▸ hx)
    · intro U V hU hV hHitU hHitV
      obtain ⟨x, hxU, hxC⟩ := hHitU
      obtain ⟨y, hyV, hyC⟩ := hHitV
      have hxCl : x ∈ closure (MulAction.orbit G a) := hC ▸ hxC
      have hyCl : y ∈ closure (MulAction.orbit G a) := hC ▸ hyC
      obtain ⟨u, huU, huOrbit⟩ := (mem_closure_iff.1 hxCl) U hU hxU
      obtain ⟨v, hvV, hvOrbit⟩ := (mem_closure_iff.1 hyCl) V hV hyV
      have hEq : MulAction.orbit G u = MulAction.orbit G a := MulAction.orbit_eq_iff.2 huOrbit
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hEq.symm ▸ hvOrbit)
      exact ⟨g, u, huU, hC.symm ▸ subset_closure huOrbit, hg.symm ▸ hvV⟩
    · intro n
      let Cgood : GoodOrbitClosure G t := ⟨S, a, ha, hC⟩
      have hMeagre : IsMeagre E := Cgood.isMeagre_orbitRelation K
      let R := relationOnClosed S (K.piece n)
      have hR : IsClosed R := isClosed_relationOnClosed S (K.closed_piece n)
      apply hR.isNowhereDense_iff.2
      by_contra hInterior
      have hSub : R ⊆ E := by
        rw [hE]
        exact subset_iUnion (fun m ↦ relationOnClosed S (K.piece m)) n
      exact (not_isMeagre_of_isOpen isOpen_interior (Set.nonempty_iff_ne_empty.2 hInterior))
        (hMeagre.mono (interior_subset.trans hSub))
  · rintro ⟨hNe, hInvariant, hTrans, hND⟩
    obtain ⟨a, hC⟩ := exists_orbitClosure_eq_of_transitiveOn C.isClosed hNe hInvariant hTrans
    have hMeagre : IsMeagre E := hE.symm ▸ isMeagre_iUnion fun n ↦ (hND n).isMeagre
    exact ⟨a, nonlocal_of_meagre_relation hC hMeagre, hC⟩

/-- The good-closure family is a Borel subset of the full Effros space. -/
theorem measurableSet_goodEffrosClosures [SeparableSpace G] [MeasurableSpace X] [BorelSpace X]
    (K : ClosedOrbitCover G X) : MeasurableSet (goodEffrosClosures (G := G) : Set (Closeds X)) := by
  have hEq :
      (goodEffrosClosures (G := G) : Set (Closeds X)) = {C : Closeds X |
        (C : Set X).Nonempty ∧ (∀ g : G, MapsTo (fun x ↦ g • x) (C : Set X) C) ∧
        orbitTransitiveOn G (C : Set X) ∧
        ∀ n, IsNowhereDense (relationOnClosed (C : Set X) (K.piece n))} := by
    ext C
    exact mem_goodEffrosClosures_iff K C
  rw [hEq]
  apply Measurable.setOf
  have hNonempty : Measurable (fun C : Closeds X ↦ (C : Set X).Nonempty) := by
    simpa only [univ_inter] using
      (measurable_effrosOpenHit (U := (univ : Set X)) isOpen_univ)
  exact hNonempty.and ((measurableSet_effros_invariant (G := G)).mem.and
    ((measurableSet_effros_transitive (G := G)).mem.and
      (Measurable.forall fun n : ℕ ↦ (measurableSet_effros_nowhereDense (K.closed_piece n)).mem)))

end Action

end Papers.DixmierSpectra260926319v2.Certificate

end
