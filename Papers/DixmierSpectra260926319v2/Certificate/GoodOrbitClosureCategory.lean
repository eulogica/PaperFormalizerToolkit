module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureLimit
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedBorelResults

/-!
# Category of the orbit relation on a good closure

On a good orbit closure, every closed section of the fixed orbit cover has empty
relative interior. An interior would meet the dense orbit and give an open patch
inside it, making that orbit locally closed. The named Kuratowski–Ulam axiom
then makes the restricted relation meager.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [t : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]

/-- Each closed vertical section of the orbit cover is nowhere dense in a good
closure. This is the finite avoidance input at TeX 3673–3676. -/
theorem GoodOrbitClosure.isNowhereDense_section
    (K : ClosedOrbitCover G X) (C : GoodOrbitClosure G t) (x : C.val) (n : ℕ) :
    IsNowhereDense {z : C.val | (x.val, z.val) ∈ K.piece n} := by
  classical
  obtain ⟨a, ha, hC⟩ := C.property
  let Y := C.val
  have hDense : Dense {z : Y | z.val ∈ MulAction.orbit G a} := by
    apply Subtype.dense_iff.2
    have hImage : MulAction.orbit G a ⊆
        (Subtype.val : Y → X) '' {z : Y | z.val ∈ MulAction.orbit G a} := by
      intro z hz
      have hzC : z ∈ C.val := by
        rw [hC]
        exact subset_closure hz
      exact ⟨⟨z, hzC⟩, hz, rfl⟩
    exact fun z hz ↦ closure_mono hImage (hC ▸ hz)
  let T : Set Y := {z | (x.val, z.val) ∈ K.piece n}
  have hT : IsClosed T :=
    (K.closed_piece n).preimage (continuous_const.prodMk continuous_subtype_val)
  apply hT.isNowhereDense_iff.2
  by_contra hInterior
  obtain ⟨z, hzOrbit, hzInterior⟩ :=
    hDense.exists_mem_open isOpen_interior (Set.nonempty_iff_ne_empty.2 hInterior)
  have hzT : z ∈ T := interior_subset hzInterior
  have hzX : z.val ∈ MulAction.orbit G x.val :=
    (K.covers x.val z.val).2 ⟨n, hzT⟩
  have hSame : MulAction.orbit G a = MulAction.orbit G x.val :=
    (MulAction.orbit_eq_iff.2 hzOrbit).symm.trans (MulAction.orbit_eq_iff.2 hzX)
  obtain ⟨U, hU, hPull⟩ := (isOpen_induced_iff (f := (Subtype.val : Y → X))).1
    (isOpen_interior : IsOpen (interior T))
  have hzU : z.val ∈ U := by
    change z ∈ (Subtype.val : Y → X) ⁻¹' U
    exact hPull.symm ▸ hzInterior
  have hMeet : ∃ g : G, g • a ∈ U := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hzOrbit
    exact ⟨g, hg.symm ▸ hzU⟩
  have hPatch : U ∩ closure (MulAction.orbit G a) ⊆ MulAction.orbit G a := by
    rintro w ⟨hwU, hwCl⟩
    have hwC : w ∈ C.val := by
      rw [hC]
      exact hwCl
    let wC : Y := ⟨w, hwC⟩
    have hwPreimage : wC ∈ (Subtype.val : Y → X) ⁻¹' U := hwU
    have hwInterior : wC ∈ interior T := hPull ▸ hwPreimage
    have hwT : wC ∈ T := interior_subset hwInterior
    have hwOrbit : w ∈ MulAction.orbit G x.val :=
      (K.covers x.val w).2 ⟨n, hwT⟩
    exact hSame.symm ▸ hwOrbit
  exact ha (isLocallyClosed_orbit_of_open_patch hU hMeet hPatch)

/-- The category step at TeX 3640–3644. The restricted relation on the square of a
good closure is meager. -/
theorem GoodOrbitClosure.isMeagre_orbitRelation [MeasurableSpace X] [BorelSpace X]
    (K : ClosedOrbitCover G X) (C : GoodOrbitClosure G t) :
    IsMeagre {p : C.val × C.val | p.2.val ∈ MulAction.orbit G p.1.val} := by
  let Y := C.val
  let E : Set (Y × Y) := {p | p.2.val ∈ MulAction.orbit G p.1.val}
  let A (n : ℕ) : Set (Y × Y) := {p | (p.1.val, p.2.val) ∈ K.piece n}
  have hA (n : ℕ) : IsClosed (A n) :=
    (K.closed_piece n).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hUnion : E = ⋃ n, A n := by
    ext p
    rw [Set.mem_iUnion]
    change p.2.val ∈ MulAction.orbit G p.1.val ↔ ∃ n, (p.1.val, p.2.val) ∈ K.piece n
    exact K.covers p.1.val p.2.val
  have hMeas : MeasurableSet E := hUnion.symm ▸ MeasurableSet.iUnion fun n ↦ (hA n).measurableSet
  apply kechris1995_theorem_8_41_kuratowski_ulam E hMeas.baireMeasurableSet
  intro x
  have hFiber : {z : Y | (x, z) ∈ E} = ⋃ n, {z : Y | (x.val, z.val) ∈ K.piece n} := by
    ext z
    rw [Set.mem_iUnion]
    change z.val ∈ MulAction.orbit G x.val ↔ ∃ n, (x.val, z.val) ∈ K.piece n
    exact K.covers x.val z.val
  rw [hFiber]
  exact isMeagre_iUnion fun n ↦ (GoodOrbitClosure.isNowhereDense_section K C x n).isMeagre

/-- A meager orbit relation on the square of an orbit closure precludes local closedness
of the generating orbit, as used at TeX 3644–3646. -/
theorem not_isLocallyClosed_orbit_of_meagre_relation (a : X)
    (hMeagre : IsMeagre {p : (closure (MulAction.orbit G a) : Set X) ×
      (closure (MulAction.orbit G a) : Set X) | p.2.val ∈ MulAction.orbit G p.1.val}) :
    ¬ IsLocallyClosed (MulAction.orbit G a) := by
  intro hLocal
  let Y : Set X := closure (MulAction.orbit G a)
  letI : PolishSpace Y := isClosed_closure.polishSpace
  let U : Set Y := {z | z.val ∈ MulAction.orbit G a}
  have hU : IsOpen U := hLocal.isOpen_preimage_val_closure
  let aY : Y := ⟨a, subset_closure (MulAction.mem_orbit_self a)⟩
  have haU : aY ∈ U := MulAction.mem_orbit_self a
  have hSquare : U ×ˢ U ⊆ {p : Y × Y | p.2.val ∈ MulAction.orbit G p.1.val} := by
    intro p hp
    have h1 : p.1.val ∈ MulAction.orbit G a := hp.1
    have h2 : p.2.val ∈ MulAction.orbit G a := hp.2
    have hEq : MulAction.orbit G p.1.val = MulAction.orbit G a := MulAction.orbit_eq_iff.2 h1
    change p.2.val ∈ MulAction.orbit G p.1.val
    rw [hEq]
    exact h2
  exact (not_isMeagre_of_isOpen (hU.prod hU) ⟨(aY, aY), haU, haU⟩) (hMeagre.mono hSquare)

/-- An invariant continuous map is constant on each orbit closure. -/
theorem invariantContinuous_eq_on_orbitClosure {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    (f : X → Z) (hf : Continuous f) (hInvariant : ∀ (g : G) (x : X), f (g • x) = f x)
    {a x : X} (hx : x ∈ closure (MulAction.orbit G a)) : f x = f a := by
  have hClosed : IsClosed (f ⁻¹' {f a}) := isClosed_singleton.preimage hf
  apply closure_minimal ?_ hClosed hx
  intro y hy
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hy
  exact hInvariant g a

end Papers.DixmierSpectra260926319v2.Certificate

end
