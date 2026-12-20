module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.LocallyClosed

/-!
# The locally closed orbit locus

This file formalizes the open-set test in the proof of the smooth-hull lemma. The test uses the
same closed pieces at each topology in the CH argument. It also gives the countable test for
measurability of the locus and proves its invariance under the action.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

/-- A fixed sequence of closed pieces covering the orbit relation. -/
structure ClosedOrbitCover (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] where
  piece : ℕ → Set (X × X)
  closed_piece : ∀ n, IsClosed (piece n)
  covers : ∀ x y : X, y ∈ MulAction.orbit G x ↔ ∃ n, (x, y) ∈ piece n

/-- The points whose orbits are open in their closures. -/
def locallyClosedOrbitLocus (G : Type*) {X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace X] : Set X :=
  {x | IsLocallyClosed (MulAction.orbit G x)}

/-- An open witness as in TeX equation `eq:locally-closed-witness`. -/
def OrbitWindow (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    (K : ClosedOrbitCover G X) (x : X) (U : Set X) (n : ℕ) : Prop :=
  (∃ g : G, g • x ∈ U) ∧ ∀ g : G, g • x ∈ U → (x, g • x) ∈ K.piece n

section Witness

variable {G X : Type*} [Group G] [MulAction G X]
  [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X]

/-- A nonempty open part of an orbit closure contained in the orbit makes the
whole orbit open in its closure. -/
theorem isLocallyClosed_orbit_of_open_patch {x : X} {U : Set X} (hU : IsOpen U)
    (hMeet : ∃ g : G, g • x ∈ U)
    (hClosure : U ∩ closure (MulAction.orbit G x) ⊆ MulAction.orbit G x) :
    IsLocallyClosed (MulAction.orbit G x) := by
  apply ((isLocallyClosed_tfae (MulAction.orbit G x)).out 0 3).2
  intro y hy
  obtain ⟨k, hk⟩ := hMeet
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hy
  let a : G := k * g⁻¹
  let f : X → X := fun z ↦ a • z
  have hf : Continuous f := continuous_const_smul a
  have hfHit : f (g • x) ∈ U := by
    have heq : f (g • x) = k • x := by simp [f, a, smul_smul, mul_assoc]
    exact heq.symm ▸ hk
  refine ⟨f ⁻¹' U, hfHit, hU.preimage hf, ?_⟩
  rintro z ⟨hzU, hzC⟩
  have hzImage : f z ∈ closure (MulAction.orbit G x) :=
    (MulAction.mapsTo_smul_orbit a x).closure hf hzC
  have hzOrbit : f z ∈ MulAction.orbit G x := hClosure ⟨hzU, hzImage⟩
  have hBack := MulAction.mapsTo_smul_orbit a⁻¹ x hzOrbit
  simpa [f, smul_smul] using hBack

/-- The witness criterion for locally closed orbits, TeX 3537–3549. -/
theorem isLocallyClosed_orbit_iff_exists_orbitWindow [PolishSpace X]
    (K : ClosedOrbitCover G X) (x : X) :
    IsLocallyClosed (MulAction.orbit G x) ↔
      ∃ (U : Set X) (n : ℕ), IsOpen U ∧ OrbitWindow G K x U n := by
  constructor
  · intro hLocal
    let C : Set X := closure (MulAction.orbit G x)
    let R : Set C := {z | z.val ∈ MulAction.orbit G x}
    let S (n : ℕ) : Set C := {z | (x, z.val) ∈ K.piece n}
    letI : PolishSpace C := isClosed_closure.polishSpace
    letI : Nonempty C := ⟨⟨x, subset_closure (MulAction.mem_orbit_self x)⟩⟩
    have hOpen : IsOpen R := hLocal.isOpen_preimage_val_closure
    have hImage : (Subtype.val : C → X) '' R = MulAction.orbit G x := by
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
      · intro z hz
        exact ⟨⟨z, subset_closure hz⟩, hz, rfl⟩
    have hDense : Dense R := by
      apply Subtype.dense_iff.2
      rw [hImage]
    have hClosed : ∀ n, IsClosed (S n) := fun n ↦
      (K.closed_piece n).preimage
        ((continuous_const : Continuous (fun _ : C ↦ x)).prodMk continuous_subtype_val)
    have hCover : R ⊆ ⋃ n, S n := by
      intro z hz
      obtain ⟨n, hn⟩ := (K.covers x z.val).1 hz
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    have hInteriorDense : Dense (⋃ n, interior (S n)) :=
      hOpen.isGδ.dense_iUnion_interior_of_closed hDense hClosed hCover
    obtain ⟨v, hv⟩ := hInteriorDense.nonempty
    obtain ⟨n, hvn⟩ := Set.mem_iUnion.1 hv
    obtain ⟨z, hz, hzR⟩ :=
      hDense.inter_open_nonempty (interior (S n)) isOpen_interior ⟨v, hvn⟩
    obtain ⟨U, hU, hPull⟩ :=
      (isOpen_induced_iff (f := (Subtype.val : C → X))).1
        (isOpen_interior : IsOpen (interior (S n)))
    refine ⟨U, n, hU, ?_, ?_⟩
    · have hzU : z.val ∈ U := by
        change z ∈ (Subtype.val : C → X) ⁻¹' U
        rw [hPull]
        exact hz
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hzR
      exact ⟨g, hg.symm ▸ hzU⟩
    · intro g hgU
      have hgO : g • x ∈ MulAction.orbit G x := MulAction.mem_orbit_iff.2 ⟨g, rfl⟩
      let w : C := ⟨g • x, subset_closure hgO⟩
      have hw : w ∈ interior (S n) := by
        rw [← hPull]
        exact hgU
      have hwS : w ∈ S n := (interior_subset : interior (S n) ⊆ S n) hw
      exact hwS
  · rintro ⟨U, n, hU, hMeet, hInside⟩
    let S : Set X := {z | (x, z) ∈ K.piece n}
    have hS : IsClosed S :=
      (K.closed_piece n).preimage (continuous_const.prodMk continuous_id)
    have hSub : U ∩ MulAction.orbit G x ⊆ S := by
      rintro z ⟨hzU, hzO⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hzO
      exact hInside g hzU
    have hClosure : U ∩ closure (MulAction.orbit G x) ⊆ MulAction.orbit G x := by
      calc
        U ∩ closure (MulAction.orbit G x) ⊆ closure (U ∩ MulAction.orbit G x) :=
          hU.inter_closure
        _ ⊆ closure S := closure_mono hSub
        _ = S := hS.closure_eq
        _ ⊆ MulAction.orbit G x := fun z hz ↦ (K.covers x z).2 ⟨n, hz⟩
    exact isLocallyClosed_orbit_of_open_patch hU hMeet hClosure

/-- Hitting an open set can be tested on a dense sequence of group elements. -/
theorem exists_smul_mem_iff_denseSeq [SeparableSpace G]
    (x : X) {U : Set X} (hU : IsOpen U) :
    (∃ g : G, g • x ∈ U) ↔ ∃ j : ℕ, denseSeq G j • x ∈ U := by
  constructor
  · rintro ⟨g, hg⟩
    let T : Set G := (fun a : G ↦ a • x) ⁻¹' U
    have hT : IsOpen T := hU.preimage (continuous_id.smul continuous_const)
    have hd : Dense (Set.range (denseSeq G)) := denseRange_denseSeq G
    obtain ⟨_, hHit, ⟨j, rfl⟩⟩ := hd.inter_open_nonempty T hT ⟨g, hg⟩
    exact ⟨j, hHit⟩
  · rintro ⟨j, hj⟩
    exact ⟨denseSeq G j, hj⟩

/-- For a fixed open set and a fixed closed piece, the witness condition is Borel in the point. -/
theorem measurableSet_orbitWindow [SeparableSpace G] [MeasurableSpace X] [BorelSpace X]
    (K : ClosedOrbitCover G X) {U : Set X} (hU : IsOpen U) (n : ℕ) :
    MeasurableSet {x | OrbitWindow G K x U n} := by
  classical
  let A (j : ℕ) : Set X := {x | denseSeq G j • x ∈ U}
  let B (j : ℕ) : Set X := {x | denseSeq G j • x ∈ U ∧ (x, denseSeq G j • x) ∉ K.piece n}
  have hAm : ∀ j, MeasurableSet (A j) := fun j ↦
    (hU.preimage (continuous_const_smul (denseSeq G j))).measurableSet
  have hBm : ∀ j, MeasurableSet (B j) := fun j ↦
    (hAm j).inter
      (((K.closed_piece n).preimage
        (continuous_id.prodMk (continuous_const_smul (denseSeq G j)))).measurableSet.compl)
  have hEq : {x | OrbitWindow G K x U n} = (⋃ j, A j) ∩ (⋃ j, B j)ᶜ := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨hHit, hInside⟩
      obtain ⟨j, hj⟩ := (exists_smul_mem_iff_denseSeq (G := G) x hU).1 hHit
      refine ⟨Set.mem_iUnion.2 ⟨j, hj⟩, ?_⟩
      intro hBad
      obtain ⟨i, hi, hiK⟩ := Set.mem_iUnion.1 hBad
      exact hiK (hInside (denseSeq G i) hi)
    · rintro ⟨hHit, hNoBad⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hHit
      refine ⟨(exists_smul_mem_iff_denseSeq (G := G) x hU).2 ⟨j, hj⟩, ?_⟩
      intro g hgU
      by_contra hgK
      let T : Set X := U ∩ {z | (x, z) ∉ K.piece n}
      have hT : IsOpen T :=
        hU.inter ((K.closed_piece n).isOpen_compl.preimage (continuous_const.prodMk continuous_id))
      obtain ⟨i, hi⟩ :=
        (exists_smul_mem_iff_denseSeq (G := G) x hT).1 ⟨g, hgU, hgK⟩
      exact hNoBad (Set.mem_iUnion.2 ⟨i, hi⟩)
  rw [hEq]
  exact (MeasurableSet.iUnion hAm).inter (MeasurableSet.iUnion hBm).compl

/-- The locally closed orbit locus is Borel, using a countable basis and dense sequence. -/
theorem measurableSet_locallyClosedOrbitLocus [PolishSpace X] [SeparableSpace G]
    [MeasurableSpace X] [BorelSpace X] (K : ClosedOrbitCover G X) :
    MeasurableSet (locallyClosedOrbitLocus G : Set X) := by
  let B := countableBasis X
  letI : Countable B := (countable_countableBasis X).to_subtype
  let W (U : B) (n : ℕ) : Set X := {x | OrbitWindow G K x U.val n}
  have hEq : locallyClosedOrbitLocus G = ⋃ (U : B), ⋃ n, W U n := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨U, n, hU, ⟨g, hg⟩, hInside⟩ :=
        (isLocallyClosed_orbit_iff_exists_orbitWindow K x).1 hx
      obtain ⟨V, hV, hgV, hVU⟩ := (isBasis_countableBasis X).isOpen_iff.1 hU _ hg
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, Set.mem_iUnion.2 ⟨n, ⟨⟨g, hgV⟩,
        fun k hk ↦ hInside k (hVU hk)⟩⟩⟩
    · intro hx
      obtain ⟨U, hxU⟩ := Set.mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxU
      exact (isLocallyClosed_orbit_iff_exists_orbitWindow K x).2
        ⟨U.val, n, (isBasis_countableBasis X).isOpen U.property, hn⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun U ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_orbitWindow K ((isBasis_countableBasis X).isOpen U.property) n

end Witness

/-- Membership in the locally closed orbit locus is preserved and reflected by each group element. -/
theorem smul_mem_locallyClosedOrbitLocus_iff {G X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace X] (g : G) (x : X) :
    g • x ∈ locallyClosedOrbitLocus G ↔ x ∈ locallyClosedOrbitLocus G := by
  change IsLocallyClosed (MulAction.orbit G (g • x)) ↔ IsLocallyClosed (MulAction.orbit G x)
  rw [MulAction.orbit_smul]

section Classification

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- A closed set is determined by the basis opens that meet it. The code of any set records
the same bits as the code of its closure. -/
noncomputable def closureBasisCode [SecondCountableTopology X]
    (s : Set X) (U : countableBasis X) : Bool := by
  classical
  exact if (U.val ∩ s).Nonempty then true else false

private theorem closureBasisCode_true_iff [SecondCountableTopology X]
    (s : Set X) (U : countableBasis X) :
    closureBasisCode s U = true ↔ (U.val ∩ s).Nonempty := by
  classical
  by_cases h : (U.val ∩ s).Nonempty <;> simp [closureBasisCode, h]

/-- Equality of the countable hit codes is exactly equality of closures. -/
theorem closureBasisCode_eq_iff [SecondCountableTopology X] (s t : Set X) :
    closureBasisCode s = closureBasisCode t ↔ closure s = closure t := by
  classical
  constructor
  · intro h
    have transfer (a b : Set X) (hCode : closureBasisCode a = closureBasisCode b) :
        closure a ⊆ closure b := by
      intro z hz
      apply mem_closure_iff.2
      intro U hU hzU
      obtain ⟨V, hV, hzV, hVU⟩ := (isBasis_countableBasis X).isOpen_iff.1 hU z hzU
      let v : countableBasis X := ⟨V, hV⟩
      have hHit : (V ∩ a).Nonempty :=
        (mem_closure_iff.1 hz) V ((isBasis_countableBasis X).isOpen hV) hzV
      have ha : closureBasisCode a v = true := (closureBasisCode_true_iff a v).2 hHit
      have hb : closureBasisCode b v = true := (congrFun hCode v).symm.trans ha
      obtain ⟨w, hwV, hwb⟩ := (closureBasisCode_true_iff b v).1 hb
      exact ⟨w, hVU hwV, hwb⟩
    exact Set.Subset.antisymm (transfer s t h) (transfer t s h.symm)
  · intro h
    funext U
    have hOpen : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
    have transfer (a b : Set X) (hClosure : closure a = closure b) :
        (U.val ∩ a).Nonempty → (U.val ∩ b).Nonempty := by
      rintro ⟨z, hzU, hza⟩
      have hz : z ∈ closure b := hClosure ▸ subset_closure hza
      exact (mem_closure_iff.1 hz) U.val hOpen hzU
    have hHit : (U.val ∩ s).Nonempty ↔ (U.val ∩ t).Nonempty :=
      ⟨transfer s t h, transfer t s h.symm⟩
    by_cases hs : (U.val ∩ s).Nonempty
    · simp [closureBasisCode, hs, hHit.1 hs]
    · have ht : ¬ (U.val ∩ t).Nonempty := fun hts ↦ hs (hHit.2 hts)
      simp [closureBasisCode, hs, ht]

/-- The open hit coordinates of the orbit-closure code are Borel. -/
theorem measurable_orbitClosureBasisCode [SecondCountableTopology X] [TopologicalSpace G]
    [SeparableSpace G] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun x : X ↦ closureBasisCode (MulAction.orbit G x)) := by
  classical
  apply measurable_pi_iff.mpr
  intro U
  have hOpen : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
  let A (j : ℕ) : Set X := {x | denseSeq G j • x ∈ U.val}
  have hEq : {x : X | (U.val ∩ MulAction.orbit G x).Nonempty} = ⋃ j, A j := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨z, hzU, hzO⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hzO
      obtain ⟨j, hj⟩ := (exists_smul_mem_iff_denseSeq (G := G) x hOpen).1 ⟨g, hzU⟩
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      exact ⟨denseSeq G j • x, hj, MulAction.mem_orbit_iff.2 ⟨denseSeq G j, rfl⟩⟩
  have hMeas : MeasurableSet {x : X | (U.val ∩ MulAction.orbit G x).Nonempty} := by
    rw [hEq]
    exact MeasurableSet.iUnion fun j ↦
      (hOpen.preimage (continuous_const_smul (denseSeq G j))).measurableSet
  change Measurable (fun x : X ↦ if (U.val ∩ MulAction.orbit G x).Nonempty then true else false)
  exact Measurable.ite hMeas measurable_const measurable_const

/-- If two orbits have the same closure and one is locally closed, the orbits coincide. -/
theorem orbit_eq_of_closure_eq_of_isLocallyClosed {x y : X}
    (hLocal : IsLocallyClosed (MulAction.orbit G x))
    (hEq : closure (MulAction.orbit G x) = closure (MulAction.orbit G y)) :
    MulAction.orbit G x = MulAction.orbit G y := by
  obtain ⟨U, Z, hU, hZ, hLoc⟩ := hLocal
  have hx : x ∈ MulAction.orbit G x := MulAction.mem_orbit_self x
  have hxU : x ∈ U := (show x ∈ U ∩ Z from hLoc ▸ hx).1
  have hxCy : x ∈ closure (MulAction.orbit G y) := hEq ▸ subset_closure hx
  obtain ⟨z, hzU, hzOy⟩ := (mem_closure_iff.1 hxCy) U hU hxU
  have hCZ : closure (MulAction.orbit G x) ⊆ Z :=
    closure_minimal (fun w hw ↦ (show w ∈ U ∩ Z from hLoc ▸ hw).2) hZ
  have hzCx : z ∈ closure (MulAction.orbit G x) := hEq.symm ▸ subset_closure hzOy
  have hzOx : z ∈ MulAction.orbit G x := hLoc.symm ▸ (show z ∈ U ∩ Z from ⟨hzU, hCZ hzCx⟩)
  have hzx : MulAction.orbit G z = MulAction.orbit G x := MulAction.orbit_eq_iff.2 hzOx
  have hzy : MulAction.orbit G z = MulAction.orbit G y := MulAction.orbit_eq_iff.2 hzOy
  exact hzx.symm.trans hzy

/-- The orbit relation on the locally closed locus is smooth, as in TeX 3553–3556.
The classifier records the open hit coordinates of the orbit closure. -/
theorem locallyClosedOrbitLocus_has_borel_classifier [PolishSpace X]
    [TopologicalSpace G] [SeparableSpace G] [ContinuousSMul G X]
    [MeasurableSpace X] [BorelSpace X] (K : ClosedOrbitCover G X) :
    StandardBorelSpace (locallyClosedOrbitLocus G : Set X) ∧
      StandardBorelSpace (countableBasis X → Bool) ∧
      ∃ f : ↥(locallyClosedOrbitLocus G : Set X) → (countableBasis X → Bool),
        Measurable f ∧ ∀ x y : ↥(locallyClosedOrbitLocus G : Set X),
          y.val ∈ MulAction.orbit G x.val ↔ f x = f y := by
  letI : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let f : ↥(locallyClosedOrbitLocus G : Set X) → (countableBasis X → Bool) :=
    fun x ↦ closureBasisCode (MulAction.orbit G x.val)
  refine ⟨(measurableSet_locallyClosedOrbitLocus K).standardBorel, inferInstance, f,
    (measurable_orbitClosureBasisCode (G := G) (X := X)).comp measurable_subtype_coe, ?_⟩
  intro x y
  change y.val ∈ MulAction.orbit G x.val ↔
    closureBasisCode (MulAction.orbit G x.val) = closureBasisCode (MulAction.orbit G y.val)
  constructor
  · intro h
    have hOrbit : MulAction.orbit G y.val = MulAction.orbit G x.val :=
      MulAction.orbit_eq_iff.2 h
    exact (closureBasisCode_eq_iff _ _).2 (congrArg closure hOrbit.symm)
  · intro h
    have hClosure := (closureBasisCode_eq_iff _ _).1 h
    have hOrbit := orbit_eq_of_closure_eq_of_isLocallyClosed x.property hClosure
    exact MulAction.orbit_eq_iff.1 hOrbit.symm

end Classification

end Papers.DixmierSpectra260926319v2.Certificate

end
