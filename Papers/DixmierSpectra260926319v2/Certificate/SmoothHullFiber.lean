module

public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullWitness
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Baire.BaireMeasurable
public import Toolkit.Foundations.Topology.CategoryQuantifier

/-!
# Smooth fibers of continuous invariant maps

On the closure of a dense orbit, an invariant Borel set is meager or comeager.
A countable separating family for a smooth fiber therefore gives a comeager orbit
in the closure. The fixed closed cover then supplies an open orbit witness.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology Filter
open scoped Pointwise

/-- Kechris, *Classical Descriptive Set Theory* (Springer, 1995), §8.L, Theorem 8.46,
printed p. 55, gives the first topological zero-one law. The group acts by homeomorphisms
because every scalar map and its inverse are continuous. The open-set condition is the
homogeneity premise of the source. DOI 10.1007/978-1-4612-4190-4_8. -/
theorem kechris1995_theorem_8_46 {G X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace X] [BaireSpace X] [ContinuousConstSMul G X]
    (hTransitive : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ g : G, (((fun z : X ↦ g • z) '' U) ∩ V).Nonempty)
    (A : Set X) (hBaire : BaireMeasurableSet A)
    (hInvariant : ∀ (g : G) (z : X), g • z ∈ A ↔ z ∈ A) :
    IsMeagre A ∨ A ∈ residual X :=
  Toolkit.Foundations.Topology.isMeagre_or_mem_residual_of_invariant hTransitive hBaire hInvariant

private theorem open_transitive_of_dense_orbit {G X : Type*}
    [Group G] [MulAction G X] [TopologicalSpace X] {x : X}
    (hDense : Dense (MulAction.orbit G x))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUne : U.Nonempty) (hVne : V.Nonempty) :
    ∃ g : G, (((fun z : X ↦ g • z) '' U) ∩ V).Nonempty := by
  obtain ⟨u, hu, huU⟩ := hDense.exists_mem_open hU hUne
  obtain ⟨v, hv, hvV⟩ := hDense.exists_mem_open hV hVne
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hu
  obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.1 hv
  refine ⟨k * g⁻¹, v, ⟨u, huU, ?_⟩, hvV⟩
  rw [← hg, ← hk]
  simp [mul_smul]

section Fiber

variable {G X : Type*} [Group G] [MulAction G X]
  [TopologicalSpace G] [TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every point in a smooth fiber of a continuous invariant label has a locally closed
orbit (TeX 3558–3568). The smoothness premise supplies a Borel classifier for the fiber. -/
theorem mem_locallyClosedOrbitLocus_of_smooth_fiber {Y : Type*}
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    (K : ClosedOrbitCover G X) (a : X → ℕ → Bool) (ha : Continuous a)
    (hInvariant : ∀ (g : G) (z : X), a (g • z) = a z) (x : X)
    (f : {z : X // a z = a x} → Y) (hf : Measurable f)
    (hClass : ∀ y z : {w : X // a w = a x}, z.val ∈ MulAction.orbit G y.val ↔ f y = f z) :
    x ∈ locallyClosedOrbitLocus G := by
  classical
  let C : SubMulAction G X := {
    carrier := closure (MulAction.orbit G x)
    smul_mem' := fun g {z} hz => smul_closure_orbit_subset g x ⟨z, hz, rfl⟩ }
  let xC : C := ⟨x, subset_closure (MulAction.mem_orbit_self x)⟩
  letI : Nonempty C := ⟨xC⟩
  letI : PolishSpace C := isClosed_closure.polishSpace
  letI : ContinuousConstSMul G C := ⟨fun g ↦
    ((continuous_const_smul g : Continuous (fun z : X ↦ g • z)).comp
      continuous_subtype_val).subtype_mk (fun z : C ↦ C.smul_mem' g z.property)⟩
  have hImage (z : C) :
      (fun w : C ↦ w.val) '' MulAction.orbit G z = MulAction.orbit G z.val := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hv
      exact MulAction.mem_orbit_iff.2 ⟨g, rfl⟩
    · rintro hw
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hw
      exact ⟨g • z, MulAction.mem_orbit_iff.2 ⟨g, rfl⟩, rfl⟩
  have hDense : Dense (MulAction.orbit G xC) := by
    apply Subtype.dense_iff.2
    change closure (MulAction.orbit G x) ⊆
      closure ((fun w : C ↦ w.val) '' MulAction.orbit G xC)
    rw [hImage xC] <;> exact Subset.rfl
  have hFiber (z : C) : a z.val = a x := by
    apply closure_minimal ?_ (isClosed_singleton.preimage ha) z.property
    intro w hw
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hw
    exact hInvariant g x
  let intoFiber (z : C) : {w : X // a w = a x} := ⟨z.val, hFiber z⟩
  let F : C → Y := f ∘ intoFiber
  have hF : Measurable F := hf.comp (measurable_subtype_coe.subtype_mk (h := hFiber))
  have hFInvariant (g : G) (z : C) : F (g • z) = F z :=
    ((hClass (intoFiber z) (intoFiber (g • z))).1 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩)).symm
  obtain ⟨B, hCountable, hB, hSeparates⟩ := exists_countable_separating Y MeasurableSet univ
  letI : Countable B := hCountable.to_subtype
  have hConstantTest (i : B) : ∃ b : Prop, ∀ᵇ z, F z ∈ i.val ↔ b := by
    rcases kechris1995_theorem_8_46 (open_transitive_of_dense_orbit hDense) (F ⁻¹' i.val)
      (hF (hB i.val i.property)).baireMeasurableSet
      (fun g z ↦ by change F (g • z) ∈ i.val ↔ F z ∈ i.val; rw [hFInvariant])
      with hMeagre | hResidual
    · have hNeg : ∀ᵇ z, F z ∉ i.val := hMeagre
      exact ⟨False, hNeg.mono fun _ hn ↦ ⟨hn, False.elim⟩⟩
    · have hPos : ∀ᵇ z, F z ∈ i.val := hResidual
      exact ⟨True, hPos.mono fun _ hy ↦ ⟨fun _ ↦ trivial, fun _ ↦ hy⟩⟩
  choose b hb using hConstantTest
  let cell : Set C := {z | ∀ i : B, F z ∈ i.val ↔ b i}
  have hCell : cell ∈ residual C := eventually_countable_forall.2 hb
  obtain ⟨y, hy⟩ := (dense_of_mem_residual hCell).nonempty
  have hCellOrbit : cell ⊆ MulAction.orbit G y := by
    intro z hz
    have hSame : F y = F z := hSeparates (F y) (mem_univ _) (F z) (mem_univ _)
      (fun i hi ↦ (hy ⟨i, hi⟩).trans (hz ⟨i, hi⟩).symm)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 ((hClass (intoFiber y) (intoFiber z)).2 hSame)
    exact MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext hg⟩
  let S (n : ℕ) : Set C := {z | (y.val, z.val) ∈ K.piece n}
  have hS (n : ℕ) : IsClosed (S n) :=
    (K.closed_piece n).preimage (continuous_const.prodMk continuous_subtype_val)
  have hOrbitCover : MulAction.orbit G y = ⋃ n, S n := by
    ext z
    constructor
    · intro hz
      have hzX : z.val ∈ MulAction.orbit G y.val := (hImage y) ▸ ⟨z, hz, rfl⟩
      exact Set.mem_iUnion.2 ((K.covers y.val z.val).1 hzX)
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz
      have hzX := (K.covers y.val z.val).2 ⟨n, hn⟩
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hzX
      exact MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext hg⟩
  have hOrbitResidual : MulAction.orbit G y ∈ residual C := Filter.mem_of_superset hCell hCellOrbit
  have hInterior : ∃ n, (interior (S n)).Nonempty := by
    by_contra h
    have hMeagre (n : ℕ) : IsMeagre (S n) :=
      ((hS n).isNowhereDense_iff.2
        (Set.not_nonempty_iff_eq_empty.1 (not_exists.mp h n))).isMeagre
    exact (not_isMeagre_of_mem_residual hOrbitResidual)
      (hOrbitCover.symm ▸ isMeagre_iUnion hMeagre)
  obtain ⟨n, hn⟩ := hInterior
  obtain ⟨w, hwOrbit, hw⟩ := hDense.exists_mem_open isOpen_interior hn
  have hwS : w ∈ S n := interior_subset hw
  have hwy : w.val ∈ MulAction.orbit G y.val := (K.covers y.val w.val).2 ⟨n, hwS⟩
  have hwx : w.val ∈ MulAction.orbit G x := (hImage xC) ▸ ⟨w, hwOrbit, rfl⟩
  have hOrbitEq : MulAction.orbit G x = MulAction.orbit G y.val :=
    (MulAction.orbit_eq_iff.2 hwx).symm.trans (MulAction.orbit_eq_iff.2 hwy)
  obtain ⟨U, hU, hPreimage⟩ := isOpen_induced_iff.1
    (show IsOpen (interior (S n)) from isOpen_interior)
  have hwU : w.val ∈ U := show w ∈ (fun z : C ↦ z.val) ⁻¹' U from hPreimage.symm ▸ hw
  have hLocal : IsLocallyClosed (MulAction.orbit G y.val) :=
    (isLocallyClosed_orbit_iff_exists_orbitWindow K y.val).2
      ⟨U, n, hU, by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hwy
        exact ⟨g, hg.symm ▸ hwU⟩,
        fun g hg ↦ by
          have hPre : g • y ∈ (fun z : C ↦ z.val) ⁻¹' U := hg
          have hgInterior : g • y ∈ interior (S n) := hPreimage ▸ hPre
          have hgPiece : g • y ∈ S n := interior_subset hgInterior
          exact hgPiece⟩
  change IsLocallyClosed (MulAction.orbit G x)
  rw [hOrbitEq]
  exact hLocal

end Fiber

end Papers.DixmierSpectra260926319v2.Certificate

end
