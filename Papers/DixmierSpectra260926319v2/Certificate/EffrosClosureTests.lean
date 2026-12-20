module

public import Papers.DixmierSpectra260926319v2.Certificate.SmoothHullWitness
public import Mathlib.Topology.Sets.Closeds

/-!
# Open-hit tests in the Effros space

Invariance, topological transitivity, and relative nowhere density of a fixed
closed relation are Borel conditions on a closed subset. The tests use the
countable basis, the dense sequence of group elements, and fixed basis-rectangle
inclusions and disjointness.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The sets of closed subsets meeting an open set generate the Effros σ-algebra. -/
def effrosOpenHit (U : Set X) : Set (Closeds X) :=
  {C | (U ∩ (C : Set X)).Nonempty}

instance effrosClosedMeasurableSpace : MeasurableSpace (Closeds X) :=
  MeasurableSpace.generateFrom {S | ∃ U : Set X, IsOpen U ∧ S = effrosOpenHit U}

theorem measurableSet_effrosOpenHit {U : Set X} (hU : IsOpen U) :
    MeasurableSet (effrosOpenHit U) :=
  MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩

theorem measurable_effrosOpenHit {U : Set X} (hU : IsOpen U) :
    Measurable (fun C : Closeds X ↦ (U ∩ (C : Set X)).Nonempty) :=
  (measurableSet_effrosOpenHit hU).mem

section Action

variable {G : Type*} [Group G] [MulAction G X]

/-- Topological transitivity on an invariant subset, expressed by ambient open hits. -/
def orbitTransitiveOn (G : Type*) [Group G] [MulAction G X] (C : Set X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → (U ∩ C).Nonempty → (V ∩ C).Nonempty →
    ∃ (g : G) (x : X), x ∈ U ∧ x ∈ C ∧ g • x ∈ V

variable [TopologicalSpace G] [SeparableSpace G] [ContinuousSMul G X] [SecondCountableTopology X]

/-- Invariance of a closed set is equivalent to a countable family of implications
between open hits. -/
theorem measurableSet_effros_invariant :
    MeasurableSet {C : Closeds X | ∀ g : G, MapsTo (fun x ↦ g • x) (C : Set X) C} := by
  classical
  letI : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let test (C : Closeds X) : Prop :=
    ∀ (n : ℕ) (U : countableBasis X),
      (((fun x : X ↦ denseSeq G n • x) ⁻¹' U.val) ∩ (C : Set X)).Nonempty →
        (U.val ∩ (C : Set X)).Nonempty
  have hEq : {C : Closeds X | ∀ g : G, MapsTo (fun x ↦ g • x) (C : Set X) C} =
      {C : Closeds X | test C} := by
    ext C
    constructor
    · intro h n U hHit
      obtain ⟨x, hxU, hxC⟩ := hHit
      exact ⟨denseSeq G n • x, hxU, h (denseSeq G n) hxC⟩
    · intro h
      have hDenseMaps (n : ℕ) : MapsTo (fun x : X ↦ denseSeq G n • x) (C : Set X) C := by
        intro x hx
        by_contra hMiss
        have hComp : denseSeq G n • x ∈ (C : Set X)ᶜ := hMiss
        obtain ⟨U, hU, hxU, hSub⟩ :=
          (isBasis_countableBasis X).isOpen_iff.1 C.isClosed.isOpen_compl _ hComp
        obtain ⟨y, hyU, hyC⟩ := h n ⟨U, hU⟩ ⟨x, hxU, hx⟩
        exact hSub hyU hyC
      intro g x hx
      have hClosed : IsClosed ((fun a : G ↦ a • x) ⁻¹' (C : Set X)) :=
        C.isClosed.preimage (continuous_id.smul continuous_const)
      have hSub : range (denseSeq G) ⊆ (fun a : G ↦ a • x) ⁻¹' (C : Set X) := by
        rintro _ ⟨n, rfl⟩
        exact hDenseMaps n hx
      exact closure_minimal hSub hClosed ((denseRange_denseSeq G) g)
  rw [hEq]
  apply Measurable.setOf
  apply Measurable.forall
  intro n
  apply Measurable.forall
  intro U
  have hU : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
  exact (measurable_effrosOpenHit (hU.preimage (continuous_const_smul (denseSeq G n)))).imp
    (measurable_effrosOpenHit hU)

/-- Transitivity is tested on pairs of basis opens and the dense sequence of group elements. -/
theorem measurableSet_effros_transitive :
    MeasurableSet {C : Closeds X | orbitTransitiveOn G (C : Set X)} := by
  classical
  letI : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let test (C : Closeds X) : Prop :=
    ∀ U V : countableBasis X, (U.val ∩ (C : Set X)).Nonempty ∧ (V.val ∩ (C : Set X)).Nonempty →
      ∃ n : ℕ, ((U.val ∩ (fun x : X ↦ denseSeq G n • x) ⁻¹' V.val) ∩ (C : Set X)).Nonempty
  have hEq : {C : Closeds X | orbitTransitiveOn G (C : Set X)} = {C : Closeds X | test C} := by
    ext C
    constructor
    · intro h U V hHit
      have hU : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
      have hV : IsOpen V.val := (isBasis_countableBasis X).isOpen V.property
      obtain ⟨g, x, hxU, hxC, hgV⟩ := h U.val V.val hU hV hHit.1 hHit.2
      obtain ⟨n, hn⟩ := (exists_smul_mem_iff_denseSeq (G := G) x hV).1 ⟨g, hgV⟩
      exact ⟨n, x, ⟨hxU, hn⟩, hxC⟩
    · intro h U V hU hV hHitU hHitV
      obtain ⟨x, hxU, hxC⟩ := hHitU
      obtain ⟨y, hyV, hyC⟩ := hHitV
      obtain ⟨U', hU', hxU', hU'U⟩ := (isBasis_countableBasis X).isOpen_iff.1 hU x hxU
      obtain ⟨V', hV', hyV', hV'V⟩ := (isBasis_countableBasis X).isOpen_iff.1 hV y hyV
      obtain ⟨n, z, ⟨hzU', hzV'⟩, hzC⟩ := h ⟨U', hU'⟩ ⟨V', hV'⟩
        ⟨⟨x, hxU', hxC⟩, ⟨y, hyV', hyC⟩⟩
      exact ⟨denseSeq G n, z, hU'U hzU', hzC, hV'V hzV'⟩
  rw [hEq]
  apply Measurable.setOf
  apply Measurable.forall
  intro U
  apply Measurable.forall
  intro V
  have hU : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
  have hV : IsOpen V.val := (isBasis_countableBasis X).isOpen V.property
  exact ((measurable_effrosOpenHit hU).and (measurable_effrosOpenHit hV)).imp
    (Measurable.exists fun n : ℕ ↦ measurable_effrosOpenHit
      (hU.inter (hV.preimage (continuous_const_smul (denseSeq G n)))))

end Action

/-- Pull a relation back to the square of a subset. -/
def relationOnClosed (C : Set X) (K : Set (X × X)) : Set (C × C) :=
  {p | (p.1.val, p.2.val) ∈ K}

theorem isClosed_relationOnClosed (C : Set X) {K : Set (X × X)} (hK : IsClosed K) :
    IsClosed (relationOnClosed C K) :=
  hK.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

section Rectangles

variable [SecondCountableTopology X]

/-- A relatively closed piece is nowhere dense exactly when every relative basis
rectangle with nonempty sides can be refined to an ambient rectangle avoiding the piece. -/
theorem isNowhereDense_relationOnClosed_iff (C : Set X) {K : Set (X × X)} (hK : IsClosed K) :
    IsNowhereDense (relationOnClosed C K) ↔
    ∀ U V : countableBasis X, (U.val ∩ C).Nonempty ∧ (V.val ∩ C).Nonempty →
      ∃ U' V' : countableBasis X,
        (U'.val ⊆ U.val ∧ V'.val ⊆ V.val ∧ Disjoint (U'.val ×ˢ V'.val) K) ∧
          (U'.val ∩ C).Nonempty ∧ (V'.val ∩ C).Nonempty := by
  let R := relationOnClosed C K
  have hR : IsClosed R := isClosed_relationOnClosed C hK
  constructor
  · intro hND U V hHit
    have hDense : Dense Rᶜ := (isClosed_isNowhereDense_iff_compl.1 ⟨hR, hND⟩).2
    let Uc : Set C := Subtype.val ⁻¹' U.val
    let Vc : Set C := Subtype.val ⁻¹' V.val
    have hU : IsOpen U.val := (isBasis_countableBasis X).isOpen U.property
    have hV : IsOpen V.val := (isBasis_countableBasis X).isOpen V.property
    have hRectOpen : IsOpen (Uc ×ˢ Vc) :=
      (hU.preimage continuous_subtype_val).prod (hV.preimage continuous_subtype_val)
    obtain ⟨x, hxU, hxC⟩ := hHit.1
    obtain ⟨y, hyV, hyC⟩ := hHit.2
    obtain ⟨p, hpUV, hpNot⟩ := hDense.inter_open_nonempty (Uc ×ˢ Vc) hRectOpen
      ⟨(⟨x, hxC⟩, ⟨y, hyC⟩), hxU, hyV⟩
    have hpNotK : (p.1.val, p.2.val) ∈ Kᶜ := hpNot
    obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ :=
      isOpen_prod_iff.1 hK.isOpen_compl _ _ hpNotK
    obtain ⟨U', hU', hpU', hU'Sub⟩ :=
      (isBasis_countableBasis X).isOpen_iff.1 (hU.inter hA) p.1.val ⟨hpUV.1, hpA⟩
    obtain ⟨V', hV', hpV', hV'Sub⟩ :=
      (isBasis_countableBasis X).isOpen_iff.1 (hV.inter hB) p.2.val ⟨hpUV.2, hpB⟩
    refine ⟨⟨U', hU'⟩, ⟨V', hV'⟩, ⟨fun _ h ↦ (hU'Sub h).1, fun _ h ↦ (hV'Sub h).1, ?_⟩,
      ⟨p.1.val, hpU', p.1.property⟩, ⟨p.2.val, hpV', p.2.property⟩⟩
    exact Set.disjoint_left.2 fun q hq ↦ hAB ⟨(hU'Sub hq.1).2, (hV'Sub hq.2).2⟩
  · intro h
    apply (isClosed_isNowhereDense_iff_compl.2 ⟨hR.isOpen_compl, ?_⟩).2
    apply dense_iff_inter_open.2
    intro W hW hWne
    obtain ⟨p, hp⟩ := hWne
    obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
    obtain ⟨U, hU, hPullU⟩ := (isOpen_induced_iff (f := (Subtype.val : C → X))).1 hA
    obtain ⟨V, hV, hPullV⟩ := (isOpen_induced_iff (f := (Subtype.val : C → X))).1 hB
    have hpU : p.1.val ∈ U := by
      change p.1 ∈ Subtype.val ⁻¹' U
      rw [hPullU]
      exact hpA
    have hpV : p.2.val ∈ V := by
      change p.2 ∈ Subtype.val ⁻¹' V
      rw [hPullV]
      exact hpB
    obtain ⟨Ui, hUi, hpUi, hUiU⟩ := (isBasis_countableBasis X).isOpen_iff.1 hU p.1.val hpU
    obtain ⟨Vi, hVi, hpVi, hViV⟩ := (isBasis_countableBasis X).isOpen_iff.1 hV p.2.val hpV
    obtain ⟨U', V', ⟨hU'Ui, hV'Vi, hDisj⟩, ⟨x, hxU', hxC⟩, ⟨y, hyV', hyC⟩⟩ :=
      h ⟨Ui, hUi⟩ ⟨Vi, hVi⟩
        ⟨⟨p.1.val, hpUi, p.1.property⟩, ⟨p.2.val, hpVi, p.2.property⟩⟩
    let xc : C := ⟨x, hxC⟩
    let yc : C := ⟨y, hyC⟩
    have hxPull : xc ∈ (Subtype.val : C → X) ⁻¹' U := hUiU (hU'Ui hxU')
    have hyPull : yc ∈ (Subtype.val : C → X) ⁻¹' V := hViV (hV'Vi hyV')
    refine ⟨(xc, yc), hAB ⟨hPullU ▸ hxPull, hPullV ▸ hyPull⟩, ?_⟩
    exact (Set.disjoint_left.1 hDisj) (show (x, y) ∈ U'.val ×ˢ V'.val from ⟨hxU', hyV'⟩)

theorem measurableSet_effros_nowhereDense {K : Set (X × X)} (hK : IsClosed K) :
    MeasurableSet {C : Closeds X | IsNowhereDense (relationOnClosed (C : Set X) K)} := by
  letI : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  simp only [isNowhereDense_relationOnClosed_iff _ hK]
  apply Measurable.setOf
  apply Measurable.forall
  intro U
  apply Measurable.forall
  intro V
  have hOpen (A : countableBasis X) : IsOpen A.val :=
    (isBasis_countableBasis X).isOpen A.property
  refine ((measurable_effrosOpenHit (hOpen U)).and (measurable_effrosOpenHit (hOpen V))).imp ?_
  apply Measurable.exists
  intro U'
  apply Measurable.exists
  intro V'
  exact measurable_const.and
    ((measurable_effrosOpenHit (hOpen U')).and (measurable_effrosOpenHit (hOpen V')))

end Rectangles

end Papers.DixmierSpectra260926319v2.Certificate

end
