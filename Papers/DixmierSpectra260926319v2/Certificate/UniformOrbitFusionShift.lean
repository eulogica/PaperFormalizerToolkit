module

public import Papers.DixmierSpectra260926319v2.Certificate.GoodOrbitClosureCategory
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Choosing a group shift in the uniform orbit fusion

At one stage there are finitely many pairs of prefixes. The closed vertical
sections that each pair must avoid are relatively nowhere dense. A first-index
search through the dense sequence chooses a shift satisfying all the tests.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

variable {G X I : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [t : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [Finite I]

/-- The finite avoidance step at TeX 3669–3676. Every translate in the second
coordinate can be put outside the forbidden section by a single group shift. -/
theorem exists_cross_avoiding_shift
    (K : ClosedOrbitCover G X) (C : GoodOrbitClosure G t) (r : X)
    (hC : closure (MulAction.orbit G r) = C.val) (g : I → G) (n : ℕ)
    {U : Set X} (hU : IsOpen U) (hrU : r ∈ U) :
    ∃ j : ℕ, denseSeq G j • r ∈ U ∧
      ∀ s u : I, (g s • r, g u • (denseSeq G j • r)) ∉ K.piece n := by
  let Y := C.val
  have hClosed : IsClosed C.val := hC ▸ isClosed_closure
  letI : PolishSpace Y := hClosed.polishSpace
  have hrC : r ∈ C.val := hC ▸ subset_closure (MulAction.mem_orbit_self r)
  have hInv (a : G) : MapsTo (fun x : X ↦ a • x) C.val C.val := by
    intro x hx
    exact hC ▸ (MulAction.mapsTo_smul_orbit a r).closure (continuous_const_smul a) (hC.symm ▸ hx)
  let translate (a : G) : Y ≃ₜ Y :=
    (Homeomorph.smul (α := X) a).subtype (fun x ↦ show x ∈ C.val ↔ a • x ∈ C.val from
      ⟨fun hx ↦ hInv a hx, fun hx ↦ by
        have hBack : a⁻¹ • (a • x) ∈ C.val := hInv a⁻¹ hx
        simpa only [inv_smul_smul] using hBack⟩)
  let forbidden (p : I × I) : Set Y := {y | (g p.1 • r, y.val) ∈ K.piece n}
  have hForbiddenClosed (p : I × I) : IsClosed (forbidden p) :=
    (K.closed_piece n).preimage (continuous_const.prodMk continuous_subtype_val)
  have hForbiddenND (p : I × I) : IsNowhereDense (forbidden p) :=
    GoodOrbitClosure.isNowhereDense_section K C ⟨g p.1 • r, hInv (g p.1) hrC⟩ n
  let tests (p : I × I) : Set Y := translate (g p.2) ⁻¹' (forbidden p)ᶜ
  have hTestOpen (p : I × I) : IsOpen (tests p) :=
    (hForbiddenClosed p).isOpen_compl.preimage (translate (g p.2)).continuous
  have hTestDense (p : I × I) : Dense (tests p) :=
    ((isClosed_isNowhereDense_iff_compl.1 ⟨hForbiddenClosed p, hForbiddenND p⟩).2).preimage
      (translate (g p.2)).isOpenMap
  let V : Set X := U ∩ ⋂ p : I × I, {y | (g p.1 • r, g p.2 • y) ∉ K.piece n}
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite fun p ↦
    (K.closed_piece n).isOpen_compl.preimage
      (continuous_const.prodMk (continuous_const_smul (g p.2))))
  obtain ⟨y, hyTest, hyU⟩ := (dense_iInter_of_isOpen hTestOpen hTestDense).exists_mem_open
    (hU.preimage (continuous_subtype_val : Continuous (Subtype.val : Y → X)))
    ⟨⟨r, hrC⟩, hrU⟩
  have hyV : y.val ∈ V := ⟨hyU, Set.mem_iInter.2 fun p ↦ Set.mem_iInter.1 hyTest p⟩
  have hyClosure : y.val ∈ closure (MulAction.orbit G r) := hC.symm ▸ y.property
  obtain ⟨z, hzV, hzOrbit⟩ := (mem_closure_iff.1 hyClosure) V hV hyV
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.1 hzOrbit
  obtain ⟨j, hj⟩ := (exists_smul_mem_iff_denseSeq (G := G) r hV).1 ⟨a, hzV⟩
  exact ⟨j, hj.1, fun s u ↦ Set.mem_iInter.1 hj.2 (s, u)⟩

/-- The choice of shift is measurable when the orbit representative, finite group
prefixes, and the preceding basis index vary measurably. The geometric tests use a
fixed sequence of opens and a fixed closed piece at the stage. -/
theorem exists_measurable_cross_avoiding_index
    {D : Type*} [MeasurableSpace D] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace G] [BorelSpace G]
    (K : ClosedOrbitCover G X) (n : ℕ) (C : D → GoodOrbitClosure G t)
    (r : D → X) (hr : Measurable r)
    (hC : ∀ d, closure (MulAction.orbit G (r d)) = (C d).val)
    (g : D → I → G) (hg : ∀ i, Measurable (fun d ↦ g d i))
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k))
    (previous : D → ℕ) (hPrevious : Measurable previous)
    (hInside : ∀ d, r d ∈ U (previous d)) :
    ∃ j : D → ℕ, Measurable j ∧ ∀ d, denseSeq G (j d) • r d ∈ U (previous d) ∧
      ∀ s u : I, (g d s • r d, g d u • (denseSeq G (j d) • r d)) ∉ K.piece n := by
  classical
  let test (d : D) (j : ℕ) : Prop :=
    denseSeq G j • r d ∈ U (previous d) ∧
      ∀ s u : I, (g d s • r d, g d u • (denseSeq G j • r d)) ∉ K.piece n
  have hExists (d : D) : ∃ j, test d j :=
    exists_cross_avoiding_shift K (C d) (r d) (hC d) (g d) n (hU (previous d)) (hInside d)
  have hSmul : Measurable (fun x : G × X ↦ x.1 • x.2) := continuous_smul.measurable
  have hTest (j : ℕ) : MeasurableSet {d : D | test d j} := by
    have hjr : Measurable (fun d ↦ denseSeq G j • r d) :=
      (continuous_const_smul (denseSeq G j)).measurable.comp hr
    have hHit :
        {d : D | denseSeq G j • r d ∈ U (previous d)} =
          ⋃ k : ℕ, previous ⁻¹' {k} ∩ {d : D | denseSeq G j • r d ∈ U k} := by
      ext d
      constructor
      · intro hd
        exact Set.mem_iUnion.2 ⟨previous d, rfl, hd⟩
      · intro hd
        obtain ⟨k, hk, hdk⟩ := Set.mem_iUnion.1 hd
        have heq : previous d = k := hk
        change denseSeq G j • r d ∈ U (previous d)
        change denseSeq G j • r d ∈ U k at hdk
        rw [heq]
        exact hdk
    have hHitMeas : MeasurableSet {d : D | denseSeq G j • r d ∈ U (previous d)} := by
      rw [hHit]
      exact MeasurableSet.iUnion fun k ↦
        (hPrevious (MeasurableSet.singleton k)).inter (hjr (hU k).measurableSet)
    apply Measurable.setOf
    refine hHitMeas.mem.and ?_
    apply Measurable.forall
    intro s
    apply Measurable.forall
    intro u
    have hs : Measurable (fun d ↦ g d s • r d) := hSmul.comp ((hg s).prodMk hr)
    have hu : Measurable (fun d ↦ g d u • (denseSeq G j • r d)) :=
      hSmul.comp ((hg u).prodMk hjr)
    exact ((hs.prodMk hu) (K.closed_piece n).isOpen_compl.measurableSet).mem
  exact ⟨fun d ↦ Nat.find (hExists d), measurable_find hExists hTest,
    fun d ↦ Nat.find_spec (hExists d)⟩

end Papers.DixmierSpectra260926319v2.Certificate

end
