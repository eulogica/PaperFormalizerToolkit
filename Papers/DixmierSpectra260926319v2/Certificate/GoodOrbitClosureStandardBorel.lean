module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitClosureSelector

/-!
# Standard Borel good-closure carriers

The measurable selector identifies the hit-generated good-closure space with
the Borel set of selected representatives. This supplies the standard Borel
spaces for the Borel inverse-limit theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Topology TopologicalSpace

section GoodClosures

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [SeparableSpace G]
  [t : TopologicalSpace X] [PolishSpace X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]

/-- The orbit closure of a point outside the locally closed orbit locus. -/
def goodOrbitClosureOfPoint
    (x : ((locallyClosedOrbitLocus G : Set X)ᶜ : Set X)) : GoodOrbitClosure G t :=
  ⟨closure (MulAction.orbit G x.val), x.val, x.property, rfl⟩

theorem measurable_goodOrbitClosureOfPoint :
    Measurable (goodOrbitClosureOfPoint (G := G) (X := X)) := by
  apply measurable_generateFrom
  rintro _ ⟨U, hU, rfl⟩
  let Y := ((locallyClosedOrbitLocus G : Set X)ᶜ : Set X)
  let A (j : ℕ) : Set Y := {x | denseSeq G j • x.val ∈ U}
  have hEq :
      goodOrbitClosureOfPoint ⁻¹' GoodOrbitClosure.hit (G := G) t U = ⋃ j, A j := by
    ext x
    change (U ∩ closure (MulAction.orbit G x.val)).Nonempty ↔ x ∈ ⋃ j, A j
    constructor
    · rintro ⟨z, hzU, hzClosure⟩
      obtain ⟨y, hyU, hyOrbit⟩ := (mem_closure_iff.1 hzClosure) U hU hzU
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hyOrbit
      obtain ⟨j, hj⟩ := (exists_smul_mem_iff_denseSeq (G := G) x.val hU).1 ⟨g, hyU⟩
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    · intro h
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact ⟨denseSeq G j • x.val, hj, subset_closure
        (MulAction.mem_orbit_iff.2 ⟨denseSeq G j, rfl⟩)⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun j ↦
    (hU.preimage ((continuous_const_smul (denseSeq G j)).comp continuous_subtype_val)).measurableSet

/-- The good-closure carrier with its Effros structure is standard Borel.
The Borel section identifies it with a Borel set in the original Polish space. -/
theorem standardBorelSpace_goodOrbitClosure (K : ClosedOrbitCover G X) :
    StandardBorelSpace (GoodOrbitClosure G t) := by
  let Y := ((locallyClosedOrbitLocus G : Set X)ᶜ : Set X)
  let D := GoodOrbitClosure G t
  let p : Y → D := goodOrbitClosureOfPoint
  have hp : Measurable p := measurable_goodOrbitClosureOfPoint
  obtain ⟨r, hr, hRep⟩ := exists_measurable_denseOrbitRepresentative (G := G) (X := X)
  have hOutside (C : D) : r C ∈ Y := by
    change r C ∉ locallyClosedOrbitLocus G
    intro hLocal
    obtain ⟨x, hx, hC⟩ := C.property
    have hRepLocal : IsLocallyClosed (MulAction.orbit G (r C)) := hLocal
    have hOrbit := orbit_eq_of_closure_eq_of_isLocallyClosed hRepLocal ((hRep C).trans hC)
    apply hx
    change IsLocallyClosed (MulAction.orbit G x)
    exact hOrbit ▸ hRepLocal
  let q (C : D) : Y := ⟨r C, hOutside C⟩
  have hq : Measurable q := hr.subtype_mk
  have hpq (C : D) : p (q C) = C := Subtype.ext (hRep C)
  letI : StandardBorelSpace Y := (measurableSet_locallyClosedOrbitLocus K).compl.standardBorel
  let fixed : Set Y := {x | q (p x) = x}
  have hFixed : MeasurableSet fixed := measurableSet_eq_fun (hq.comp hp) measurable_id
  have hqFixed (C : D) : q C ∈ fixed := by
    change q (p (q C)) = q C
    exact congrArg q (hpq C)
  let e : fixed ≃ᵐ D :=
    { toEquiv :=
        { toFun := fun x ↦ p x.val
          invFun := fun C ↦ ⟨q C, hqFixed C⟩
          left_inv := fun x ↦ Subtype.ext x.property
          right_inv := hpq }
      measurable_toFun := hp.comp measurable_subtype_coe
      measurable_invFun := hq.subtype_mk (h := hqFixed) }
  obtain ⟨s, hsBorel, hsPolish⟩ := hFixed.standardBorel.polish
  letI : TopologicalSpace fixed := s
  letI : BorelSpace fixed := hsBorel
  letI : PolishSpace fixed := hsPolish
  letI : TopologicalSpace D := s.induced e.symm
  have hBorel : BorelSpace D := e.symm.measurableEmbedding.borelSpace ⟨rfl⟩
  have hPolish : PolishSpace D := e.symm.toEquiv.polishSpace_induced
  exact ⟨⟨s.induced e.symm, hBorel, hPolish⟩⟩

end GoodClosures

section InverseLimit

variable {G X : Type*} [Group G] [MulAction G X] [tG : TopologicalSpace G] [SeparableSpace G]

/-- The Borel inverse-limit lemma, including the intersection formula and the Borel
choice of a common orbit representative (TeX 3720–3794). -/
theorem orbitClosureInverseLimit_borel (t : ℕ → TopologicalSpace X)
    (hIncreasing : Antitone t) (hPolish : ∀ n, @PolishSpace X (t n))
    (hAction : ∀ n, @ContinuousSMul G X _ tG (t n))
    (K : @ClosedOrbitCover G X _ _ (t 0)) :
    StandardBorelSpace (GoodOrbitClosure G (iInf t)) ∧
    StandardBorelSpace (CompatibleOrbitClosures G t) ∧
    (∃ e : GoodOrbitClosure G (iInf t) ≃ᵐ CompatibleOrbitClosures G t,
      (∀ C n, ((e C).val n).val = @closure X (t n) C.val) ∧
      ∀ C, (e.symm C).val = ⋂ n, (C.val n).val) ∧
    ∃ r : CompatibleOrbitClosures G t → X, @Measurable _ _ inferInstance (@borel X (iInf t)) r ∧
      ∀ C n, @closure X (t n) (MulAction.orbit G (r C)) = (C.val n).val := by
  obtain ⟨_, hJoinPolish, _, hJoinAction, _⟩ := smoothHull_countable_join (t 0) t (hPolish 0)
    hPolish (fun n ↦ hIncreasing (Nat.zero_le n)) hIncreasing hAction K
  have hAt (s : TopologicalSpace X) (hsRefines : s ≤ t 0) (hsPolish : @PolishSpace X s)
      (hsAction : @ContinuousSMul G X _ tG s) : StandardBorelSpace (GoodOrbitClosure G s) := by
    letI : TopologicalSpace X := s
    letI : PolishSpace X := hsPolish
    letI : ContinuousSMul G X := hsAction
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    exact standardBorelSpace_goodOrbitClosure (K.refine hsRefines)
  let e := orbitClosureInverseLimitMeasurableEquiv t hIncreasing hPolish hAction hJoinPolish hJoinAction K
  refine ⟨hAt (iInf t) (iInf_le t 0) hJoinPolish hJoinAction,
    standardBorelSpace_compatibleOrbitClosures t hIncreasing hPolish hAction K
      (fun n ↦ hAt (t n) (hIncreasing (Nat.zero_le n)) (hPolish n) (hAction n)),
    ⟨e, fun _ _ ↦ rfl, ?_⟩,
    exists_measurable_compatibleOrbitRepresentative t hIncreasing hPolish hAction hJoinPolish hJoinAction K⟩
  intro C
  have hCoord :
      orbitClosureCoordinates t hIncreasing hPolish hAction hJoinPolish hJoinAction K (e.symm C) = C :=
    e.apply_symm_apply C
  have hRecover := orbitClosureCoordinates_recover t hIncreasing hPolish hAction hJoinPolish hJoinAction K
    (e.symm C)
  rw [hCoord] at hRecover
  exact hRecover.symm

end InverseLimit

end Papers.DixmierSpectra260926319v2.Certificate

end
