module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace
open scoped Ordinal

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K]

namespace PolishSubgroup

/-- Restrict an ambient homomorphism to compatible Polish subgroups. -/
def restrictHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K)) : H.subgroup →* L.subgroup where
  toFun x := ⟨f x, h x.property⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x.val y.val)

@[simp] theorem coe_restrictHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K)) (x : H.subgroup) :
    ((H.restrictHom L f h x : L.subgroup) : K) = f x := rfl

/-- Continuity into the ambient target suffices for continuity of the intrinsic
restriction, by Borel compatibility and the registered automatic-continuity result. -/
theorem continuous_restrictHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (hf : Continuous f) (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K)) :
    @Continuous H.subgroup L.subgroup H.topology L.topology (H.restrictHom L f h) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : TopologicalSpace L.subgroup := L.topology
  let : PolishSpace L.subgroup := L.polish
  let : IsTopologicalGroup L.subgroup := L.topologicalGroup
  let : MeasurableSpace H.subgroup := borel H.subgroup
  let : BorelSpace H.subgroup := ⟨rfl⟩
  let : MeasurableSpace L.subgroup := borel L.subgroup
  let : BorelSpace L.subgroup := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  apply Literature.kechrisAutomaticContinuity _ _ (H.restrictHom L f h)
  apply baireMeasurableMap_of_measurable
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (H.restrictHom L f h) (@borel L.subgroup L.topology) ≤
    @borel H.subgroup H.topology
  rw [L.borel_eq, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hf.measurable.comp H.measurable_inclusion)

end PolishSubgroup

namespace Solecki

/-- The literal first carriers respect maps of pairs. Use inverse images of
intrinsic neighborhoods, then transport both ambient closure conditions. -/
theorem firstCarrier_mapsTo (H : PolishSubgroup G) (L : PolishSubgroup K)
    (f : G →* K) (fH : H.subgroup →* L.subgroup) (hf : Continuous f)
    (hfH : @Continuous H.subgroup L.subgroup H.topology L.topology fH)
    (hComm : ∀ x : H.subgroup, (fH x : K) = f x) :
    MapsTo f (firstCarrier H) (firstCarrier L) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace L.subgroup := L.topology
  intro x hx V hV hOne
  let W := fH ⁻¹' V
  have hOpen : IsOpen W := hV.preimage hfH
  have hOneW : (1 : H.subgroup) ∈ W := by simpa [W] using hOne
  obtain ⟨a, b, ha, hb⟩ := hx W hOpen hOneW
  have hSets : MapsTo f ((fun z : H.subgroup ↦ (z : G)) '' W)
      ((fun z : L.subgroup ↦ (z : K)) '' V) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fH z, hz, hComm z⟩
  have hClosure : MapsTo f (ambientClosure H W) (ambientClosure L V) := hSets.closure hf
  refine ⟨fH a, fH b, ?_, ?_⟩
  · simpa only [hComm, ← map_inv, ← map_mul] using hClosure ha
  · simpa only [hComm, ← map_inv, ← map_mul] using hClosure hb

end Solecki

private theorem soleckiStage_succ_mapsTo (H : PolishSubgroup G) (L : PolishSubgroup K)
    (f : G →* K) (hf : Continuous f)
    (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K)) (a : CountableOrdinal)
    (ha : MapsTo f ((soleckiStage H a).subgroup : Set G)
      ((soleckiStage L a).subgroup : Set K)) :
    MapsTo f ((soleckiStage H a.succ).subgroup : Set G)
      ((soleckiStage L a.succ).subgroup : Set K) := by
  let T := soleckiStage H a
  let U := soleckiStage L a
  let : TopologicalSpace T.subgroup := T.topology
  let : IsTopologicalGroup T.subgroup := T.topologicalGroup
  let : PolishSpace T.subgroup := T.polish
  let : TopologicalSpace U.subgroup := U.topology
  let : IsTopologicalGroup U.subgroup := U.topologicalGroup
  let : PolishSpace U.subgroup := U.polish
  let hT := soleckiStage_contains H a
  let hU := soleckiStage_contains L a
  let H' := H.inIntermediate T hT
  let L' := L.inIntermediate U hU
  let f' := T.restrictHom U f ha
  have hf' : Continuous f' := T.continuous_restrictHom U f hf ha
  have h' : MapsTo f' (H'.subgroup : Set T.subgroup) (L'.subgroup : Set U.subgroup) := by
    intro x hx
    exact (L.mem_inIntermediate U hU (f' x)).2 (h ((H.mem_inIntermediate T hT x).1 hx))
  let fH' := H'.restrictHom L' f' h'
  have hFirst : MapsTo f' ((soleckiFirstPolishSubgroup H').subgroup : Set T.subgroup)
      ((soleckiFirstPolishSubgroup L').subgroup : Set U.subgroup) := by
    rw [soleckiFirstPolishSubgroup_carrier, soleckiFirstPolishSubgroup_carrier]
    exact Solecki.firstCarrier_mapsTo H' L' f' fH' hf'
      (H'.continuous_restrictHom L' f' hf' h') (fun _ ↦ rfl)
  rw [soleckiStage_succ_subgroup_eq_firstInIntermediate H a hT,
    soleckiStage_succ_subgroup_eq_firstInIntermediate L a hU]
  change MapsTo f (((soleckiFirstPolishSubgroup H').subgroup.map T.subgroup.subtype) : Set G)
    (((soleckiFirstPolishSubgroup L').subgroup.map U.subgroup.subtype) : Set K)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f' x, hFirst hx, rfl⟩

/-- A continuous homomorphism of ambient Polish groups that maps the source
subgroup into the target subgroup respects the actual Solecki carriers at every
countable ordinal. -/
theorem soleckiStage_mapsTo (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (hf : Continuous f) (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K))
    (a : CountableOrdinal) :
    MapsTo f ((soleckiStage H a).subgroup : Set G) ((soleckiStage L a).subgroup : Set K) := by
  refine (@Ordinal.limitRecOn (fun o : Ordinal ↦ ∀ ho : o < ω₁,
    MapsTo f ((soleckiStage H ⟨o, ho⟩).subgroup : Set G)
      ((soleckiStage L ⟨o, ho⟩).subgroup : Set K)) a.val ?_ ?_ ?_) a.property
  · intro ho
    rw [soleckiStage_zero_subgroup, soleckiStage_zero_subgroup]
    exact h.closure hf
  · intro b ih hb
    let prev : CountableOrdinal := ⟨b, (lt_add_one b).trans hb⟩
    exact soleckiStage_succ_mapsTo H L f hf h prev (ih prev.property)
  · intro o ho ih hlo
    let l : CountableOrdinal := ⟨o, hlo⟩
    let sys := SequenceGroups.chosenCofinalSystem
    change MapsTo f ((soleckiStage H l).subgroup : Set G) ((soleckiStage L l).subgroup : Set K)
    rw [soleckiStage_limit_stage H l ho, soleckiStage_limit_stage L l ho,
      PolishSubgroup.intersection_subgroup, PolishSubgroup.intersection_subgroup]
    intro x hx
    rw [Subgroup.coe_iInf, mem_iInter] at hx ⊢
    intro n
    let b := sys.childLevel l n
    exact ih b.val (sys.childLevel_lt l ho.ne_bot n) b.property (hx n)

/-- The literal restriction of a map of pairs to their actual ordinal stages. -/
noncomputable def soleckiStageHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (hf : Continuous f) (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K))
    (a : CountableOrdinal) : (soleckiStage H a).subgroup →* (soleckiStage L a).subgroup :=
  (soleckiStage H a).restrictHom (soleckiStage L a) f (soleckiStage_mapsTo H L f hf h a)

@[simp] theorem coe_soleckiStageHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (hf : Continuous f) (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K))
    (a : CountableOrdinal) (x : (soleckiStage H a).subgroup) :
    ((soleckiStageHom H L f hf h a x : (soleckiStage L a).subgroup) : K) = f x := rfl

/-- The restricted map is continuous for the two actual intrinsic stage topologies. -/
theorem continuous_soleckiStageHom (H : PolishSubgroup G) (L : PolishSubgroup K) (f : G →* K)
    (hf : Continuous f) (h : MapsTo f (H.subgroup : Set G) (L.subgroup : Set K))
    (a : CountableOrdinal) :
    @Continuous (soleckiStage H a).subgroup (soleckiStage L a).subgroup
      (soleckiStage H a).topology (soleckiStage L a).topology (soleckiStageHom H L f hf h a) :=
  (soleckiStage H a).continuous_restrictHom (soleckiStage L a) f hf
    (soleckiStage_mapsTo H L f hf h a)

end Papers.ComplexityPolishSubgroups20261115
