module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiPublishedInputs
public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DenseInduced
public import Mathlib.Topology.Constructions
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention
public import Papers.ComplexityPolishSubgroups20261115.Foundations.IntersectionTopology

/-!
# The actual first Solecki Polish subgroup and its canonical topology

The carrier is the literal two-sided ambient-closure formula. The exact registered
published source supplies its compatible Polish witness; the imported local proofs
give canonical uniqueness and the full translated-closure neighborhood basis.
No arbitrary subgroup, extra caller assumption or canonical-topology axiom is used.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

/-- Recursive stage data retain the two source properties needed at successor and limit
steps: the fixed original subgroup is contained in, and dense in, every stage. -/
structure SoleckiStageData (H : PolishSubgroup G) where
  stage : PolishSubgroup G
  sourceMap : H.subgroup →* stage.subgroup
  sourceMap_to_ambient : stage.subgroup.subtype.comp sourceMap = H.subgroup.subtype
  source_dense : @Dense stage.subgroup stage.topology (Set.range sourceMap)

namespace SoleckiStageData

theorem contains {H : PolishSubgroup G} (D : SoleckiStageData H) :
    H.subgroup ≤ D.stage.subgroup := by
  intro x hxH
  let xH : H.subgroup := ⟨x, hxH⟩
  have hx := (D.sourceMap xH).property
  have heq := congrArg (fun f : H.subgroup →* G => f xH) D.sourceMap_to_ambient
  change (D.sourceMap xH : G) = (xH : G) at heq
  change (xH : G) ∈ D.stage.subgroup
  rw [← heq]
  exact hx

end SoleckiStageData

/-- Carrier-level stage data used by transfinite recursion. Unlike `SoleckiStageData`,
this package does not assume source density. -/
structure SoleckiStageCarrierData (H : PolishSubgroup G) where
  stage : PolishSubgroup G
  sourceMap : H.subgroup →* stage.subgroup
  sourceMap_to_ambient : stage.subgroup.subtype.comp sourceMap = H.subgroup.subtype

namespace SoleckiStageCarrierData

theorem contains {H : PolishSubgroup G} (D : SoleckiStageCarrierData H) :
    H.subgroup ≤ D.stage.subgroup := by
  intro x hxH
  let xH : H.subgroup := ⟨x, hxH⟩
  have hx := (D.sourceMap xH).property
  have heq := congrArg (fun f : H.subgroup →* G => f xH) D.sourceMap_to_ambient
  change (D.sourceMap xH : G) = (xH : G) at heq
  change (xH : G) ∈ D.stage.subgroup
  rw [← heq]
  exact hx

end SoleckiStageCarrierData

namespace SoleckiStageData

def toCarrierData {H : PolishSubgroup G} (D : SoleckiStageData H) :
    SoleckiStageCarrierData H :=
  ⟨D.stage, D.sourceMap, D.sourceMap_to_ambient⟩

end SoleckiStageData

/-- A successor construction can be run from carrier data alone. -/
structure SoleckiStageSuccessorResult (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) where
  data : SoleckiStageCarrierData H
  stage_le : data.stage.subgroup ≤ D.stage.subgroup
  source_dense : @Dense data.stage.subgroup data.stage.topology (Set.range data.sourceMap)

/-- A continuous injective range constructor transports any dense subset of its source to a
dense subset for the constructed range topology. -/
theorem dense_range_of_continuous_injective_hom {Z : Type*} [Group Z]
    [TopologicalSpace Z] [IsTopologicalGroup Z] [PolishSpace Z]
    (f : Z →* G) (hf : Continuous f) (hi : Function.Injective f)
    {A : Set Z} (hA : Dense A) :
    @Dense f.range (PolishSubgroup.ofContinuousInjectiveHom f hf hi).topology
      ((MonoidHom.ofInjective hi) '' A) := by
  let e : Z ≃* f.range := MonoidHom.ofInjective hi
  change @Dense f.range (TopologicalSpace.induced e.symm inferInstance) (e '' A)
  apply dense_induced_of_dense_image _ e.symm
  have heq : e.symm '' (e '' A) = A := by
    ext x
    simp [e]
  rw [heq]
  exact hA

/-- The actual first-stage Polish subgroup, with the intrinsic topology on the
source's literal carrier. All compatibility data are carried by PolishSubgroup. -/
-- @node: helper:solecki-first-polish-subgroup
noncomputable def soleckiFirstPolishSubgroup (H : PolishSubgroup G) : PolishSubgroup G :=
  Solecki.publishedFirstStageWitness H

/-- Exact carrier correspondence with the explicit first Solecki construction. -/
-- @node: helper:solecki-first-carrier
theorem soleckiFirstPolishSubgroup_carrier (H : PolishSubgroup G) :
    ((soleckiFirstPolishSubgroup H).subgroup : Set G) = Solecki.firstCarrier H :=
  Solecki.publishedFirstStage_carrier H

/-- The full source specification, with the same actual witness in every clause. -/
theorem soleckiFirstPolishSubgroup_spec (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    (K.subgroup : Set G) = Solecki.firstCarrier H ∧
      BorelHierarchy.IsPi G 3 (K.subgroup : Set G) ∧
      ∃ h : H.subgroup ≤ K.subgroup,
        @Dense K.subgroup K.topology (Set.range (PolishSubgroup.inclusion h)) ∧
        (∀ A : Set G, BorelHierarchy.IsPi G 3 A → (H.subgroup : Set G) ⊆ A →
          @IsMeagre K.subgroup K.topology {x : K.subgroup | (x : G) ∉ A}) ∧
        ∃ V : ℕ → Set H.subgroup, Solecki.GoodBasis H V ∧
          Solecki.FirstSequentialStatement H K V :=
  Solecki.ofFirstStageStatement_spec H (Literature.soleckiFirstStage H)

/-- Ambient Pi03 membership; no exact nonselfdual complexity is asserted. -/
-- @node: helper:solecki-first-pi3
theorem soleckiFirstPolishSubgroup_isPi3 (H : PolishSubgroup G) :
    BorelHierarchy.IsPi G 3 ((soleckiFirstPolishSubgroup H).subgroup : Set G) :=
  (soleckiFirstPolishSubgroup_spec H).2.1

/-- The original subgroup is contained in the actual first-stage carrier. -/
-- @node: helper:solecki-first-contains
theorem soleckiFirstPolishSubgroup_contains (H : PolishSubgroup G) :
    H.subgroup ≤ (soleckiFirstPolishSubgroup H).subgroup :=
  (soleckiFirstPolishSubgroup_spec H).2.2.choose

/-- Density is in the new intrinsic topology, with the literal inclusion map. -/
-- @node: helper:solecki-first-dense
theorem soleckiFirstPolishSubgroup_dense (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    @Dense K.subgroup K.topology
      (Set.range (PolishSubgroup.inclusion (soleckiFirstPolishSubgroup_contains H))) :=
  (soleckiFirstPolishSubgroup_spec H).2.2.choose_spec.1

/-- Exact relative comeagerness, expressed by meagreness of the complement. -/
-- @node: helper:solecki-first-absorption
theorem soleckiFirstPolishSubgroup_absorption (H : PolishSubgroup G)
    (A : Set G) (hA : BorelHierarchy.IsPi G 3 A) (hHA : (H.subgroup : Set G) ⊆ A) :
    @IsMeagre (soleckiFirstPolishSubgroup H).subgroup (soleckiFirstPolishSubgroup H).topology
      {x | (x : G) ∉ A} :=
  (soleckiFirstPolishSubgroup_spec H).2.2.choose_spec.2.1 A hA hHA

/-- Equality of intrinsic and inherited Borel structures on the actual carrier. -/
-- @node: helper:solecki-first-borel
theorem soleckiFirstPolishSubgroup_borel (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    @borel K.subgroup K.topology =
      MeasurableSpace.comap (fun x : K.subgroup ↦ (x : G)) (borel G) :=
  Solecki.publishedFirstStage_borel H

/-- The ambient inclusion is derived by the registered automatic-continuity theorem. -/
-- @node: helper:solecki-first-continuous-ambient
theorem soleckiFirstPolishSubgroup_continuous (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    @Continuous K.subgroup G K.topology inferInstance (fun x ↦ (x : G)) :=
  PolishSubgroup.continuous_inclusion (soleckiFirstPolishSubgroup H)

/-- The original-to-first-stage inclusion is continuous for the two intrinsic topologies. -/
-- @node: helper:solecki-first-continuous-original
theorem soleckiFirstPolishSubgroup_continuous_original (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    @Continuous H.subgroup K.subgroup H.topology K.topology
      (PolishSubgroup.inclusion (soleckiFirstPolishSubgroup_contains H)) :=
  PolishSubgroup.continuous_subgroup_inclusion (soleckiFirstPolishSubgroup_contains H)

/-- The locally proved full neighborhood basis, for every point of the actual stage. -/
-- @node: helper:solecki-first-basis
theorem soleckiFirstPolishSubgroup_hasBasis (H : PolishSubgroup G)
    (x : (soleckiFirstPolishSubgroup H).subgroup) :
    let K := soleckiFirstPolishSubgroup H
    (@nhds K.subgroup K.topology x).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen H.subgroup H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y : K.subgroup | (y : G) ∈ Solecki.translatedAmbientClosure H W (x : G)}) :=
  Solecki.publishedFirstStage_hasBasis H x

/-- The carrier determines the intrinsic compatible topology uniquely. -/
-- @node: helper:solecki-first-unique
theorem soleckiFirstPolishSubgroup_unique (H K : PolishSubgroup G)
    (hK : (K.subgroup : Set G) = Solecki.firstCarrier H) :
    soleckiFirstPolishSubgroup H = K :=
  Solecki.publishedFirstStage_unique H K hK

/-- Stage zero is the ambient topological closure of the original Polish subgroup, equipped
with its inherited topology. The closed-subset Polish instance and the range constructor
record it as a compatible Polish subgroup of the original ambient group. -/
noncomputable def soleckiStageZero (H : PolishSubgroup G) : PolishSubgroup G := by
  let C := H.subgroup.topologicalClosure
  letI : PolishSpace C := H.subgroup.isClosed_topologicalClosure.polishSpace
  exact PolishSubgroup.ofContinuousInjectiveHom C.subtype continuous_subtype_val
    Subtype.val_injective

@[simp] theorem soleckiStageZero_subgroup (H : PolishSubgroup G) :
    (soleckiStageZero H).subgroup = H.subgroup.topologicalClosure := by
  letI : PolishSpace (H.subgroup.topologicalClosure) :=
    H.subgroup.isClosed_topologicalClosure.polishSpace
  change H.subgroup.topologicalClosure.subtype.range = H.subgroup.topologicalClosure
  exact Subgroup.range_subtype H.subgroup.topologicalClosure

theorem soleckiStageZero_contains (H : PolishSubgroup G) :
    H.subgroup ≤ (soleckiStageZero H).subgroup := by
  rw [soleckiStageZero_subgroup]
  exact Subgroup.le_topologicalClosure H.subgroup

/-- The original subgroup is dense in stage zero for its inherited topology. -/
theorem soleckiStageZero_dense (H : PolishSubgroup G) :
    @Dense (soleckiStageZero H).subgroup (soleckiStageZero H).topology
      (Set.range (PolishSubgroup.inclusion (soleckiStageZero_contains H))) := by
  let C := H.subgroup.topologicalClosure
  letI : PolishSpace C := H.subgroup.isClosed_topologicalClosure.polishSpace
  let e : C ≃* C.subtype.range := MonoidHom.ofInjective Subtype.val_injective
  let sourceToC : H.subgroup → C := fun x =>
    ⟨x, Subgroup.le_topologicalClosure H.subgroup x.property⟩
  have hsource : Dense (Set.range sourceToC) := by
    rw [Subtype.dense_iff]
    intro x hx
    have heq : Subtype.val '' Set.range sourceToC = (H.subgroup : Set G) := by
      ext g
      constructor
      · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
        exact y.property
      · intro hg
        exact ⟨sourceToC ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    have hcl : closure (Subtype.val '' Set.range sourceToC) = closure (H.subgroup : Set G) :=
      congrArg closure heq
    have hx' : x ∈ closure (H.subgroup : Set G) := by
      change x ∈ (H.subgroup.topologicalClosure : Set G) at hx
      simpa only [Subgroup.topologicalClosure_coe] using hx
    exact hcl.symm ▸ hx'
  have h := soleckiStageZero_contains H
  have heval (x : H.subgroup) :
      e.symm (PolishSubgroup.inclusion h x) = sourceToC x := by
    apply Subtype.ext
    have hh := MonoidHom.apply_ofInjective_symm (f := C.subtype) Subtype.val_injective
      (PolishSubgroup.inclusion h x)
    change ((e.symm (PolishSubgroup.inclusion h x) : C) : G) = (x : G)
    simpa [PolishSubgroup.inclusion] using hh
  have hrange : e.symm '' Set.range (PolishSubgroup.inclusion h) = Set.range sourceToC := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, hy⟩
      exact ⟨x, (heval x).symm.trans hy⟩
    · rintro ⟨x, rfl⟩
      exact ⟨PolishSubgroup.inclusion h x, ⟨x, rfl⟩, heval x⟩
  change @Dense C.subtype.range (TopologicalSpace.induced e.symm inferInstance)
    (Set.range (PolishSubgroup.inclusion h))
  apply dense_induced_of_dense_image _ e.symm
  rw [hrange]
  exact hsource

noncomputable def soleckiStageZeroData (H : PolishSubgroup G) : SoleckiStageData H :=
  ⟨soleckiStageZero H, PolishSubgroup.inclusion (soleckiStageZero_contains H), by
    ext x
    rfl, soleckiStageZero_dense H⟩

/-- The recursive successor stage: apply Solecki's first-stage construction inside the
previous stage and transport its intrinsic topology back to an actual Polish subgroup of G.
The fixed original subgroup remains continuously and densely embedded in the new stage. -/
-- @node: helper:solecki-successor-stage
noncomputable def soleckiStageSuccessorConstruction (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) : SoleckiStageSuccessorResult H D := by
  letI : TopologicalSpace H.subgroup := H.topology
  letI : IsTopologicalGroup H.subgroup := H.topologicalGroup
  letI : PolishSpace H.subgroup := H.polish
  letI : TopologicalSpace D.stage.subgroup := D.stage.topology
  letI : IsTopologicalGroup D.stage.subgroup := D.stage.topologicalGroup
  letI : PolishSpace D.stage.subgroup := D.stage.polish
  have hfEq : D.sourceMap = PolishSubgroup.inclusion D.contains := by
    ext x
    exact congrArg (fun f : H.subgroup →* G => f x) D.sourceMap_to_ambient
  have hf : Continuous D.sourceMap := by
    rw [hfEq]
    exact PolishSubgroup.continuous_subgroup_inclusion D.contains
  have hi : Function.Injective D.sourceMap := by
    intro x y hxy
    apply Subtype.ext
    have hx := congrArg (fun f : H.subgroup →* G => f x) D.sourceMap_to_ambient
    have hy := congrArg (fun f : H.subgroup →* G => f y) D.sourceMap_to_ambient
    change (D.sourceMap x : G) = (x : G) at hx
    change (D.sourceMap y : G) = (y : G) at hy
    calc
      (x : G) = (D.sourceMap x : G) := hx.symm
      _ = (D.sourceMap y : G) := congrArg (fun z : D.stage.subgroup => (z : G)) hxy
      _ = (y : G) := hy
  let Hprev : PolishSubgroup D.stage.subgroup :=
    PolishSubgroup.ofContinuousInjectiveHom D.sourceMap hf hi
  let q : H.subgroup ≃* Hprev.subgroup := MonoidHom.ofInjective hi
  let K : PolishSubgroup D.stage.subgroup := soleckiFirstPolishSubgroup Hprev
  letI : TopologicalSpace K.subgroup := K.topology
  letI : IsTopologicalGroup K.subgroup := K.topologicalGroup
  letI : PolishSpace K.subgroup := K.polish
  let hK := soleckiFirstPolishSubgroup_contains Hprev
  let r : H.subgroup →* K.subgroup :=
    (PolishSubgroup.inclusion hK).comp q.toMonoidHom
  have hrange : Set.range r = Set.range (PolishSubgroup.inclusion hK) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨q x, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := q.surjective y
      exact ⟨x, rfl⟩
  have hFirstDense : @Dense K.subgroup K.topology
      (Set.range (PolishSubgroup.inclusion hK)) := by
    simpa [K, hK] using soleckiFirstPolishSubgroup_dense Hprev
  have hrDense : @Dense K.subgroup K.topology (Set.range r) := by
    rw [hrange]
    exact hFirstDense
  let g : K.subgroup →* G :=
    D.stage.subgroup.subtype.comp K.subgroup.subtype
  have hg : Continuous g := by
    change Continuous (fun x : K.subgroup => (x : G))
    exact (PolishSubgroup.continuous_inclusion D.stage).comp
      (@PolishSubgroup.continuous_inclusion D.stage.subgroup _ D.stage.topology
        D.stage.topologicalGroup D.stage.polish K)
  have hiG : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hxy
  let S : PolishSubgroup G := PolishSubgroup.ofContinuousInjectiveHom g hg hiG
  let qG : K.subgroup ≃* S.subgroup := by
    change K.subgroup ≃* g.range
    exact MonoidHom.ofInjective hiG
  let sourceMap : H.subgroup →* S.subgroup := qG.toMonoidHom.comp r
  have hAmbient : S.subgroup.subtype.comp sourceMap = H.subgroup.subtype := by
    ext x
    change g (r x) = (x : G)
    change ((q x : Hprev.subgroup) : G) = (x : G)
    have hq : ((q x : Hprev.subgroup) : D.stage.subgroup) = D.sourceMap x := by
      change ((MonoidHom.ofInjective hi) x : D.stage.subgroup) = D.sourceMap x
      exact MonoidHom.ofInjective_apply hi
    have hx := congrArg (fun f : H.subgroup →* G => f x) D.sourceMap_to_ambient
    change (D.sourceMap x : G) = (x : G) at hx
    rw [hq]
    exact hx
  have hStageBelow : S.subgroup ≤ D.stage.subgroup := by
    change g.range ≤ D.stage.subgroup
    rintro z ⟨x, rfl⟩
    exact (K.subgroup.subtype x).property
  have hMapRange : Set.range sourceMap = qG '' Set.range r := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨r x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have hDense : @Dense S.subgroup S.topology (Set.range sourceMap) := by
    rw [hMapRange]
    exact dense_range_of_continuous_injective_hom g hg hiG hrDense
  exact ⟨⟨S, sourceMap, hAmbient⟩, hStageBelow, hDense⟩

/-- Carrier part of the successor operation; its input does not carry a density proof. -/
noncomputable def soleckiStageSuccessorCarrierData (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) : SoleckiStageCarrierData H :=
  (soleckiStageSuccessorConstruction H D).data

theorem soleckiStageSuccessorCarrierData_le (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) :
    (soleckiStageSuccessorCarrierData H D).stage.subgroup ≤ D.stage.subgroup :=
  (soleckiStageSuccessorConstruction H D).stage_le

theorem soleckiStageSuccessorCarrierData_dense (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) :
    @Dense (soleckiStageSuccessorCarrierData H D).stage.subgroup
      (soleckiStageSuccessorCarrierData H D).stage.topology
      (Set.range (soleckiStageSuccessorCarrierData H D).sourceMap) := by
  exact (soleckiStageSuccessorConstruction H D).source_dense

/-- Compatibility wrapper retaining the original full-data successor signature. -/
noncomputable def soleckiStageSuccessorData (H : PolishSubgroup G)
    (D : SoleckiStageData H) : SoleckiStageData H := by
  let R := soleckiStageSuccessorConstruction H D.toCarrierData
  exact ⟨R.data.stage, R.data.sourceMap, R.data.sourceMap_to_ambient, R.source_dense⟩
open Order TopologicalSpace
open scoped Ordinal Cardinal

/-- Construct the carrier recursion. At limits, use the chosen cofinal sequence and its
Polish intersection, keeping density independent of carrier construction. -/
noncomputable def soleckiCarrierStage (H : PolishSubgroup G)
    (a : CountableOrdinal) : SoleckiStageCarrierData H :=
  ((@Ordinal.limitRecOn
    (fun α : Ordinal => α < ω₁ → SoleckiStageCarrierData H)
    a.val
    (fun _ => (soleckiStageZeroData H).toCarrierData)
    (fun β rec hβ =>
      soleckiStageSuccessorCarrierData H
        (rec ((lt_add_one β).trans hβ)))
    (fun l hlim ih hl =>
      let a : CountableOrdinal := ⟨l, hl⟩
      let s := SequenceGroups.chosenCofinalSystem
      have hne : l ≠ 0 := by
        intro hzero
        subst l
        exact (Ordinal.not_isSuccLimit_zero hlim).elim
      let childData : ℕ → SoleckiStageCarrierData H := fun n =>
        let hchild : (s.childLevel a n).val < l := by
          simpa only [a] using s.childLevel_lt a hne n
        ih (s.childLevel a n).val hchild (hchild.trans hl)
      let childStages : ℕ → PolishSubgroup G := fun n => (childData n).stage
      have hH : H.subgroup ≤ (PolishSubgroup.intersection childStages).subgroup := by
        rw [PolishSubgroup.intersection_subgroup]
        exact le_iInf fun n => (childData n).contains
      { stage := PolishSubgroup.intersection childStages
        sourceMap := PolishSubgroup.inclusion hH
        sourceMap_to_ambient := by
          ext x
          rfl })
    a.property))

/-- Zero-stage equation for the carrier recursion. -/
theorem soleckiCarrierStage_zero (H : PolishSubgroup G) :
    soleckiCarrierStage H
      (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal) =
        (soleckiStageZeroData H).toCarrierData := by
  simp [soleckiCarrierStage]

/-- Successor equation for the carrier recursion. -/
theorem soleckiCarrierStage_succ (H : PolishSubgroup G) (a : CountableOrdinal) :
    soleckiCarrierStage H (CountableOrdinal.succ a) =
      soleckiStageSuccessorCarrierData H (soleckiCarrierStage H a) := by
  simp [soleckiCarrierStage]

/-- At a nonzero limit, use the Polish intersection along the chosen cofinal sequence. -/
theorem soleckiCarrierStage_limit_stage (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    (soleckiCarrierStage H a).stage =
      PolishSubgroup.intersection
        (fun n => (soleckiCarrierStage H
          (SequenceGroups.chosenCofinalSystem.childLevel a n)).stage) := by
  simp [soleckiCarrierStage, ha]
/-- Exact bridge needed at successor and limit density steps: the image of the fixed
source homomorphism is the ambient H-slice of the current carrier. -/
theorem soleckiCarrierData_source_range (H : PolishSubgroup G)
    (D : SoleckiStageCarrierData H) :
    Set.range D.sourceMap = {y : D.stage.subgroup | (y : G) ∈ (H.subgroup : Set G)} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h := congrArg (fun f : H.subgroup →* G => f x) D.sourceMap_to_ambient
    change (D.sourceMap x : G) = (x : G) at h
    change (D.sourceMap x : G) ∈ H.subgroup
    rw [h]
    exact x.property
  · intro hy
    let x : H.subgroup := ⟨y, hy⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    have h := congrArg (fun f : H.subgroup →* G => f x) D.sourceMap_to_ambient
    change (D.sourceMap x : G) = (x : G) at h
    exact h
/-- The recursive stages are antitone in the ordinal. -/
theorem soleckiCarrierStage_antitone (H : PolishSubgroup G)
    (α β : CountableOrdinal) (hαβ : α.val ≤ β.val) :
    (soleckiCarrierStage H β).stage.subgroup ≤
      (soleckiCarrierStage H α).stage.subgroup := by
  rcases eq_or_lt_of_le hαβ with hEq | hlt
  · have hα : α = β := Subtype.ext hEq
    subst α
    exact le_rfl
  · exact
      ((@Ordinal.limitRecOn
        (fun o : Ordinal =>
          (ho : o < ω₁) → ∀ a : CountableOrdinal, a.val < o →
            (soleckiCarrierStage H ⟨o, ho⟩).stage.subgroup ≤
              (soleckiCarrierStage H a).stage.subgroup)
        β.val
        (fun _ a ha => (not_lt_of_ge bot_le ha).elim)
        (fun b ih hb a ha => by
          let prev : CountableOrdinal := ⟨b, (lt_add_one b).trans hb⟩
          let curr : CountableOrdinal := ⟨b + 1, hb⟩
          have hcurr : curr = CountableOrdinal.succ prev := by
            apply Subtype.ext
            simp [curr, prev]
          have hsucc :
              (soleckiCarrierStage H curr).stage.subgroup ≤
                (soleckiCarrierStage H prev).stage.subgroup := by
            rw [hcurr, soleckiCarrierStage_succ]
            exact soleckiStageSuccessorCarrierData_le H (soleckiCarrierStage H prev)
          have ha_le : a.val ≤ b := (lt_succ_iff).1 ha
          rcases eq_or_lt_of_le ha_le with heq | hlt
          · have haeq : a = prev := Subtype.ext heq
            subst a
            exact hsucc
          · exact hsucc.trans (ih ((lt_add_one b).trans hb) a hlt))
        (fun l hlim ih hl a ha => by
          let lim : CountableOrdinal := ⟨l, hl⟩
          let sys := SequenceGroups.chosenCofinalSystem
          have hl_ne_zero : l ≠ 0 := by
            intro hzero
            subst l
            exact (Ordinal.not_isSuccLimit_zero hlim).elim
          obtain ⟨n, hcof⟩ := sys.cofinal lim hlim a.val ha
          let child : CountableOrdinal := sys.childLevel lim n
          have hchild : child.val < l := by
            simpa [lim] using sys.childLevel_lt lim hl_ne_zero n
          have hchild_countable : child.val < ω₁ := hchild.trans hl
          have hchild_le_a :
              (soleckiCarrierStage H child).stage.subgroup ≤
                (soleckiCarrierStage H a).stage.subgroup := by
            rcases eq_or_lt_of_le hcof with heq | hlt
            · have haeq : a = child := Subtype.ext heq
              subst a
              exact le_rfl
            · exact ih child.val hchild hchild_countable a hlt
          have hlimit_le_child :
              (soleckiCarrierStage H lim).stage.subgroup ≤
                (soleckiCarrierStage H child).stage.subgroup := by
            rw [soleckiCarrierStage_limit_stage H lim hlim,
              PolishSubgroup.intersection_subgroup]
            exact iInf_le _ n
          exact hlimit_le_child.trans hchild_le_a)
        β.property)
        α hlt)
/-- The source remains dense in each recursive stage; at limits, directedness and the
ambient-slice intersection theorem transfer density. -/
theorem soleckiCarrierStage_sourceDense (H : PolishSubgroup G)
    (a : CountableOrdinal) :
    @Dense (soleckiCarrierStage H a).stage.subgroup
      (soleckiCarrierStage H a).stage.topology
      (Set.range (soleckiCarrierStage H a).sourceMap) := by
  exact
    ((@Ordinal.limitRecOn
      (fun o : Ordinal =>
        (ho : o < ω₁) →
          @Dense (soleckiCarrierStage H ⟨o, ho⟩).stage.subgroup
            (soleckiCarrierStage H ⟨o, ho⟩).stage.topology
            (Set.range (soleckiCarrierStage H ⟨o, ho⟩).sourceMap))
      a.val
      (fun hzero => by
        have hz : (⟨0, hzero⟩ : CountableOrdinal) =
            (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal) :=
          Subtype.ext rfl
        rw [hz, soleckiCarrierStage_zero]
        exact (soleckiStageZeroData H).source_dense)
      (fun β _ih hβ => by
        let prev : CountableOrdinal := ⟨β, (lt_add_one β).trans hβ⟩
        let curr : CountableOrdinal := ⟨β + 1, hβ⟩
        have hcurr : curr = CountableOrdinal.succ prev := by
          apply Subtype.ext
          simp [curr, prev]
        change @Dense (soleckiCarrierStage H curr).stage.subgroup
          (soleckiCarrierStage H curr).stage.topology
          (Set.range (soleckiCarrierStage H curr).sourceMap)
        rw [hcurr, soleckiCarrierStage_succ]
        exact soleckiStageSuccessorCarrierData_dense H
          (soleckiCarrierStage H prev))
      (fun l hlim ih hl => by
        let lim : CountableOrdinal := ⟨l, hl⟩
        let sys := SequenceGroups.chosenCofinalSystem
        let children : ℕ → PolishSubgroup G := fun n =>
          (soleckiCarrierStage H (sys.childLevel lim n)).stage
        have hne : l ≠ 0 := by
          intro hzero
          subst l
          exact (Ordinal.not_isSuccLimit_zero hlim).elim
        have hSub :
            (H.subgroup : Set G) ⊆
              ((PolishSubgroup.intersection children).subgroup : Set G) := by
          intro x hx
          change x ∈ (PolishSubgroup.intersection children).subgroup
          rw [PolishSubgroup.intersection_subgroup]
          change x ∈ (⨅ n, (children n).subgroup)
          rw [Subgroup.mem_iInf]
          intro n
          exact (soleckiCarrierStage H (sys.childLevel lim n)).contains hx
        have hdir : ∀ i j, ∃ k,
            (children k).subgroup ≤ (children i).subgroup ∧
            (children k).subgroup ≤ (children j).subgroup := by
          intro i j
          let k : ℕ := max i j
          refine ⟨k, ?_, ?_⟩
          · have hlevel :
                (sys.childLevel lim i).val ≤ (sys.childLevel lim k).val :=
              (sys.increasing lim hlim).monotone (Nat.le_max_left i j)
            exact soleckiCarrierStage_antitone H (sys.childLevel lim i)
              (sys.childLevel lim k) hlevel
          · have hlevel :
                (sys.childLevel lim j).val ≤ (sys.childLevel lim k).val :=
              (sys.increasing lim hlim).monotone (Nat.le_max_right i j)
            exact soleckiCarrierStage_antitone H (sys.childLevel lim j)
              (sys.childLevel lim k) hlevel
        have hA : ∀ n, @Dense (children n).subgroup (children n).topology
            {x | (x : G) ∈ (H.subgroup : Set G)} := by
          intro n
          let child : CountableOrdinal := sys.childLevel lim n
          have hchild : child.val < l := by
            simpa [lim] using sys.childLevel_lt lim hne n
          have hchildCountable : child.val < ω₁ := hchild.trans hl
          have hchildDense :
              @Dense (soleckiCarrierStage H child).stage.subgroup
                (soleckiCarrierStage H child).stage.topology
                (Set.range (soleckiCarrierStage H child).sourceMap) := by
            simpa [child] using ih child.val hchild hchildCountable
          have hsliceDense :
              @Dense (soleckiCarrierStage H child).stage.subgroup
                (soleckiCarrierStage H child).stage.topology
                {x | (x : G) ∈ (H.subgroup : Set G)} := by
            rw [← soleckiCarrierData_source_range H
              (soleckiCarrierStage H child)]
            exact hchildDense
          simpa [children, child] using hsliceDense
        change @Dense (soleckiCarrierStage H lim).stage.subgroup
          (soleckiCarrierStage H lim).stage.topology
          (Set.range (soleckiCarrierStage H lim).sourceMap)
        rw [soleckiCarrierData_source_range H (soleckiCarrierStage H lim)]
        rw [soleckiCarrierStage_limit_stage H lim hlim]
        exact PolishSubgroup.dense_ambient_intersection_of_directed children
          hdir (H.subgroup : Set G) hSub hA)
      a.property))

/-- The chosen countable cofinal coordinates have the topology of their actual Polish
intersection, transported to any equal carrier S by the explicit carrier equality. -/
theorem soleckiIntersectionTopology_transport (S : PolishSubgroup G)
    (J : ℕ → PolishSubgroup G) (hS : S = PolishSubgroup.intersection J)
    (hsub : ∀ n, S.subgroup ≤ (J n).subgroup) :
    S.topology =
      ⨅ n, TopologicalSpace.induced
        (PolishSubgroup.inclusion (hsub n)) (J n).topology := by
  cases hS
  simpa [PolishSubgroup.intersectionProjection] using
    (PolishSubgroup.intersection_topology J)

/-- The all-predecessor projective topology used in the limit-stage comparison. -/
noncomputable def soleckiAllPredecessorTopology (H : PolishSubgroup G)
    (a : CountableOrdinal) :
    TopologicalSpace (soleckiCarrierStage H a).stage.subgroup :=
  ⨅ b : {β : CountableOrdinal // β.val < a.val},
    TopologicalSpace.induced
      (PolishSubgroup.inclusion
        (soleckiCarrierStage_antitone H b.val a (le_of_lt b.property)))
      (soleckiCarrierStage H b.val).stage.topology

/-- Compare the cofinal-coordinate topology with the full predecessor infimum. The
limit topology is transported by an explicit variable-carrier equality, so every
coordinate inclusion has the fixed recursive-stage domain. -/
theorem soleckiCarrierStage_limit_topology (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    (soleckiCarrierStage H a).stage.topology = soleckiAllPredecessorTopology H a := by
  let sys := SequenceGroups.chosenCofinalSystem
  let J : ℕ → PolishSubgroup G := fun n =>
    (soleckiCarrierStage H (sys.childLevel a n)).stage
  have hne : a.val ≠ 0 := by
    intro hzero
    exact (Ordinal.not_isSuccLimit_zero (hzero ▸ ha)).elim
  have hstage := soleckiCarrierStage_limit_stage H a ha
  have hDn : ∀ n, (soleckiCarrierStage H a).stage.subgroup ≤ (J n).subgroup := by
    intro n
    rw [hstage, PolishSubgroup.intersection_subgroup]
    exact iInf_le _ n
  have hcofinal := soleckiIntersectionTopology_transport
    (soleckiCarrierStage H a).stage J hstage hDn
  rw [hcofinal]
  unfold soleckiAllPredecessorTopology
  apply le_antisymm
  · apply le_iInf
    intro b
    obtain ⟨n, hbn⟩ := sys.cofinal a ha b.val.val b.property
    let child : CountableOrdinal := sys.childLevel a n
    have hchildBelow :
        (J n).subgroup ≤ (soleckiCarrierStage H b.val).stage.subgroup :=
      soleckiCarrierStage_antitone H b.val child hbn
    have hDb :
        (soleckiCarrierStage H a).stage.subgroup ≤
          (soleckiCarrierStage H b.val).stage.subgroup :=
      (hDn n).trans hchildBelow
    have hfactor :
        (PolishSubgroup.inclusion hDb :
          (soleckiCarrierStage H a).stage.subgroup →
            (soleckiCarrierStage H b.val).stage.subgroup) =
          (PolishSubgroup.inclusion hchildBelow ∘
            PolishSubgroup.inclusion (hDn n)) := by
      funext x
      apply Subtype.ext
      rfl
    have hcontinuous :
        @Continuous (J n).subgroup
          (soleckiCarrierStage H b.val).stage.subgroup
          (J n).topology (soleckiCarrierStage H b.val).stage.topology
          (PolishSubgroup.inclusion hchildBelow) :=
      PolishSubgroup.continuous_subgroup_inclusion hchildBelow
    have hcoordinate_refinement :
        TopologicalSpace.induced (PolishSubgroup.inclusion (hDn n))
          (J n).topology ≤
        TopologicalSpace.induced (PolishSubgroup.inclusion hDb)
          (soleckiCarrierStage H b.val).stage.topology := by
      calc
        TopologicalSpace.induced (PolishSubgroup.inclusion (hDn n))
            (J n).topology ≤
          TopologicalSpace.induced (PolishSubgroup.inclusion (hDn n))
            (TopologicalSpace.induced (PolishSubgroup.inclusion hchildBelow)
              (soleckiCarrierStage H b.val).stage.topology) :=
          induced_mono hcontinuous.le_induced
        _ = TopologicalSpace.induced (PolishSubgroup.inclusion hDb)
            (soleckiCarrierStage H b.val).stage.topology := by
          rw [induced_compose, ← hfactor]
    have hsame :
        (PolishSubgroup.inclusion hDb :
          (soleckiCarrierStage H a).stage.subgroup →
            (soleckiCarrierStage H b.val).stage.subgroup) =
          (PolishSubgroup.inclusion
            (soleckiCarrierStage_antitone H b.val a (le_of_lt b.property)) :
              (soleckiCarrierStage H a).stage.subgroup →
                (soleckiCarrierStage H b.val).stage.subgroup) := by
      funext x
      apply Subtype.ext
      rfl
    calc
      (⨅ m, TopologicalSpace.induced
          (PolishSubgroup.inclusion (hDn m)) (J m).topology) ≤
        TopologicalSpace.induced (PolishSubgroup.inclusion hDb)
          (soleckiCarrierStage H b.val).stage.topology :=
        (iInf_le _ n).trans hcoordinate_refinement
      _ = TopologicalSpace.induced
          (PolishSubgroup.inclusion
            (soleckiCarrierStage_antitone H b.val a (le_of_lt b.property)))
          (soleckiCarrierStage H b.val).stage.topology := by
        rw [hsame]
  · apply le_iInf
    intro n
    let child : CountableOrdinal := sys.childLevel a n
    have hchildlt : child.val < a.val := sys.childLevel_lt a hne n
    have hfull :
        (soleckiCarrierStage H a).stage.subgroup ≤ (J n).subgroup :=
      soleckiCarrierStage_antitone H child a (le_of_lt hchildlt)
    have hsame :
        (PolishSubgroup.inclusion
          (soleckiCarrierStage_antitone H child a (le_of_lt hchildlt)) :
            (soleckiCarrierStage H a).stage.subgroup → (J n).subgroup) =
          (PolishSubgroup.inclusion (hDn n) :
            (soleckiCarrierStage H a).stage.subgroup → (J n).subgroup) := by
      funext x
      apply Subtype.ext
      rfl
    rw [← hsame]
    exact iInf_le
      (fun b : {β : CountableOrdinal // β.val < a.val} =>
        TopologicalSpace.induced
          (PolishSubgroup.inclusion
            (soleckiCarrierStage_antitone H b.val a (le_of_lt b.property)))
          (soleckiCarrierStage H b.val).stage.topology)
      ⟨child, hchildlt⟩
/-- Package the recursively constructed carrier, source map, and density proof. -/
noncomputable def soleckiStageData (H : PolishSubgroup G) (a : CountableOrdinal) :
    SoleckiStageData H := by
  let D := soleckiCarrierStage H a
  exact ⟨D.stage, D.sourceMap, D.sourceMap_to_ambient,
    soleckiCarrierStage_sourceDense H a⟩

/-- The Polish subgroup at ordinal a in the transfinite Solecki recursion. -/
noncomputable def soleckiStage (H : PolishSubgroup G) (a : CountableOrdinal) : PolishSubgroup G :=
  (soleckiCarrierStage H a).stage

@[simp] theorem soleckiStageData_stage (H : PolishSubgroup G) (a : CountableOrdinal) :
    (soleckiStageData H a).stage = soleckiStage H a := rfl

theorem soleckiStage_zero (H : PolishSubgroup G) :
    soleckiStage H
      (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal) =
        soleckiStageZero H := by
  change (soleckiCarrierStage H
    (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal)).stage =
      soleckiStageZero H
  rw [soleckiCarrierStage_zero]
  rfl

@[simp] theorem soleckiStage_zero_subgroup (H : PolishSubgroup G) :
    (soleckiStage H
      (⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩ : CountableOrdinal)).subgroup =
      H.subgroup.topologicalClosure := by
  rw [soleckiStage_zero, soleckiStageZero_subgroup]

theorem soleckiStage_succ (H : PolishSubgroup G) (a : CountableOrdinal) :
    soleckiStage H (CountableOrdinal.succ a) =
      (soleckiStageSuccessorCarrierData H (soleckiCarrierStage H a)).stage := by
  change (soleckiCarrierStage H (CountableOrdinal.succ a)).stage =
    (soleckiStageSuccessorCarrierData H (soleckiCarrierStage H a)).stage
  rw [soleckiCarrierStage_succ]

theorem soleckiStage_limit_stage (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    soleckiStage H a =
      PolishSubgroup.intersection
        (fun n => soleckiStage H
          (SequenceGroups.chosenCofinalSystem.childLevel a n)) := by
  simpa only [soleckiStage] using soleckiCarrierStage_limit_stage H a ha

theorem soleckiStage_contains (H : PolishSubgroup G) (a : CountableOrdinal) :
    H.subgroup ≤ (soleckiStage H a).subgroup := by
  change H.subgroup ≤ (soleckiCarrierStage H a).stage.subgroup
  exact (soleckiCarrierStage H a).contains

theorem soleckiStage_antitone (H : PolishSubgroup G)
    (α β : CountableOrdinal) (hαβ : α.val ≤ β.val) :
    (soleckiStage H β).subgroup ≤ (soleckiStage H α).subgroup := by
  change (soleckiCarrierStage H β).stage.subgroup ≤
    (soleckiCarrierStage H α).stage.subgroup
  exact soleckiCarrierStage_antitone H α β hαβ

theorem soleckiStage_sourceDense (H : PolishSubgroup G) (a : CountableOrdinal) :
    @Dense (soleckiStage H a).subgroup (soleckiStage H a).topology
      (Set.range (soleckiCarrierStage H a).sourceMap) := by
  change @Dense (soleckiCarrierStage H a).stage.subgroup
    (soleckiCarrierStage H a).stage.topology
    (Set.range (soleckiCarrierStage H a).sourceMap)
  exact soleckiCarrierStage_sourceDense H a

theorem soleckiStage_limit_topology (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    (soleckiStage H a).topology = soleckiAllPredecessorTopology H a := by
  change (soleckiCarrierStage H a).stage.topology = soleckiAllPredecessorTopology H a
  exact soleckiCarrierStage_limit_topology H a ha

set_option pp.explicit true in
#check soleckiStage
#print axioms soleckiStage
#print axioms soleckiStage_zero
#print axioms soleckiStage_succ
#print axioms soleckiStage_limit_stage
#print axioms soleckiStage_antitone
#print axioms soleckiStage_sourceDense
#print axioms soleckiStage_limit_topology

set_option pp.explicit true in
#check soleckiFirstPolishSubgroup
set_option pp.explicit true in
#check soleckiFirstPolishSubgroup_dense
set_option pp.explicit true in
#check soleckiFirstPolishSubgroup_hasBasis
#print axioms soleckiFirstPolishSubgroup
#print axioms soleckiFirstPolishSubgroup_carrier
#print axioms soleckiFirstPolishSubgroup_spec
#print axioms soleckiFirstPolishSubgroup_isPi3
#print axioms soleckiFirstPolishSubgroup_contains
#print axioms soleckiFirstPolishSubgroup_dense
#print axioms soleckiFirstPolishSubgroup_absorption
#print axioms soleckiFirstPolishSubgroup_borel
#print axioms soleckiFirstPolishSubgroup_continuous
#print axioms soleckiFirstPolishSubgroup_continuous_original
#print axioms soleckiFirstPolishSubgroup_hasBasis
#print axioms soleckiFirstPolishSubgroup_unique


/-! Lemma 4.1 (non-Archimedeanness of the first Solecki stage).
The identity-neighborhood basis is obtained by restricting Solecki's full
translated-closure basis to open subgroups of H. The proof follows the frozen
argument: non-Archimedeanness refines a neighborhood by an open subgroup, and
the closure-intersection subgroups are open because they contain an identity
neighborhood. -/

/-- The ambient closure of an open subgroup of H, pulled back to the actual first-stage
subgroup. Its carrier is the identity basis set in Solecki's translated-closure API. -/
noncomputable def soleckiOpenClosurePullback (H : PolishSubgroup G)
    (W : @OpenSubgroup H.subgroup inferInstance H.topology) :
    Subgroup (soleckiFirstPolishSubgroup H).subgroup := by
  letI : TopologicalSpace H.subgroup := H.topology
  exact ((W.toSubgroup.map H.subgroup.subtype).topologicalClosure).comap
    (soleckiFirstPolishSubgroup H).subgroup.subtype

theorem soleckiOpenClosurePullback_carrier (H : PolishSubgroup G)
    (W : @OpenSubgroup H.subgroup inferInstance H.topology) :
    (soleckiOpenClosurePullback H W : Set (soleckiFirstPolishSubgroup H).subgroup) =
      {y : (soleckiFirstPolishSubgroup H).subgroup |
        (y : G) ∈ Solecki.translatedAmbientClosure H (W : Set H.subgroup) 1} := by
  let instHTopology : TopologicalSpace H.subgroup := H.topology
  ext y
  change (y : G) ∈
      ((W.toSubgroup.map H.subgroup.subtype).topologicalClosure : Set G) ↔
    (y : G) ∈ Solecki.translatedAmbientClosure H (W : Set H.subgroup) 1
  rw [Subgroup.topologicalClosure_coe]
  simp only [Subgroup.coe_map, OpenSubgroup.coe_toSubgroup,
    Solecki.translatedAmbientClosure, mul_one]
  have himage :
      H.subgroup.subtype '' (W : Set H.subgroup) =
        (fun a : H.subgroup => (a : G)) '' (W : Set H.subgroup) := by
    ext z
    simp
  rw [himage]

/-- The identity-neighborhood basis of the first stage can be indexed by open
subgroups of H, as in Lemma 4.1. -/
theorem soleckiFirstPolishSubgroup_openSubgroup_basis (H : PolishSubgroup G)
    (hH : @NonarchimedeanGroup H.subgroup _ H.topology) :
    let K := soleckiFirstPolishSubgroup H
    (@nhds K.subgroup K.topology (1 : K.subgroup)).HasBasis
      (fun _ : @OpenSubgroup H.subgroup inferInstance H.topology => True)
      (fun W : @OpenSubgroup H.subgroup inferInstance H.topology =>
        {y : K.subgroup | (y : G) ∈
          Solecki.translatedAmbientClosure H (W : Set H.subgroup) 1}) := by
  let K := soleckiFirstPolishSubgroup H
  let instHTopology : TopologicalSpace H.subgroup := H.topology
  let instHNonarchimedean : NonarchimedeanGroup H.subgroup := hH
  have hBasis := soleckiFirstPolishSubgroup_hasBasis H (1 : K.subgroup)
  refine hBasis.to_hasBasis' ?_ ?_
  · intro U hU
    obtain ⟨W, hWU⟩ := NonarchimedeanGroup.is_nonarchimedean U
      (hU.1.mem_nhds hU.2)
    refine ⟨W, trivial, ?_⟩
    intro y hy
    change (y : G) ∈
      closure ((fun z : H.subgroup ↦ (z : G) * (1 : G)) '' (W : Set H.subgroup)) at hy
    change (y : G) ∈
      closure ((fun z : H.subgroup ↦ (z : G) * (1 : G)) '' U)
    exact closure_mono (Set.image_mono hWU) hy
  · intro W _
    exact hBasis.mem_of_mem ⟨W.isOpen, W.one_mem⟩

/-- The first Solecki stage is non-Archimedean. Each subgroup witnessing the
open-subgroup basis above is open because it is a subgroup neighborhood of 1. -/
theorem nonarchimedean_soleckiFirstPolishSubgroup (H : PolishSubgroup G)
    (hH : @NonarchimedeanGroup H.subgroup _ H.topology) :
    @NonarchimedeanGroup (soleckiFirstPolishSubgroup H).subgroup _
      (soleckiFirstPolishSubgroup H).topology := by
  let K := soleckiFirstPolishSubgroup H
  let instKTopology : TopologicalSpace K.subgroup := K.topology
  let instKGroupTopology : IsTopologicalGroup K.subgroup := K.topologicalGroup
  have hBasis := soleckiFirstPolishSubgroup_openSubgroup_basis H hH
  refine { toIsTopologicalGroup := K.topologicalGroup, is_nonarchimedean := ?_ }
  intro U hU
  obtain ⟨W, _, hWU⟩ := hBasis.mem_iff.1 hU
  let C := soleckiOpenClosurePullback H W
  have hC : (C : Set K.subgroup) ∈ @nhds K.subgroup K.topology (1 : K.subgroup) := by
    rw [soleckiOpenClosurePullback_carrier]
    exact hBasis.mem_of_mem trivial
  have hCopen : IsOpen (C : Set K.subgroup) :=
    Subgroup.isOpen_of_mem_nhds C hC
  refine ⟨{C with isOpen' := hCopen}, ?_⟩
  change (C : Set K.subgroup) ⊆ U
  rw [soleckiOpenClosurePullback_carrier]
  exact hWU

/-- The conjunction of the basis and non-Archimedean conclusions in frozen Lemma 4.1. -/
theorem lemma_non_archimedean_solecki (H : PolishSubgroup G)
    (hH : @NonarchimedeanGroup H.subgroup _ H.topology) :
    let K := soleckiFirstPolishSubgroup H
    (@nhds K.subgroup K.topology (1 : K.subgroup)).HasBasis
        (fun _ : @OpenSubgroup H.subgroup inferInstance H.topology => True)
        (fun W : @OpenSubgroup H.subgroup inferInstance H.topology =>
          {y : K.subgroup | (y : G) ∈
            Solecki.translatedAmbientClosure H (W : Set H.subgroup) 1}) ∧
      @NonarchimedeanGroup K.subgroup _ K.topology := by
  dsimp
  exact ⟨soleckiFirstPolishSubgroup_openSubgroup_basis H hH,
    nonarchimedean_soleckiFirstPolishSubgroup H hH⟩

#print axioms soleckiFirstPolishSubgroup_openSubgroup_basis
#print axioms nonarchimedean_soleckiFirstPolishSubgroup
#print axioms lemma_non_archimedean_solecki
end Papers.ComplexityPolishSubgroups20261115
