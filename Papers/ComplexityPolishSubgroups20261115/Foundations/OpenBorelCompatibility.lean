module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup

/-!
# The one-direction open-Borel definition and full Borel compatibility

The measurable space inherited by a Borel subset of a Polish space is standard Borel.
An injective measurable identity from it to the intrinsic Polish Borel space is a measurable
embedding by mathlib's proved Lusin–Souslin theorem. This proves the missing reverse inclusion
of Borel structures; it is not an extra compatibility assumption or literature axiom.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Function MeasureTheory

/-- On a standard Borel measurable space, any Polish topology whose open sets are measurable
generates exactly the original measurable structure. -/
theorem borel_eq_of_polish_opens_measurable {X : Type*} (m : MeasurableSpace X)
    (sm : @StandardBorelSpace X m) (t : TopologicalSpace X) (hp : @PolishSpace X t)
    (hopen : ∀ U : Set X, @IsOpen X t U → @MeasurableSet X m U) : @borel X t = m := by
  let : TopologicalSpace X := t
  let : PolishSpace X := hp
  let : MeasurableSpace X := @borel X t
  let : BorelSpace X := ⟨rfl⟩
  let : @StandardBorelSpace X m := sm
  have hm : @Measurable X X m (@borel X t) id := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
    exact MeasurableSpace.generateFrom_le hopen
  have he : @MeasurableEmbedding X X m (@borel X t) id :=
    @Measurable.measurableEmbedding X X (@borel X t) id inferInstance m sm hm
      Function.injective_id
  simpa only [MeasurableSpace.comap_id] using (@MeasurableEmbedding.comap_eq X X m (@borel X t) id he)

namespace PolishSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The intrinsic open sets of the implemented compatible topology are Borel in the ambient
group, as required by the formulation at the start of Section2. -/
theorem open_image_borel (H : PolishSubgroup G) (U : Set H.subgroup)
    (hU : @IsOpen H.subgroup H.topology U) :
    @MeasurableSet G (borel G) ((fun x : H.subgroup ↦ (x : G)) '' U) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : TopologicalSpace H.subgroup := H.topology
  let : MeasurableSpace H.subgroup := @borel H.subgroup H.topology
  let : BorelSpace H.subgroup := ⟨rfl⟩
  have hu : @MeasurableSet H.subgroup (@borel H.subgroup H.topology) U :=
    hU.measurableSet
  rw [H.borel_eq] at hu
  exact (MeasurableEmbedding.subtype_coe H.borel_carrier).measurableSet_image.2 hu

omit [IsTopologicalGroup G] in
/-- A Borel subgroup with a Polish group topology whose open subsets are ambient Borel
has exactly the Borel compatibility used by the Introduction and by PolishSubgroup. -/
theorem borel_eq_of_open_image_borel (S : Subgroup G)
    (hS : @MeasurableSet G (borel G) (S : Set G))
    (t : TopologicalSpace S) (hp : @PolishSpace S t)
    (hopen : ∀ U : Set S, @IsOpen S t U →
      @MeasurableSet G (borel G) ((fun x : S ↦ (x : G)) '' U)) :
    @borel S t = MeasurableSpace.comap (fun x : S ↦ (x : G)) (borel G) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let m : MeasurableSpace S :=
    MeasurableSpace.comap (fun x : S ↦ (x : G)) (borel G)
  have sm : @StandardBorelSpace S m := hS.standardBorel
  apply borel_eq_of_polish_opens_measurable m sm t hp
  intro U hU
  have hc : @Measurable S G m (borel G) (fun x ↦ (x : G)) :=
    measurable_iff_comap_le.2 le_rfl
  simpa only [preimage_image_eq U Subtype.val_injective] using (hopen U hU).preimage hc

/-- The Section2 one-direction formulation constructs the same actual subgroup data. -/
noncomputable def ofOpenImageBorel (S : Subgroup G)
    (hS : @MeasurableSet G (borel G) (S : Set G))
    (t : TopologicalSpace S) (hp : @PolishSpace S t)
    (hg : @IsTopologicalGroup S t S.toGroup)
    (hopen : ∀ U : Set S, @IsOpen S t U →
      @MeasurableSet G (borel G) ((fun x : S ↦ (x : G)) '' U)) : PolishSubgroup G where
  subgroup := S
  topology := t
  polish := hp
  topologicalGroup := hg
  borel_carrier := hS
  borel_eq := borel_eq_of_open_image_borel S hS t hp hopen

end PolishSubgroup

#print axioms borel_eq_of_polish_opens_measurable
#print axioms PolishSubgroup.open_image_borel
#print axioms PolishSubgroup.borel_eq_of_open_image_borel
#print axioms PolishSubgroup.ofOpenImageBorel

end Papers.ComplexityPolishSubgroups20261115
