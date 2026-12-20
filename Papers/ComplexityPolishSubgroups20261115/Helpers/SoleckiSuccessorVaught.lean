module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRangeHomeomorph
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiVaughtTransport
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiMinimalityFromBounds

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The exact successor is the first-stage range in the preceding group. Both range
homeomorphisms preserve the elements of the fixed ambient group. -/
theorem soleckiSuccessorRangeHomeomorphs (H : PolishSubgroup G) (a : CountableOrdinal) :
    let T := soleckiStage H a
    let S := soleckiStage H (CountableOrdinal.succ a)
    letI : TopologicalSpace T.subgroup := T.topology
    letI : IsTopologicalGroup T.subgroup := T.topologicalGroup
    letI : PolishSpace T.subgroup := T.polish
    ∃ Hprev : PolishSubgroup T.subgroup,
      let K := soleckiFirstPolishSubgroup Hprev
      ∃ (q : @Homeomorph Hprev.subgroup H.subgroup Hprev.topology H.topology)
        (e : @Homeomorph K.subgroup S.subgroup K.topology S.topology),
        (∀ x : Hprev.subgroup, (q x : G) = ((x : T.subgroup) : G)) ∧
        (∀ x : K.subgroup, (e x : G) = ((x : T.subgroup) : G)) := by
  let D := soleckiCarrierStage H a
  let T := D.stage
  let : TopologicalSpace H.subgroup := H.topology
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : PolishSpace H.subgroup := H.polish
  let : TopologicalSpace T.subgroup := T.topology
  let : IsTopologicalGroup T.subgroup := T.topologicalGroup
  let : PolishSpace T.subgroup := T.polish
  have hOriginal (x : H.subgroup) : (D.sourceMap x : G) = (x : G) :=
    congrArg (fun f : H.subgroup →* G ↦ f x) D.sourceMap_to_ambient
  have hfEq : D.sourceMap = PolishSubgroup.inclusion D.contains := by
    ext x
    exact hOriginal x
  have hf : Continuous D.sourceMap := by
    rw [hfEq]
    exact PolishSubgroup.continuous_subgroup_inclusion D.contains
  have hi : Function.Injective D.sourceMap := by
    intro x y hxy
    apply Subtype.ext
    exact (hOriginal x).symm.trans
      ((congrArg (fun z : T.subgroup ↦ (z : G)) hxy).trans (hOriginal y))
  let Hprev : PolishSubgroup T.subgroup := PolishSubgroup.ofContinuousInjectiveHom D.sourceMap hf hi
  let K := soleckiFirstPolishSubgroup Hprev
  let : TopologicalSpace K.subgroup := K.topology
  let : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let : PolishSpace K.subgroup := K.polish
  let g : K.subgroup →* G := T.subgroup.subtype.comp K.subgroup.subtype
  have hg : Continuous g := T.continuous_inclusion.comp K.continuous_inclusion
  have hgi : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  let S : PolishSubgroup G := PolishSubgroup.ofContinuousInjectiveHom g hg hgi
  have hS : soleckiStage H (CountableOrdinal.succ a) = S := by
    rw [soleckiStage_succ]
    rfl
  let : TopologicalSpace Hprev.subgroup := Hprev.topology
  let : TopologicalSpace S.subgroup := S.topology
  let q := (PolishSubgroup.rangeHomeomorph D.sourceMap hf hi).symm
  let e := PolishSubgroup.rangeHomeomorph g hg hgi
  have hq (x : Hprev.subgroup) : (q x : G) = ((x : T.subgroup) : G) := by
    have hMap : D.sourceMap (q x) = (x : T.subgroup) := by
      rw [← PolishSubgroup.coe_rangeHomeomorph_apply D.sourceMap hf hi (q x)]
      exact congrArg Subtype.val ((PolishSubgroup.rangeHomeomorph D.sourceMap hf hi).apply_symm_apply x)
    exact (hOriginal (q x)).symm.trans (congrArg Subtype.val hMap)
  have he (x : K.subgroup) : (e x : G) = ((x : T.subgroup) : G) :=
    PolishSubgroup.coe_rangeHomeomorph_apply g hg hgi x
  rw [hS]
  exact ⟨Hprev, q, e, hq, he⟩

/-- The exact successor of the implemented tower has the intrinsic closed-set Vaught
transfer of the first-stage construction in its predecessor. -/
theorem soleckiSuccessorVaughtClosed (H : PolishSubgroup G) (a : CountableOrdinal) :
    SoleckiSuccessorVaughtClosed H a := by
  obtain ⟨Hprev, q, e, hq, he⟩ := soleckiSuccessorRangeHomeomorphs H a
  unfold SoleckiSuccessorVaughtClosed
  dsimp only
  intro U A hU hA
  exact soleckiFirst_isOpen_delta_of_range_homeomorphs H (soleckiStage H a)
    (soleckiStage H (CountableOrdinal.succ a)) Hprev U A q e hq he hU hA

/-- The degree-zero Vaught openness bound for all actual countable stages. -/
theorem soleckiStage_vaughtOpen (H : PolishSubgroup G) (a : CountableOrdinal) :
    SoleckiStageVaughtOpen H a :=
  soleckiStageVaughtOpen_of_successorClosed H (soleckiSuccessorVaughtClosed H) a

/-- For the implemented tower there is an actual first countable stage equal to the source. -/
theorem exists_isLeast_soleckiStage_eq_source (H : PolishSubgroup G) :
    ∃ a : CountableOrdinal, IsLeast {b | soleckiStage H b = H} a :=
  exists_isLeast_soleckiStage_eq_source_of_vaughtOpen H (soleckiStage_vaughtOpen H)

/-- The actual stage is contained in every subgroup competitor of the specified ambient
multiplicative complexity. The stage's own ambient membership is a separate bound. -/
theorem soleckiStage_le_of_isPi (H : PolishSubgroup G) (a : CountableOrdinal)
    (L : Subgroup G) (hHL : H.subgroup ≤ L)
    (hL : BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)) : (soleckiStage H a).subgroup ≤ L :=
  soleckiStage_le_of_vaughtOpen H a (soleckiStage_vaughtOpen H a) L hHL hL

end Papers.ComplexityPolishSubgroups20261115
