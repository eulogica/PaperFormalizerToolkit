module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiFirstStageTrace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorVaught

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The ambient trace property for intrinsic open sets of an actual countable stage. -/
def SoleckiStageOpenTrace (H : PolishSubgroup G) (a : CountableOrdinal) : Prop :=
  let T := soleckiStage H a
  @BorelHierarchy.OpenHasTrace T.subgroup G T.topology inferInstance T.subgroup.subtype (1 + a.val)

/-- The relative Pi₃ and intrinsic open Fσ trace properties for the actual recursive step. -/
theorem soleckiStage_succ_relative_ranks (H : PolishSubgroup G) (a : CountableOrdinal) :
    let T := soleckiStage H a
    let S := soleckiStage H (CountableOrdinal.succ a)
    letI : TopologicalSpace T.subgroup := T.topology
    letI : TopologicalSpace S.subgroup := S.topology
    let hST := soleckiStage_antitone H a (CountableOrdinal.succ a) (lt_add_one a.val).le
    BorelHierarchy.IsPi T.subgroup 3 (T.subgroup.subtype ⁻¹' (S.subgroup : Set G)) ∧
      BorelHierarchy.OpenHasTrace (PolishSubgroup.inclusion hST : S.subgroup → T.subgroup) 2 := by
  obtain ⟨Hprev, _, e, _, he⟩ := soleckiSuccessorRangeHomeomorphs H a
  exact soleckiFirst_relative_ranks_of_range_homeomorph (soleckiStage H a)
    (soleckiStage H (CountableOrdinal.succ a)) Hprev
    (soleckiStage_antitone H a (CountableOrdinal.succ a) (lt_add_one a.val).le) e he

/-- The ambient successor estimates follow from the preceding open trace and multiplicative
carrier bounds, using the relative first-stage Pi₃ and Fσ facts. -/
theorem soleckiStage_succ_ambient_bounds (H : PolishSubgroup G) (a : CountableOrdinal)
    (hOpen : SoleckiStageOpenTrace H a)
    (hOld : BorelHierarchy.IsPi G (1 + a.val + 1) ((soleckiStage H a).subgroup : Set G)) :
    SoleckiStageOpenTrace H (CountableOrdinal.succ a) ∧
      BorelHierarchy.IsPi G (1 + (CountableOrdinal.succ a).val + 1)
        ((soleckiStage H (CountableOrdinal.succ a)).subgroup : Set G) := by
  let T := soleckiStage H a
  let S := soleckiStage H (CountableOrdinal.succ a)
  let : TopologicalSpace T.subgroup := T.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : PolishSpace T.subgroup := T.polish
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  let hST : S.subgroup ≤ T.subgroup :=
    soleckiStage_antitone H a (CountableOrdinal.succ a) (lt_add_one a.val).le
  have hr : 0 < (1 + a.val : Ordinal.{0}) := zero_lt_one.trans_le le_self_add
  have hr' := hr.trans (lt_add_one (1 + a.val))
  obtain ⟨hRel, hTrace⟩ := soleckiStage_succ_relative_ranks H a
  constructor
  · have hComp := BorelHierarchy.OpenHasTrace.comp_sigma_two hr hTrace hOpen
    have hf : ((T.subgroup.subtype : T.subgroup → G) ∘ PolishSubgroup.inclusion hST) =
        (S.subgroup.subtype : S.subgroup → G) := rfl
    change BorelHierarchy.OpenHasTrace (S.subgroup.subtype : S.subgroup → G)
      (1 + (CountableOrdinal.succ a).val)
    rw [← hf]
    simpa only [CountableOrdinal.succ_val, add_assoc] using hComp
  · have h23 : (2 : Ordinal.{0}) + 1 = 3 := by norm_num
    have hRel' : BorelHierarchy.IsPi T.subgroup ((2 : Ordinal.{0}) + 1)
        (T.subgroup.subtype ⁻¹' (S.subgroup : Set G)) := h23.symm ▸ hRel
    obtain ⟨A, hA, hAeq⟩ := BorelHierarchy.exists_isPi_preimage_of_isPi_three hr hOpen hRel'
    have hCarrier : (S.subgroup : Set G) = (T.subgroup : Set G) ∩ A := by
      ext x
      constructor
      · intro hx
        have hxT : x ∈ T.subgroup := hST hx
        refine ⟨hxT, ?_⟩
        have h : (⟨x, hxT⟩ : T.subgroup) ∈ T.subgroup.subtype ⁻¹' (S.subgroup : Set G) := hx
        rw [← hAeq] at h
        exact h
      · rintro ⟨hxT, hxA⟩
        have h : (⟨x, hxT⟩ : T.subgroup) ∈ T.subgroup.subtype ⁻¹' A := hxA
        rw [hAeq] at h
        exact h
    have hUp := BorelHierarchy.IsPi.inter_at_successor hr'
      (hOld.mono hr' (lt_add_one _).le) hA
    change BorelHierarchy.IsPi G (1 + (CountableOrdinal.succ a).val + 1) (S.subgroup : Set G)
    rw [hCarrier]
    simpa only [CountableOrdinal.succ_val, add_assoc] using hUp

end Papers.ComplexityPolishSubgroups20261115
