module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRankExistence
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStabilization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The degree-zero Vaught openness assertion at the actual stage for the original left action. -/
def SoleckiStageVaughtOpen (H : PolishSubgroup G) (a : CountableOrdinal) : Prop :=
  let S := soleckiStage H a
  letI : TopologicalSpace H.subgroup := H.topology
  letI : TopologicalSpace S.subgroup := S.topology
  letI : MulAction H.subgroup G := H.intrinsicLeftAction
  ∀ (U : Set H.subgroup) (A : Set G), IsOpen U → BorelHierarchy.IsSigma G (1 + a.val) A →
    IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)

/-- The local relative Pi₂ argument makes the stage a lower bound for every ambient
Pi-class subgroup competitor once Vaught openness has been proved. -/
theorem soleckiStage_le_of_vaughtOpen (H : PolishSubgroup G) (a : CountableOrdinal)
    (hOpen : SoleckiStageVaughtOpen H a) (L : Subgroup G) (hHL : H.subgroup ≤ L)
    (hL : BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)) : (soleckiStage H a).subgroup ≤ L := by
  let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  exact soleckiStage_le_of_relative_isPi_two H a L hHL
    (relative_isPi_two_of_vaughtOpen H (soleckiStage H a) L hHL (1 + a.val)
      (zero_lt_one.trans_le le_self_add) hL hOpen)

/-- If the original carrier has the requisite Borel bound, the same stage is already
the source as a Polish subgroup, including its intrinsic topology. -/
theorem soleckiStage_eq_source_of_vaughtOpen (H : PolishSubgroup G) (a : CountableOrdinal)
    (hOpen : SoleckiStageVaughtOpen H a)
    (hH : BorelHierarchy.IsPi G (1 + a.val + 1) (H.subgroup : Set G)) : soleckiStage H a = H := by
  apply PolishSubgroup.eq_of_subgroup_eq
  exact le_antisymm (soleckiStage_le_of_vaughtOpen H a hOpen H.subgroup le_rfl hH)
    (soleckiStage_contains H a)

/-- A countable Borel rank of the source supplies a stage which has reached it.
The sole remaining premise is Vaught openness at all stages for this source subgroup. -/
theorem exists_soleckiStage_eq_source_of_vaughtOpen (H : PolishSubgroup G)
    (hOpen : ∀ a : CountableOrdinal, SoleckiStageVaughtOpen H a) :
    ∃ a : CountableOrdinal, soleckiStage H a = H := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨a, hRank, hSigma⟩ :=
    BorelHierarchy.hasCountableRank_of_measurable G (H.subgroup : Set G) H.borel_carrier
  refine ⟨a, soleckiStage_eq_source_of_vaughtOpen H a (hOpen a) ?_⟩
  exact BorelHierarchy.IsSigma.compl_at G hSigma hRank
    ((show a.val ≤ 1 + a.val from le_add_self).trans_lt (lt_add_one _))

/-- The first stabilization stage exists under the same Vaught openness premise. -/
theorem exists_isLeast_soleckiStage_eq_source_of_vaughtOpen (H : PolishSubgroup G)
    (hOpen : ∀ a : CountableOrdinal, SoleckiStageVaughtOpen H a) :
    ∃ a : CountableOrdinal, IsLeast {b | soleckiStage H b = H} a := by
  let C : Set CountableOrdinal := {b | soleckiStage H b = H}
  have hC : C.Nonempty := exists_soleckiStage_eq_source_of_vaughtOpen H hOpen
  exact ⟨wellFounded_lt.min C hC, wellFounded_lt.min_mem C hC,
    fun _ hb ↦ wellFounded_lt.min_le hb⟩

end Papers.ComplexityPolishSubgroups20261115
