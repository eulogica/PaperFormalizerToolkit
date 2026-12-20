module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCharacterization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetPotentialPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtCountableOperations
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds
public import Papers.ComplexityPolishSubgroups20261115.TPropositionHKL2

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy
open scoped Ordinal

/-- The complement and both countable operations for actual action sections. -/
-- @node: lem:vaught-transform-induction-properties
lemma vaught_transform_properties {K X ι : Type*} [TopologicalSpace K] [SMul K X]
    [Countable ι] (U : Set K) (B : Set X) (A : ι → Set X) :
    VaughtTransforms.star U B = (VaughtTransforms.delta U Bᶜ)ᶜ ∧
      VaughtTransforms.star U (⋂ i, A i) = ⋂ i, VaughtTransforms.star U (A i) ∧
      VaughtTransforms.delta U (⋃ i, A i) = ⋃ i, VaughtTransforms.delta U (A i) := by
  refine ⟨?_, VaughtTransforms.star_iInter U A, VaughtTransforms.delta_iUnion U A⟩
  rw [VaughtTransforms.compl_delta, compl_compl]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Every open set in an actual intrinsic stage is an ambient additive trace.
The checked simultaneous induction proves this even beyond stabilization. -/
-- @node: lem:solecki-open-set-bound
lemma solecki_open_set_bound (H : PolishSubgroup G) (a : CountableOrdinal) :
    let S := soleckiStage H a
    ∀ U : Set S.subgroup, @IsOpen _ S.topology U →
      ∃ B : Set G, IsSigma G (1 + a.val) B ∧ S.subgroup.subtype ⁻¹' B = U :=
  (soleckiStage_openTrace_and_cumulative H a).1

/-- The degree-zero transform bound uses the actual intrinsic left action. -/
-- @node: lem:solecki-vaught-base-bound
lemma solecki_vaught_base_bound (H : PolishSubgroup G) (a : CountableOrdinal) :
    let S := soleckiStage H a
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace S.subgroup := S.topology
    letI : MulAction H.subgroup G := H.intrinsicLeftAction
    ∀ (U : Set H.subgroup) (A : Set G), IsOpen U → IsSigma G (1 + a.val) A →
      IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A) :=
  soleckiStage_vaughtOpen H a

/-- The actual canonical stage satisfies its uniform ambient multiplicative bound. -/
-- @node: lem:solecki-stage-upper-bound
lemma solecki_stage_upper_bound (H : PolishSubgroup G) (a : CountableOrdinal) :
    IsPi G (1 + a.val + 1) ((soleckiStage H a).subgroup : Set G) :=
  isPi_of_cumulative_whole a (soleckiStage_openTrace_and_cumulative H a).2

/-- The full-group nonmeagre transform used in the limit-complexity argument
preserves the additive level under the actual right coset action. -/
-- @node: lem:limit-vaught-transform-bound
lemma limit_vaught_transform_bound (H : PolishSubgroup G) (μ : CountableOrdinal)
    (hμ : 1 ≤ μ.val) (F : Set G) (hF : IsSigma G μ.val F) :
    letI : TopologicalSpace H.subgroup := H.topology
    letI : MulAction H.subgroup G := CosetComplexity.rightCosetAction H.subgroup.subtype
    IsSigma G μ.val (VaughtTransforms.delta (univ : Set H.subgroup) F) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ := CosetComplexity.rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨CosetComplexity.continuous_rightCosetAction_smul _ H.continuous_inclusion⟩
  exact VaughtTransforms.isSigma_delta μ hμ univ isOpen_univ univ_nonempty F hF

/-- The positive-limit potential collapse for the left-coset relation of
an intrinsically non-Archimedean Polish subgroup. This is the instance used
in the manuscript. The proof uses the checked countable-structures route. -/
-- @node: lem:nonarch-limit-potential-collapse
lemma nonarch_limit_potential_collapse (H : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup H.subgroup _ H.topology) (a : CountableOrdinal)
    (ha : IsSuccLimit a.val)
    (hLarge : PotentialComplexity.Sigma (1 + a.val + 2)
      (CosetComplexity.relation H.subgroup)) :
    PotentialComplexity.Sigma (1 + a.val + 1) (CosetComplexity.relation H.subgroup) := by
  let β := ((CountableOrdinal.one).add a).succ.succ
  have hβ : β.val = 1 + a.val + 2 := by
    change (1 + a.val + 1) + 1 = 1 + a.val + 2
    rw [add_assoc, one_add_one_eq_two]
  have hβpos : 1 ≤ β.val := by
    exact ((le_self_add : (1 : Ordinal.{0}) ≤ 1 + a.val).trans (le_self_add)).trans le_self_add
  have hAmbient := (CosetComplexity.potentialSigma_iff_isSigma H β hβpos).mp (hβ.symm ▸ hLarge)
  rw [hβ] at hAmbient
  exact CosetComplexity.potentialSigma_of_isSigma H.subgroup _
    (isSigma_succ_of_classifiable_at_limit H a (Or.inr ha)
      (CosetComplexity.countableStructuresClassifiability_of_nonarchimedean_subgroup H hNA) hAmbient)

end Papers.ComplexityPolishSubgroups20261115
