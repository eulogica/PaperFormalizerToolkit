module

public import Papers.NiemiecUniversalGroups260925151v1.Helpers.SubmeasureExoticity
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The four properties of the actual Boolean-partition submeasure completion. -/

public section

set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option warn.classDefReducibility false
open scoped Classical

namespace Papers.NiemiecUniversalGroups260925151v1

universe u v
open TopologicalSpace Filter
open scoped NNReal ENNReal Topology

-- @node: constantStep_support
/-- If [a constant residue is nonzero](hyp:hc), [the support of its constant Boolean step
function is the whole Boolean space](goal). -/
lemma constantStep_support {B : Type u} [BooleanAlgebra B] (N : ℕ)
    (c : ZMod N) (hc : c ≠ 0) :
    booleanStepSupport N (constantStep (B := B) N c) = ⊤ := by
  apply top_unique
  apply booleanPoint_le
  intro χ hχ
  exact (booleanStepSupport_spec N (constantStep N c) χ).mp hc

-- @node: submeasureConstantMap_norm
/-- If [a constant residue is nonzero](hyp:hc), [the norm of its image in the submeasure group
equals the submeasure of the whole space](goal). -/
lemma submeasureConstantMap_norm {B : Type u} [BooleanAlgebra B]
    (φ : BooleanSubmeasure B) (N : ℕ) (c : ZMod N) (hc : c ≠ 0) :
    ‖submeasureConstantMap φ N c‖ = (φ.val ⊤ : ℝ) := by
  change ‖((SeparationQuotient.mk (constantSteps φ N c) :
    SeparationQuotient (SubmeasureSteps φ N)) :
      UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N)))‖ = _
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]
  change (φ.val (booleanStepSupport N (constantStep N c)) : ℝ) = _
  rw [constantStep_support N c hc]

-- @node: submeasureConstantMap_closedEmbedding
/-- If [the submeasure is nonzero and pathological on a countable Boolean algebra](hyp:hφ) and
[the exponent parameter is at least two](hyp:hN),
[the constant-function map into the submeasure group is a closed topological embedding](goal). -/
lemma submeasureConstantMap_closedEmbedding {B : Type u} [BooleanAlgebra B]
    (φ : BooleanSubmeasure B) (hφ : NonzeroPathologicalSubmeasure φ)
    (N : ℕ) (hN : SubmeasureExponentParameter N) :
    Topology.IsClosedEmbedding (submeasureConstantMap φ N) := by
  have : NeZero N := ⟨by unfold SubmeasureExponentParameter at hN; omega⟩
  apply Continuous.isClosedEmbedding (continuous_of_discreteTopology)
  apply (injective_iff_map_eq_zero (submeasureConstantMap φ N)).mpr
  intro c hc
  by_contra hn
  have he := submeasureConstantMap_norm φ N c hn
  rw [hc, norm_zero] at he
  exact (ne_of_gt (show (0 : ℝ) < φ.val ⊤ from by exact_mod_cast hφ.2.1)) he.symm

-- @node: submeasureGroup_exponent
/-- [Adding any element of the submeasure group to itself N times gives zero, where N is
the modulus used to construct the group](goal). -/
lemma submeasureGroup_exponent {B : Type u} [BooleanAlgebra B]
    (φ : BooleanSubmeasure B) (N : ℕ) (g : submeasureGroup φ N) : N • g = 0 := by
  suffices h : ∀ x : UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N)),
      N • x = 0 from h g
  intro x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_id.nsmul N) continuous_const
  | ih x =>
    obtain ⟨s, rfl⟩ := SeparationQuotient.surjective_mk x
    have hs : N • s = 0 := by
      apply Subtype.ext
      funext χ
      change N • s.val χ = 0
      simp
    change N • ((SeparationQuotient.mk s : SeparationQuotient (SubmeasureSteps φ N)) :
      UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N))) = 0
    rw [← UniformSpace.Completion.coe_smul]
    change ((SeparationQuotient.mk (N • s) :
      SeparationQuotient (SubmeasureSteps φ N)) :
      UniformSpace.Completion (SeparationQuotient (SubmeasureSteps φ N))) = 0
    rw [hs]
    simp

-- @node: finiteExponent_classOZero
/-- If [N is positive](hyp:hN) and [N times every element of an abelian group is zero](hyp:h),
[every group value has sublinear growth along integer multiples](goal). -/
lemma finiteExponent_classOZero {A : Type*} [AddCommGroup A]
    (p : AddGroupNorm A) (N : ℕ) (hN : 0 < N) (h : ∀ x : A, N • x = 0) :
    ClassOZero A p := by
  refine ⟨fun x ↦ ?_⟩
  apply tendsto_bdd_div_atTop_nhds_zero
    (b := 0) (B := ∑ i ∈ Finset.range N, p (i • x))
  · exact Filter.Eventually.of_forall (fun n ↦ apply_nonneg p (n • x))
  · apply Filter.Eventually.of_forall
    intro n
    rw [nsmul_eq_mod_nsmul n (h x)]
    exact Finset.single_le_sum (fun i hi ↦ apply_nonneg p (i • x))
      (Finset.mem_range.mpr (Nat.mod_lt n hN))
  · exact tendsto_natCast_atTop_atTop

-- @node: prop:properties-of-g-n
/-- For [a nonzero pathological submeasure on a countable Boolean algebra](hyp:hφ) and
[an exponent N at least two](hyp:hN), [the resulting group is completely metrizable,
separable, and strongly exotic, its constant-function map is a closed embedding, N kills
every element, and its norm grows sublinearly along integer multiples](goal). -/
theorem propertiesOfSubmeasureGroup
    {B : Type u} [BooleanAlgebra B] (φ : BooleanSubmeasure B)
    (hφ : NonzeroPathologicalSubmeasure φ) (N : ℕ) (hN : SubmeasureExponentParameter N) :
    (IsCompletelyMetrizableSpace (submeasureGroup φ N) ∧
      SeparableSpace (submeasureGroup φ N)) ∧
    Topology.IsClosedEmbedding (submeasureConstantMap φ N) ∧
    StronglyExotic.{u, v} (submeasureGroup φ N) ∧
    ((∀ g : submeasureGroup φ N, N • g = 0) ∧
      ClassOZero (submeasureGroup φ N) (normAddGroupNorm (submeasureGroup φ N))) := by
  refine ⟨submeasureGroup_complete_separable φ hφ N hN,
    submeasureConstantMap_closedEmbedding φ hφ N hN,
    submeasureGroupStrongExoticity_holds B φ N hφ hN,
    submeasureGroup_exponent φ N, ?_⟩
  exact finiteExponent_classOZero _ N
    (by unfold SubmeasureExponentParameter at hN; omega) (submeasureGroup_exponent φ N)

end Papers.NiemiecUniversalGroups260925151v1
