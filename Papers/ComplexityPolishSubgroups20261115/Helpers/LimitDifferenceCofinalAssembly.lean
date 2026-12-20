module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalBlocks
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceDenseBlocks
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceWeightedOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualCountable
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace CanonicalModels BidualImages
open scoped ENNReal Ordinal

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Finite-coordinate approximation makes the actual countable ℓ₁ sum separable. -/
theorem separableSpace_lpOne {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace ℝ (X n)] [∀ n, SeparableSpace (X n)] : SeparableSpace (lp X 1) := by
  classical
  let d (k : ℕ × ℕ) : lp X 1 := lp.single 1 k.1 (denseSeq (X k.1) k.2)
  let L := Submodule.span ℝ (range d)
  let V := L.topologicalClosure
  have hVClosed : IsClosed (V : Set (lp X 1)) := L.isClosed_topologicalClosure
  have hSingle (n : ℕ) (x : X n) : lp.single 1 n x ∈ V := by
    let S := (lp.single 1 n) ⁻¹' (V : Set (lp X 1))
    have hS : IsClosed S := hVClosed.preimage (lp.isometry_single (p := 1) n).continuous
    have hDense : range (denseSeq (X n)) ⊆ S := by
      rintro _ ⟨k, rfl⟩
      exact L.le_topologicalClosure (Submodule.subset_span (mem_range_self (f := d) (n, k)))
    exact closure_minimal hDense hS (denseRange_denseSeq (X n) x)
  have hV : (V : Set (lp X 1)) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    apply hVClosed.mem_of_tendsto (lp.hasSum_single (p := 1) (by norm_num) x)
    exact Eventually.of_forall fun s ↦ V.sum_mem fun n _ ↦ hSingle n (x n)
  have hSep : IsSeparable (V : Set (lp X 1)) := (countable_range d).isSeparable.span.closure
  rw [hV] at hSep
  exact isSeparable_univ_iff.mp hSep

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

/-- The ordered cofinal blocks of the limit construction. The source and
target and the actual operator are determined by this data. -/
structure CofinalAssembly (limit : CountableOrdinal) where
  predecessor : ℕ → CountableOrdinal
  strictlyIncreasing : StrictMono (fun n ↦ (predecessor n).succ)
  belowLimit : ∀ n, (predecessor n).succ.succ.val < limit.val
  cofinal : ∀ ξ : CountableOrdinal, ξ.val < limit.val → ∃ n, ξ.val ≤ (predecessor n).succ.val
  block : ∀ n, AdditiveHilbertRangeWitness (predecessor n).succ
  blockNorm : ∀ n, ‖(block n).operator‖ ≤ 1

namespace CofinalAssembly

variable {limit : CountableOrdinal}

abbrev sourceBlock (A : CofinalAssembly limit) (n : ℕ) := (A.block n).Domain

abbrev targetBlock (A : CofinalAssembly limit) (n : ℕ) : Type :=
  ↥(A.block n).closedRangeTarget

instance (A : CofinalAssembly limit) (n : ℕ) : CompleteSpace (A.targetBlock n) :=
  (A.block n).isClosed_closedRangeTarget.completeSpace_coe

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable

instance (A : CofinalAssembly limit) (n : ℕ) : SeparableSpace (A.targetBlock n) := inferInstance

instance (A : CofinalAssembly limit) (n : ℕ) : SeparableSpace (A.sourceBlock n) := by
  let : SeparableSpace (StrongBidual (A.sourceBlock n)) := (A.block n).separable_bidual
  exact separableSpace_of_separable_bidual (A.sourceBlock n)

abbrev Domain (A : CofinalAssembly limit) : Type := ↥(lp A.sourceBlock 1)

abbrev Ambient (A : CofinalAssembly limit) : Type := ↥(lp A.targetBlock 2)

instance (A : CofinalAssembly limit) : SeparableSpace A.Domain := separableSpace_lpOne

instance (A : CofinalAssembly limit) : SeparableSpace A.Ambient := JamesSumDual.separableSpace_lpTwo

local instance (A : CofinalAssembly limit) : PolishSpace (Multiplicative A.Domain) :=
  inferInstanceAs (PolishSpace A.Domain)

local instance (A : CofinalAssembly limit) : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance (A : CofinalAssembly limit) (n : ℕ) :
    PolishSpace (Multiplicative (A.targetBlock n)) :=
  inferInstanceAs (PolishSpace (A.targetBlock n))

noncomputable def blockOperator (A : CofinalAssembly limit) (n : ℕ) :
    A.sourceBlock n →L[ℝ] A.targetBlock n := (A.block n).denseOperator

theorem norm_blockOperator_le (A : CofinalAssembly limit) (n : ℕ) : ‖A.blockOperator n‖ ≤ 1 :=
  (A.block n).norm_denseOperator_le_one (A.blockNorm n)

theorem targetBlock_not_finiteDimensional (A : CofinalAssembly limit) (n : ℕ) :
    ¬ FiniteDimensional ℝ (A.targetBlock n) := (A.block n).closedRangeTarget_not_finiteDimensional

theorem soleckiRank_block (A : CofinalAssembly limit) (n : ℕ) :
    soleckiRank (A.block n).densePolishRange = (A.predecessor n).succ.succ.val :=
  (A.block n).soleckiRank_densePolishRange

noncomputable def operator (A : CofinalAssembly limit) : A.Domain →L[ℝ] A.Ambient :=
  weightedOperator A.blockOperator

theorem operator_apply (A : CofinalAssembly limit) (x : A.Domain) (n : ℕ) :
    A.operator x n = weight n • A.blockOperator n (x n) :=
  weightedOperator_apply A.blockOperator A.norm_blockOperator_le x n

theorem operator_injective (A : CofinalAssembly limit) : Function.Injective A.operator :=
  weightedOperator_injective A.blockOperator A.norm_blockOperator_le (fun n ↦ (A.block n).denseOperator_injective)

theorem operator_compact (A : CofinalAssembly limit) : IsCompactOperator A.operator :=
  isCompactOperator_weightedOperator A.blockOperator A.norm_blockOperator_le (fun n ↦ (A.block n).denseOperator_compact)

theorem operator_denseRange (A : CofinalAssembly limit) : DenseRange A.operator :=
  denseRange_weightedOperator A.blockOperator A.norm_blockOperator_le (fun n ↦ (A.block n).denseOperator_denseRange)

noncomputable def polishRange (A : CofinalAssembly limit) : PolishSubgroup (Multiplicative A.Ambient) :=
  PolishSubgroup.ofContinuousInjectiveHom A.operator.toLinearMap.toAddMonoidHom.toMultiplicative
    A.operator.continuous A.operator_injective

theorem polishRange_carrier (A : CofinalAssembly limit) :
    (A.polishRange.subgroup : Set (Multiplicative A.Ambient)) = range A.operator := rfl

noncomputable def stage (A : CofinalAssembly limit) (γ : CountableOrdinal) := soleckiStage A.polishRange γ

end CofinalAssembly

/-- The manuscript's actual cofinal weighted assembly at a nonzero countable limit. -/
-- @node: def:cofinal-assembly
noncomputable def cofinalAssembly (limit : CountableOrdinal) (hLim : Order.IsSuccLimit limit.val) :
    CofinalAssembly limit := by
  classical
  choose δ hStrict hBelow hCofinal W hW using exists_limitDifference_cofinal_blocks limit hLim
  exact ⟨δ, hStrict, hBelow, hCofinal, W, fun n ↦ (hW n).1⟩

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
