module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceL1Rows

/-!
# Separability of the actual l1 row metric

Finite rows form a countable disjoint union of finite products of the source group.
Their finite sums are continuous and dense in the genuine lp norm topology. This
uses no scalar structure and no unverified separability assertion about lp.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Filter Topology TopologicalSpace
open scoped ENNReal BigOperators

variable (G : Type*) [NormedCommGroup G]

abbrev L1FiniteRowDomain := Σ n : ℕ, Fin n → Additive G

/-- All finite initial rows, embedded by the actual lp singleton maps. -/
noncomputable def l1FiniteRowSum (v : L1FiniteRowDomain G) : L1Add G :=
  ∑ i : Fin v.1, lp.single (1 : ℝ≥0∞) i.val (v.2 i)

instance l1FiniteRowDomainSeparable [SeparableSpace G] :
    SeparableSpace (L1FiniteRowDomain G) := by
  have : SeparableSpace (Additive G) := by
    change SeparableSpace G
    infer_instance
  choose D hC hD using
    (fun n : ℕ ↦ TopologicalSpace.exists_countable_dense (Fin n → Additive G))
  let T : Set (L1FiniteRowDomain G) := ⋃ n : ℕ, Sigma.mk n '' D n
  refine ⟨⟨T, Set.countable_iUnion (fun n ↦ (hC n).image _), ?_⟩⟩
  apply dense_iff_inter_open.2
  intro U hU hUn
  obtain ⟨⟨n, x⟩, hx⟩ := hUn
  obtain ⟨y, hy, hyU⟩ := (hD n).exists_mem_open (isOpen_sigma_iff.1 hU n) ⟨x, hx⟩
  exact ⟨⟨n, y⟩, hyU, Set.mem_iUnion.2 ⟨n, ⟨y, hy, rfl⟩⟩⟩

theorem continuous_l1FiniteRowSum : Continuous (l1FiniteRowSum G) := by
  apply continuous_sigma
  intro n
  change Continuous (fun a : Fin n → Additive G ↦
    ∑ i : Fin n, lp.single (E := fun _ : ℕ ↦ Additive G) (1 : ℝ≥0∞) i.val (a i))
  apply continuous_finsetSum
  intro i _
  exact (lp.singleContinuousAddMonoidHom (fun _ : ℕ ↦ Additive G) (1 : ℝ≥0∞)
    i.val).continuous.comp (continuous_apply i)

theorem denseRange_l1FiniteRowSum : DenseRange (l1FiniteRowSum G) := by
  intro f
  have hlim := (lp.hasSum_single (p := (1 : ℝ≥0∞)) (by norm_num) f).tendsto_sum_nat
  apply mem_closure_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  refine ⟨⟨n, fun i : Fin n ↦ f i.val⟩, ?_⟩
  exact Fin.sum_univ_eq_sum_range (fun i ↦ lp.single (1 : ℝ≥0∞) i (f i)) n

instance l1AddSeparable [SeparableSpace G] : SeparableSpace (L1Add G) :=
  (denseRange_l1FiniteRowSum G).separableSpace (continuous_l1FiniteRowSum G)

instance l1RowsSeparable [SeparableSpace G] : SeparableSpace (L1Rows G) := by
  change SeparableSpace (L1Add G)
  infer_instance

instance l1RowsSecondCountable [SeparableSpace G] :
    SecondCountableTopology (L1Rows G) := inferInstance

instance l1RowsPolish [SeparableSpace G] [CompleteSpace G] :
    PolishSpace (L1Rows G) := inferInstance

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
