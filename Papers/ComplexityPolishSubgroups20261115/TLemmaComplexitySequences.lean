module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionVariationRowLower
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceClass
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology SequenceGroups BorelHierarchy
open SequenceGroups.CofinalSystem

/-- The exact Borel classes of the three terminal sequence subgroups
in the product topology of the fixed-length base group. -/
-- @node: lem:lemma-complexity-sequences
lemma complexity_sequences (G : Type*) [NormedCommGroup G] [CompleteSpace G]
    [SecondCountableTopology G] (hND : ¬ DiscreteTopology G) :
    let S : Set (ℕ → G) := finiteLengthRows (normGroupNorm G)
    let D : Set (ℕ → G) := finiteVariationRows (normGroupNorm G)
    let C : Set (ℕ → G) := {r | ∃ a, Tendsto r atTop (𝓝 a)}
    (IsSigma (ℕ → G) 2 S ∧ ¬ IsPi (ℕ → G) 2 S) ∧
    (IsDifferencePi (ℕ → G) 2 D ∧ ¬ IsSigma (ℕ → G) 2 D ∧ ¬ IsPi (ℕ → G) 2 D ∧
      ¬ IsDifferencePi (ℕ → G) 2 Dᶜ) ∧
    IsPi (ℕ → G) 3 C ∧ ¬ IsSigma (ℕ → G) 3 C := by
  dsimp only
  obtain ⟨g, hg, _⟩ := exists_nonidentity_sequence_tendsto_one_of_nondiscrete hND
  have : Nontrivial G := ⟨⟨g 0, 1, hg 0⟩⟩
  have hD := finiteVariationRows_exact_difference_pi_two hND
  let D : Set (ℕ → G) := finiteVariationRows (normGroupNorm G)
  have hNotPi : ¬ IsPi (ℕ → G) 2 D := by
    intro hPi
    have hClosed := isClosed_subgroup_of_isGδ
      (finiteVariationRows (normGroupNorm G)) (CosetComplexity.isGδ_of_isPi_two hPi)
    exact hD.2 (isSigma_two_iff_exists_closed.mpr
      ⟨fun _ ↦ D, fun _ ↦ hClosed, (Set.iUnion_const (ι := ℕ) _).symm⟩)
  refine ⟨finiteLengthRows_exact_sigma_two, ⟨hD.1, hD.2, hNotPi, ?_⟩,
    convergent_rows_exact_pi_three hND⟩
  intro hDual
  let K := PolishSubgroup.ofContinuousInjectiveHom (bvRowHom G)
    (continuous_pi (continuous_bvRowHom_coordinate G)) (bvRowHom_injective G)
  have hK : (K.subgroup : Set (ℕ → G)) = D := bvRowHom_range G
  let two := CountableOrdinal.succ CountableOrdinal.one
  have hTwo : two.val = 2 := by simp [two, CountableOrdinal.one, one_add_one_eq_two]
  have hPos : 1 ≤ two.val := by rw [hTwo]; norm_num
  have hDualK : IsDifferencePi (ℕ → G) two.val (K.subgroup : Set (ℕ → G))ᶜ := by
    rw [hTwo, hK]
    exact hDual
  have hCollapse := K.dualDifference_collapse two hPos hDualK
  rw [hTwo, hK] at hCollapse
  exact hCollapse.elim hNotPi hD.2

end Papers.ComplexityPolishSubgroups20261115
