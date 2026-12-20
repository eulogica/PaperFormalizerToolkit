module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceL1Rows
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology BorelHierarchy
open scoped ENNReal
open CofinalSystem

variable {G : Type*} [NormedCommGroup G]

private theorem isClosed_lengthBudget (R : ℝ≥0∞) :
    IsClosed {r : ℕ → G | (∑' n : ℕ, ENNReal.ofReal ‖r n‖) ≤ R} := by
  have h : {r : ℕ → G | (∑' n : ℕ, ENNReal.ofReal ‖r n‖) ≤ R} =
      ⋂ N : ℕ, {r : ℕ → G | (∑ n ∈ Finset.range N, ENNReal.ofReal ‖r n‖) ≤ R} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter, ENNReal.tsum_eq_iSup_nat, iSup_le_iff]
  rw [h]
  apply isClosed_iInter
  intro N
  refine isClosed_le (continuous_finsetSum _ fun n _ ↦ ?_) continuous_const
  exact ENNReal.continuous_ofReal.comp ((continuous_apply n).norm')

/-- The actual finite root-length rows are a countable union of closed
length-budget sets in the original product topology. -/
theorem isSigma_two_finiteLengthRows :
    IsSigma (ℕ → G) 2 (finiteLengthRows (normGroupNorm G) : Set (ℕ → G)) := by
  let C (N : ℕ) := {r : ℕ → G | (∑' n : ℕ, ENNReal.ofReal ‖r n‖) ≤ (N : ℝ≥0∞)}
  refine isSigma_two_iff_exists_closed.mpr ⟨C, fun N ↦ isClosed_lengthBudget N, ?_⟩
  ext r
  change (∑' n : ℕ, ENNReal.ofReal ‖r n‖) < ⊤ ↔ r ∈ ⋃ N, C N
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h.ne
    exact ⟨N, hN.le⟩
  · rintro ⟨N, hN⟩
    exact lt_of_le_of_lt hN (ENNReal.natCast_lt_top N)

theorem dense_finiteLengthRows :
    Dense (finiteLengthRows (normGroupNorm G) : Set (ℕ → G)) := by
  classical
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  obtain ⟨r, hr⟩ := hUne
  obtain ⟨F, V, hV, hVU⟩ := isOpen_pi_iff.mp hU r hr
  let z (n : ℕ) : G := if n ∈ F then r n else 1
  refine ⟨z, hVU (fun n hn ↦ ?_), ?_⟩
  · have he : z n = r n := if_pos hn
    rw [he]
    exact (hV n hn).2
  · change (∑' n : ℕ, ENNReal.ofReal ‖z n‖) < ⊤
    have hEq : (∑' n : ℕ, ENNReal.ofReal ‖z n‖) =
        ∑ n ∈ F, ENNReal.ofReal ‖z n‖ := by
      apply tsum_eq_sum
      intro n hn
      rw [show z n = 1 from if_neg hn, norm_one', ENNReal.ofReal_zero]
    rw [hEq]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

theorem not_isClosed_finiteLengthRows [Nontrivial G] :
    ¬ IsClosed (finiteLengthRows (normGroupNorm G) : Set (ℕ → G)) := by
  intro hClosed
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let r : ℕ → G := fun _ ↦ g
  have hMem := (dense_finiteLengthRows (G := G)) r
  rw [hClosed.closure_eq] at hMem
  change (∑' _ : ℕ, ENNReal.ofReal ‖g‖) < ⊤ at hMem
  have hPos : 0 < ENNReal.ofReal ‖g‖ := ENNReal.ofReal_pos.mpr (norm_pos_iff'.2 hg)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hPos.ne'] at hMem
  exact (lt_irrefl _ hMem)

/-- The exact additive second class of the actual summable row subgroup. -/
theorem finiteLengthRows_exact_sigma_two [CompleteSpace G] [SecondCountableTopology G]
    [Nontrivial G] :
    IsSigma (ℕ → G) 2 (finiteLengthRows (normGroupNorm G) : Set (ℕ → G)) ∧
      ¬ IsPi (ℕ → G) 2 (finiteLengthRows (normGroupNorm G) : Set (ℕ → G)) := by
  refine ⟨isSigma_two_finiteLengthRows, fun h ↦ ?_⟩
  exact not_isClosed_finiteLengthRows
    (isClosed_subgroup_of_isGδ _ (CosetComplexity.isGδ_of_isPi_two h))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
