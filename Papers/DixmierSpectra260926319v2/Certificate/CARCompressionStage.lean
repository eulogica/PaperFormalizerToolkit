module

public import Papers.DixmierSpectra260926319v2.Certificate.CARProductStates
public import Toolkit.Staging.NuclearCompressions.Kraus

/-!
# Completely positive maps as compressions of the CAR stages

A sum of finitely many maps x ↦ U* x U of a matrix stage of the CAR algebra is a single map
x ↦ V* x V at a later stage, because the later stages contain multiples of the identical
representation. This is Stinespring's theorem for the matrix stages.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped Matrix Matrix.Norms.L2Operator

/-- [The matrix with the two blocks V and U at the next stage](goal). -/
def stagePair {n l : ℕ} (V U : Matrix (Fin (2 ^ n)) (Fin l) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin l) ℂ :=
  Matrix.of fun k b ↦ if ((carStepIndex n).symm k).2 = 0 then V ((carStepIndex n).symm k).1 b
    else U ((carStepIndex n).symm k).1 b

theorem stagePair_conj {n l : ℕ} (V U : Matrix (Fin (2 ^ n)) (Fin l) ℂ) (x : CARMatrix n) :
    (stagePair V U)ᴴ * carMatrixStep n x * stagePair V U = Vᴴ * x * V + Uᴴ * x * U := by
  have h0 (s : Fin (2 ^ n)) (b : Fin l) : stagePair V U (carStepIndex n (s, 0)) b = V s b := by
    rw [stagePair, Matrix.of_apply, Equiv.symm_apply_apply, if_pos rfl]
  have h1 (s : Fin (2 ^ n)) (b : Fin l) : stagePair V U (carStepIndex n (s, 1)) b = U s b := by
    rw [stagePair, Matrix.of_apply, Equiv.symm_apply_apply, if_neg one_ne_zero]
  ext a b
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, sum_stage,
    Fin.sum_univ_two, isStep_carMatrixStep n x _ _ _ _, h0, h1, if_true, mul_zero, add_zero,
    zero_add, if_neg (zero_ne_one (α := Fin 2)), if_neg (one_ne_zero (α := Fin 2)),
    Finset.sum_add_distrib, Finset.sum_const_zero]

/-- [A matrix with values at a stage can be replaced by one at each later stage](goal). -/
theorem exists_stage_lift {n m l : ℕ} (h : n ≤ m) (U : Matrix (Fin (2 ^ n)) (Fin l) ℂ) :
    ∃ V : Matrix (Fin (2 ^ m)) (Fin l) ℂ, ∀ x : CARMatrix n,
      Vᴴ * carStageMap n m h x * V = Uᴴ * x * U := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨U, fun x ↦ by rw [carStageMap_self]; rfl⟩
  | succ m h ih =>
    obtain ⟨V, hV⟩ := ih
    refine ⟨stagePair V 0, fun x ↦ ?_⟩
    rw [carStageMap_succ h]
    change (stagePair V 0)ᴴ * carMatrixStep m (carStageMap n m h x) * stagePair V 0 = _
    rw [stagePair_conj, hV, Matrix.mul_zero, add_zero]

/-- **Stinespring's theorem for the CAR stages**: [a finite sum of maps x ↦ U* x U](hyp:U) [is one
map x ↦ V* x V at a stage beyond any given one](goal). -/
theorem exists_stage_sum {ι : Type*} (s : Finset ι) {n l : ℕ} (N : ℕ)
    (U : ι → Matrix (Fin (2 ^ n)) (Fin l) ℂ) :
    ∃ (m : ℕ) (h : n ≤ m) (V : Matrix (Fin (2 ^ m)) (Fin l) ℂ), N ≤ m ∧ ∀ x : CARMatrix n,
      Vᴴ * carStageMap n m h x * V = ∑ r ∈ s, (U r)ᴴ * x * U r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨max n N, le_max_left _ _, 0, le_max_right _ _, fun x ↦ by simp⟩
  | insert r s hr ih =>
    obtain ⟨m, h, V, hN, hV⟩ := ih
    obtain ⟨W, hW⟩ := exists_stage_lift h (U r)
    refine ⟨m + 1, h.trans m.le_succ, stagePair V W, hN.trans m.le_succ, fun x ↦ ?_⟩
    rw [carStageMap_succ h]
    change (stagePair V W)ᴴ * carMatrixStep m (carStageMap n m h x) * stagePair V W = _
    rw [stagePair_conj, hV, hW, Finset.sum_insert hr, add_comm]

end Papers.DixmierSpectra260926319v2.Certificate
