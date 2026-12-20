module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FiniteBiorthogonalExtension
public import Mathlib.Topology.Bases

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding

open Set TopologicalSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable fundamental total biorthogonal family of a real normed space. -/
structure BiorthogonalFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  vector : ℕ → E
  dual : ℕ → StrongDual ℝ E
  ortho : ∀ i j, dual i (vector j) = if i = j then 1 else 0
  fundamental : Dense (Submodule.span ℝ (Set.range vector) : Set E)
  total : ∀ x, (∀ i, dual i x = 0) → x = 0

private theorem exists_separating_dual_sequence [SeparableSpace E] :
    ∃ f : ℕ → StrongDual ℝ E, ∀ x, (∀ i, f i x = 0) → x = 0 := by
  let q := denseSeq E
  choose f hn hf using fun i : ℕ ↦ exists_dual_vector'' ℝ (q i)
  refine ⟨f, fun x hx ↦ ?_⟩
  have hClosed : IsClosed {y : E | ‖y‖ ≤ ‖y - x‖} :=
    isClosed_le continuous_norm ((continuous_id.sub continuous_const).norm)
  have hRange : range q ⊆ {y : E | ‖y‖ ≤ ‖y - x‖} := by
    rintro _ ⟨i, rfl⟩
    change ‖q i‖ ≤ ‖q i - x‖
    have h := (f i).le_opNorm (q i - x)
    rw [map_sub, hf i, hx i, sub_zero, norm_algebraMap', norm_norm] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right (hn i) (norm_nonneg (q i - x)))
  have h := closure_minimal hRange hClosed (denseRange_denseSeq E x)
  change ‖x‖ ≤ ‖x - x‖ at h
  rw [sub_self, norm_zero, norm_le_zero_iff] at h
  exact h

namespace FiniteBiorthogonal

private def initial : FiniteBiorthogonal E 0 where
  vector := fun _ ↦ 0
  dual := fun _ ↦ 0
  ortho := fun _ hi _ _ ↦ (Nat.not_lt_zero _ hi).elim

private structure Step {n : ℕ} (B : FiniteBiorthogonal E n)
    (q : ℕ → E) (f : ℕ → StrongDual ℝ E) where
  next : FiniteBiorthogonal E (n + 1)
  agrees : B.Agrees next
  primal : n % 2 = 0 → q (n / 2) ∈ next.linearSpan
  dual : n % 2 ≠ 0 → ∀ x, (∀ i < n + 1, next.dual i x = 0) → f (n / 2) x = 0

private def step (hE : ¬ FiniteDimensional ℝ E) {n : ℕ} (B : FiniteBiorthogonal E n)
    (q : ℕ → E) (f : ℕ → StrongDual ℝ E) : Step B q f :=
  Classical.choice <| by
    by_cases h : n % 2 = 0
    · obtain ⟨C, hC, hq⟩ := B.exists_add_vector hE (q (n / 2))
      exact ⟨⟨C, hC, fun _ ↦ hq, fun hn ↦ (hn h).elim⟩⟩
    · obtain ⟨C, hC, hf⟩ := B.exists_add_dual hE (f (n / 2))
      exact ⟨⟨C, hC, fun hn ↦ (h hn).elim, fun _ ↦ hf⟩⟩

private def stage (hE : ¬ FiniteDimensional ℝ E) (q : ℕ → E) (f : ℕ → StrongDual ℝ E) :
    (n : ℕ) → FiniteBiorthogonal E n
  | 0 => initial
  | n + 1 => (step hE (stage hE q f n) q f).next

private theorem stage_agrees (hE : ¬ FiniteDimensional ℝ E) (q : ℕ → E)
    (f : ℕ → StrongDual ℝ E) {n m : ℕ} (h : n ≤ m) :
    (stage hE q f n).Agrees (stage hE q f m) := by
  refine Nat.le_induction (stage hE q f n).agrees_refl (fun k hk ih ↦ ?_) m h
  exact (stage hE q f n).agrees_trans hk ih (step hE (stage hE q f k) q f).agrees

private theorem stage_primal (hE : ¬ FiniteDimensional ℝ E) (q : ℕ → E)
    (f : ℕ → StrongDual ℝ E) (i : ℕ) :
    q i ∈ (stage hE q f (2 * i + 1)).linearSpan := by
  have h := (step hE (stage hE q f (2 * i)) q f).primal (by omega)
  change q ((2 * i) / 2) ∈ (stage hE q f (2 * i + 1)).linearSpan at h
  rwa [show (2 * i) / 2 = i by omega] at h

private theorem stage_dual (hE : ¬ FiniteDimensional ℝ E) (q : ℕ → E)
    (f : ℕ → StrongDual ℝ E) (j : ℕ) (x : E)
    (hx : ∀ i < 2 * j + 1 + 1, (stage hE q f (2 * j + 1 + 1)).dual i x = 0) :
    f j x = 0 := by
  have h := (step hE (stage hE q f (2 * j + 1)) q f).dual (by omega) x hx
  rwa [show (2 * j + 1) / 2 = j by omega] at h

/-- Alternately absorb dense vectors and separating functionals. Each pair
persists in later stages, and the full family has both required properties. -/
theorem nonempty_biorthogonalFamily [SeparableSpace E] (hE : ¬ FiniteDimensional ℝ E) :
    Nonempty (BiorthogonalFamily E) := by
  obtain ⟨f, hf⟩ := exists_separating_dual_sequence (E := E)
  let q := denseSeq E
  let B := stage hE q f
  let u := fun i ↦ (B (i + 1)).vector i
  let g := fun i ↦ (B (i + 1)).dual i
  have hPair (n i : ℕ) (hi : i < n) :
      (B n).vector i = u i ∧ (B n).dual i = g i :=
    stage_agrees hE q f (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)
  refine ⟨⟨u, g, ?_, ?_, ?_⟩⟩
  · intro i j
    let k := max i j + 1
    have hi : i < k := (le_max_left i j).trans_lt (Nat.lt_succ_self _)
    have hj : j < k := (le_max_right i j).trans_lt (Nat.lt_succ_self _)
    rw [← (hPair k i hi).2, ← (hPair k j hj).1]
    exact (B k).ortho i hi j hj
  · refine (denseRange_denseSeq E).mono ?_
    rintro _ ⟨j, rfl⟩
    have hIncl : (B (2 * j + 1)).linearSpan ≤ Submodule.span ℝ (range u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨i, (hPair (2 * j + 1) i hi).1.symm⟩
    exact hIncl (stage_primal hE q f j)
  · intro x hx
    apply hf x
    intro j
    exact stage_dual hE q f j x fun i hi ↦
      (congrArg (fun l : StrongDual ℝ E ↦ l x) (hPair (2 * j + 1 + 1) i hi).2).trans (hx i)

end FiniteBiorthogonal

end

end Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding
