module

public import Papers.LiminaryCharacterization20261113.Helpers.CommonMatrixCells

/-! # Finite matrix approximation of diagonal sandwich generators

Norm-convergent diagonal truncations reduce arbitrary sandwich generators to finite
sums of matrix entries supported on their prescribed rank loci.
-/

@[expose] public section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

namespace Papers.LiminaryCharacterization20261113

open Set Filter Topology
open scoped ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- For [real continuous coefficient functions f vanishing at infinity](hyp:f) and
[a compact-operator field c](hyp:c) on [the topological space X](hyp:X), the
[scalar sandwich coefficient](goal) at [row i](hyp:i) and [column j](hyp:j) is the
corresponding matrix coefficient of c multiplied by the two diagonal coefficients. -/
-- @node: sandwichMatrixCoefficient
noncomputable def sandwichMatrixCoefficient (f : ℕ → C₀(X, ℝ))
    (c : CompactOperatorFields X) (i j : ℕ) : C₀(X, ℂ) where
  toFun x := (f i x : ℂ) * (f j x : ℂ) *
    inner ℂ (standardBasisVector i) ((c x).1 (standardBasisVector j))
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have hcont : Continuous (fun T : K ↦
        inner ℂ (standardBasisVector i) (T.1 (standardBasisVector j))) := by fun_prop
    have hc := (hcont.tendsto (0 : K)).comp (zero_at_infty c)
    have hi := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (zero_at_infty (f i))
    have hj := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (zero_at_infty (f j))
    simpa using (hi.mul hj).mul hc

/-- If [a is a diagonal field with prescribed rank function w](hyp:ha), then
[a equals the diagonal field constructed from its chosen coefficient functions](goal). -/
-- @node: diagonalField_eq_of_isDiagonalField
lemma diagonalField_eq_of_isDiagonalField (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) : a = diagonalField (Classical.choose ha) := by
  ext x : 1
  apply Subtype.ext
  apply standardBasisVector_ext
  intro n
  rw [(Classical.choose_spec ha).2.2,
    diagonalField_apply_basis _ (Classical.choose_spec ha).2.1]

/-- [Multiplying an operator field c on the left by diagonal entry i and on the right by
diagonal entry j gives the single matrix-entry field whose coefficient is the corresponding
sandwich coefficient](goal). -/
-- @node: diagonalEntries_sandwich_eq_matrixEntry
lemma diagonalEntries_sandwich_eq_matrixEntry (f : ℕ → C₀(X, ℝ))
    (c : CompactOperatorFields X) (i j : ℕ) :
    diagonalEntryField (f i) i * c * diagonalEntryField (f j) j =
      matrixEntryField (sandwichMatrixCoefficient f c i j) i j := by
  ext x : 1
  apply Subtype.ext
  apply standardBasisVector_ext
  intro n
  change (diagonalEntryField (f i) i x).1
    ((c x).1 ((diagonalEntryField (f j) j x).1 (standardBasisVector n))) = _
  rw [diagonalEntryField_apply_basis, matrixEntryField_apply_basis]
  by_cases hn : j = n
  · subst n
    simp only [ite_true, map_smul]
    change (f j x : ℂ) • ((f i x : ℂ) •
      (InnerProductSpace.rankOne ℂ (standardBasisVector i) (standardBasisVector i)
        ((c x).1 (standardBasisVector j)))) = _
    rw [InnerProductSpace.rankOne_apply]
    simp only [sandwichMatrixCoefficient, smul_smul]
    congr 1
    change (f j x : ℂ) * ((f i x : ℂ) * _) =
      (f i x : ℂ) * (f j x : ℂ) * _
    ring
  · simp [hn]

/-- [Sandwiching c between the first N diagonal entries on each side equals the double sum
of the corresponding sandwich matrix-entry fields over rows and columns below N](goal). -/
-- @node: diagonalTruncation_sandwich_eq_sum
lemma diagonalTruncation_sandwich_eq_sum (f : ℕ → C₀(X, ℝ))
    (c : CompactOperatorFields X) (N : ℕ) :
    (∑ i ∈ Finset.range N, diagonalEntryField (f i) i) * c *
      (∑ j ∈ Finset.range N, diagonalEntryField (f j) j) =
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      matrixEntryField (sandwichMatrixCoefficient f c i j) i j := by
  simp only [Finset.sum_mul, Finset.mul_sum, diagonalEntries_sandwich_eq_matrixEntry]
  exact Finset.sum_comm

/-- If [a is a diagonal field with prescribed rank function w](hyp:ha), then
[the double sums of its sandwich matrix-entry fields over rows and columns below N converge
in norm to a times c times a as N tends to infinity](goal). -/
-- @node: diagonalTruncation_sandwich_tendsto
lemma diagonalTruncation_sandwich_tendsto (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (c : CompactOperatorFields X) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      matrixEntryField (sandwichMatrixCoefficient (Classical.choose ha) c i j) i j)
      atTop (𝓝 (a * c * a)) := by
  have ht := diagonalField_tendsto_truncations (Classical.choose ha)
    (Classical.choose_spec ha).2.1
  rw [← diagonalField_eq_of_isDiagonalField w ha] at ht
  simpa only [diagonalTruncation_sandwich_eq_sum] using (ht.mul_const c).mul ht

/-- If [a is a diagonal field with prescribed rank function w](hyp:ha) and
[w at x is less than one plus the larger of i and j](hyp:hx), then
[the sandwich coefficient in row i and column j is zero at x](goal). -/
-- @node: sandwichMatrixCoefficient_vanishes_off_rank_locus
lemma sandwichMatrixCoefficient_vanishes_off_rank_locus (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a) (c : CompactOperatorFields X)
    (i j : ℕ) (x : X) (hx : ¬ max i j + 1 ≤ w x) :
    sandwichMatrixCoefficient (Classical.choose ha) c i j x = 0 := by
  have hf := (Classical.choose_spec ha).1
  have hzero (n : ℕ) (hn : ¬ n + 1 ≤ w x) : Classical.choose ha n x = 0 :=
    le_antisymm (le_of_not_gt (fun h ↦ hn ((hf n x).2.mp h))) (hf n x).1
  have hij : ¬ i + 1 ≤ w x ∨ ¬ j + 1 ≤ w x := by omega
  rcases hij with hi | hj
  · simp [sandwichMatrixCoefficient, hzero i hi]
  · simp [sandwichMatrixCoefficient, hzero j hj]

/-- If [the norm distance from x to y is less than half of ε](hyp:hxy) and
[the norm distance from y to z is less than half of ε](hyp:hyz), then
[the norm distance from x to z is less than ε](goal). -/
-- @node: norm_sub_lt_of_two_half_approximations
lemma norm_sub_lt_of_two_half_approximations {E : Type*} [SeminormedAddCommGroup E]
    (x y z : E) (ε : ℝ) (hxy : ‖x - y‖ < ε / 2) (hyz : ‖y - z‖ < ε / 2) :
    ‖x - z‖ < ε := by
  calc
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := add_halves ε

/-- Suppose [a is a diagonal field with prescribed rank function w](hyp:ha),
[every set where w is at least n + 1 is open](hyp:hU), and
[ε is positive](hyp:hε). Then [there is a finite-dimensional complex star subalgebra
inside the hereditary algebra generated by a in which each of the finitely many fields
a times c at k times a has an approximant with norm error less than ε](goal). -/
-- @node: diagonalSandwiches_common_finiteDimensional_approximation
lemma diagonalSandwiches_common_finiteDimensional_approximation
    {κ : Type} [Fintype κ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (hU : ∀ n, IsOpen {x | n + 1 ≤ w x}) (c : κ → CompactOperatorFields X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : NonUnitalStarSubalgebra ℂ (CompactOperatorFields X),
      FiniteDimensional ℂ D ∧ D ≤ hereditaryAlgebra a ∧
        ∀ k, ∃ b : D, ‖a * c k * a - (b : CompactOperatorFields X)‖ < ε := by
  classical
  let f := Classical.choose ha
  have herr : ∀ᶠ N in atTop, ∀ k : κ,
      ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j) -
        a * c k * a‖ < ε / 2 := by
    apply Filter.eventually_all.mpr
    intro k
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (diagonalTruncation_sandwich_tendsto w ha (c k)))
        (ε / 2) (by positivity)
  have hex : ∃ N : ℕ, ∀ k : κ,
      ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j) -
        a * c k * a‖ < ε / 2 := Filter.Eventually.exists herr
  rcases hex with ⟨N, hN⟩
  let g : κ → (Fin N × Fin N) → C₀(X, ℂ) :=
    fun k p ↦ sandwichMatrixCoefficient f (c k) p.1 p.2
  let I : κ → (Fin N × Fin N) → ℕ := fun _ p ↦ p.1.val
  let J : κ → (Fin N × Fin N) → ℕ := fun _ p ↦ p.2.val
  have hUg : ∀ k p, IsOpen {x | max (I k p) (J k p) + 1 ≤ w x} :=
    fun k p ↦ hU (max (I k p) (J k p))
  have hzg : ∀ k p x, ¬ max (I k p) (J k p) + 1 ≤ w x → g k p x = 0 :=
    fun k p ↦ sandwichMatrixCoefficient_vanishes_off_rank_locus w ha (c k) p.1.val p.2.val
  have happD := matrixEntrySums_common_finiteDimensional_approximation
    (X := X) (κ := κ) (ι := Fin N × Fin N) w ha g I J hUg hzg (ε / 2)
      (show 0 < ε / 2 from half_pos hε)
  obtain ⟨D, hfd, hD, happ⟩ := happD
  refine ⟨D, hfd, hD, ?_⟩
  intro k
  obtain ⟨b, hb⟩ := happ k
  have heq : (∑ p : Fin N × Fin N, matrixEntryField (g k p) p.1 p.2) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j := by
    simp only [Fintype.sum_prod_type, g]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∑ j : Fin N,
      matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j)]
    apply Finset.sum_congr rfl
    intro i hi
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j) N
  rw [heq] at hb
  refine ⟨b, ?_⟩
  have hn := hN k
  rw [norm_sub_rev] at hn
  exact norm_sub_lt_of_two_half_approximations (a * c k * a)
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      matrixEntryField (sandwichMatrixCoefficient f (c k) i j) i j) b.1 ε hn hb

/-- If [a is self-adjoint](hyp:ha), then [the hereditary algebra generated by a consists
exactly of the norm closure of all elements a times c times a](goal). -/
-- @node: hereditaryAlgebra_coe_eq_closure_sandwiches
lemma hereditaryAlgebra_coe_eq_closure_sandwiches
    {A : Type*} [NonUnitalCStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    (hereditaryAlgebra a : Set A) = closure (Set.range fun c : A ↦ a * c * a) := by
  let S : NonUnitalStarSubalgebra ℂ A :=
    { carrier := Set.range fun c : A ↦ a * c * a
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, by noncomm_ring⟩
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c * a * a * d, by noncomm_ring⟩
      smul_mem' := by
        rintro r _ ⟨c, rfl⟩
        exact ⟨r • c, by simp only [mul_smul_comm, smul_mul_assoc]⟩
      star_mem' := by
        rintro _ ⟨c, rfl⟩
        exact ⟨star c, by simp only [star_mul, ha.star_eq, mul_assoc]⟩ }
  have heq : NonUnitalStarAlgebra.adjoin ℂ (Set.range fun c : A ↦ a * c * a) = S :=
    le_antisymm (NonUnitalStarAlgebra.adjoin_le (fun _ hx ↦ hx))
      (NonUnitalStarAlgebra.subset_adjoin ℂ _)
  change closure (↑(NonUnitalStarAlgebra.adjoin ℂ (Set.range fun c : A ↦ a * c * a)) :
    Set A) = _
  rw [heq]
  rfl

/-- If [a is a diagonal field with prescribed rank function w](hyp:ha),
[a is positive](hyp:hpos), and [every set where w is at least n + 1 is open](hyp:hU),
then [the hereditary algebra generated by a is approximately finite-dimensional](goal). -/
-- @node: diagonalHereditary_isAF_of_zeroDimensional
lemma diagonalHereditary_isAF_of_zeroDimensional
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (hpos : Positive a) (hU : ∀ n, IsOpen {x | n + 1 ≤ w x}) :
    IsAF (hereditaryAlgebra a) := by
  classical
  have hself : IsSelfAdjoint a := by
    let := CStarAlgebra.spectralOrder (CompactOperatorFields X)
    let := CStarAlgebra.spectralOrderedRing (CompactOperatorFields X)
    exact (show 0 ≤ a from hpos).isSelfAdjoint
  intro F ε hε
  have hdense (z : ↥F) :
      ∃ c : CompactOperatorFields X, ‖(z.1 : CompactOperatorFields X) - a * c * a‖ < ε / 2 := by
    have hz := z.1.2
    change (z.1 : CompactOperatorFields X) ∈
      (hereditaryAlgebra a : Set (CompactOperatorFields X)) at hz
    rw [hereditaryAlgebra_coe_eq_closure_sandwiches hself] at hz
    obtain ⟨y, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
    exact ⟨c, by simpa only [dist_eq_norm] using hc⟩
  let c : ↥F → CompactOperatorFields X := fun z ↦ Classical.choose (hdense z)
  have hc (z : ↥F) : ‖(z.1 : CompactOperatorFields X) - a * c z * a‖ < ε / 2 :=
    Classical.choose_spec (hdense z)
  have happD := diagonalSandwiches_common_finiteDimensional_approximation
    (X := X) (κ := ↥F) (a := a) w ha hU c (ε / 2) (half_pos hε)
  obtain ⟨D, hfd, hD, happ⟩ := happD
  let B := NonUnitalStarSubalgebra.comap
    (NonUnitalStarSubalgebraClass.subtype (hereditaryAlgebra a)) D
  let f : B →ₗ[ℂ] D :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ D := hfd
  refine ⟨B, FiniteDimensional.of_injective (K := ℂ) (V := B) (V₂ := D) f ?_, ?_⟩
  · intro b d hbd
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : D ↦ (t : CompactOperatorFields X)) hbd
  · intro z hz
    let k : ↥F := ⟨z, hz⟩
    obtain ⟨b, hb⟩ := happ k
    refine ⟨⟨⟨b.1, hD b.2⟩, b.2⟩, ?_⟩
    change ‖(z : CompactOperatorFields X) - b.1‖ < ε
    have hck := hc k
    exact norm_sub_lt_of_two_half_approximations (z : CompactOperatorFields X)
      (a * c k * a) b.1 ε hck hb

/-- Suppose [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX),
[w is lower semicontinuous and at least one everywhere](hyp:hw),
[X has a basis of sets that are both open and closed](hyp:hzeroDim),
[a is a diagonal field with prescribed rank function w](hyp:ha), and
[a is positive](hyp:hpos). Then [the hereditary algebra generated by a is approximately
finite-dimensional](goal). -/
-- @node: fellOne_diagonalHereditary_isAF
lemma fellOne_diagonalHereditary_isAF (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) (hzeroDim : FellOneZeroDimensional X)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a) (hpos : Positive a) :
    IsAF (hereditaryAlgebra a) := by
  have : LocallyCompactSpace X := hX.2.1
  have : T2Space X := hX.2.2.2
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hzeroDim
  apply diagonalHereditary_isAF_of_zeroDimensional w ha hpos
  intro n
  simpa only [Nat.succ_le_iff] using hw.2.isOpen n

/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX) and
[w is lower semicontinuous and at least one everywhere](hyp:hw), then
[there exists a positive diagonal compact-operator field with prescribed rank function w,
whose range closure at each x has Hilbert-space dimension w at x, and whose hereditary
algebra is approximately finite-dimensional whenever X has a basis of sets that are both
open and closed](goal). -/
-- @node: fellOne_positive_diagonal_field_prescribed_rank_isAF
lemma fellOne_positive_diagonal_field_prescribed_rank_isAF (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) :
    ∃ a : CompactOperatorFields X, Positive a ∧ IsDiagonalField X w a ∧
      (∀ x, Helpers.hilbertDimension
        ((LinearMap.range (a x).1.toLinearMap).topologicalClosure) = (w x : ℕ∞)) ∧
      (FellOneZeroDimensional X → IsAF (hereditaryAlgebra a)) := by
  obtain ⟨a, hpos, ha, hrank⟩ := fellOne_positive_diagonal_field_prescribed_rank w hX hw
  exact ⟨a, hpos, ha, hrank, fun hz ↦ fellOne_diagonalHereditary_isAF w hX hw hz ha hpos⟩

end Papers.LiminaryCharacterization20261113
