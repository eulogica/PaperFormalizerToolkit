module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixEntryAFApproximation

/-! # Common compact-open cells for finitely many matrix steps

Membership atoms refine every support simultaneously. On each atom the largest active
matrix size gives a finite matrix block within the appropriate hereditary rank locus.
-/

@[expose] public section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Papers.LiminaryCharacterization20261113

open Set
open scoped ZeroAtInfty Classical
open Helpers.ContinuousField

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- For [a finite index set](hyp:ι), [a space](hyp:X), [a family of subsets of that
space](hyp:V), and [a nonempty finite selection of indices](hyp:s), the
[membership cell](goal) consists of points belonging to exactly the selected subsets. -/
-- @node: compactOpenMembershipCell
noncomputable def compactOpenMembershipCell (V : ι → Set X)
    (s : {s : Finset ι // s.Nonempty}) : Set X :=
  {x | ∀ l, x ∈ V l ↔ l ∈ s.1}

-- @node: compactOpenMembershipCell_subset
/-- If [an index belongs to the selected membership pattern](hyp:hl), then
[the corresponding membership cell is contained in the subset with that index](goal). -/
lemma compactOpenMembershipCell_subset (V : ι → Set X)
    (s : {s : Finset ι // s.Nonempty}) {l : ι} (hl : l ∈ s.1) :
    compactOpenMembershipCell V s ⊆ V l := by
  intro x hx
  exact (hx l).mpr hl

-- @node: compactOpenMembershipCell_isClopen
/-- If [every subset in the finite family is both open and closed](hyp:hcl), then
[the cell for any nonempty membership pattern is both open and closed](goal). -/
lemma compactOpenMembershipCell_isClopen (V : ι → Set X)
    (hcl : ∀ l, IsClopen (V l)) (s : {s : Finset ι // s.Nonempty}) :
    IsClopen (compactOpenMembershipCell V s) := by
  classical
  have heq : compactOpenMembershipCell V s =
      ⋂ l, if l ∈ s.1 then V l else (V l)ᶜ := by
    ext x
    simp only [compactOpenMembershipCell, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx l
      split_ifs with hl
      · exact (hx l).mpr hl
      · exact fun h ↦ hl ((hx l).mp h)
    · intro hx l
      by_cases hl : l ∈ s.1
      · simpa only [hl, if_true, iff_true] using hx l
      · simpa only [hl, if_false, iff_false, mem_compl_iff] using hx l
  rw [heq]
  apply isClopen_iInter_of_finite
  intro l
  split_ifs
  · exact hcl l
  · exact (hcl l).compl

-- @node: compactOpenMembershipCell_isCompact
/-- If [every subset in the finite family is compact](hyp:hV) and
[each is both open and closed](hyp:hcl), then
[the cell for any nonempty membership pattern is compact](goal). -/
lemma compactOpenMembershipCell_isCompact (V : ι → Set X)
    (hV : ∀ l, IsCompact (V l)) (hcl : ∀ l, IsClopen (V l))
    (s : {s : Finset ι // s.Nonempty}) :
    IsCompact (compactOpenMembershipCell V s) := by
  obtain ⟨l, hl⟩ := s.2
  exact (hV l).of_isClosed_subset (compactOpenMembershipCell_isClopen V hcl s).1
    (compactOpenMembershipCell_subset V s hl)

-- @node: compactOpenMembershipCell_disjoint
/-- For any finite family of subsets,
[cells associated with distinct nonempty membership patterns are disjoint](goal). -/
lemma compactOpenMembershipCell_disjoint (V : ι → Set X) :
    Pairwise (Function.onFun Disjoint (compactOpenMembershipCell V)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro x hs ht
  apply hst
  apply Subtype.ext
  apply Finset.ext
  intro l
  exact (hs l).symm.trans (ht l)

/-- If [a point belongs to one subset in the family](hyp:hx), then
[it belongs to the cell of some nonempty membership pattern](goal). -/
-- @node: compactOpenMembershipCell_exists
lemma compactOpenMembershipCell_exists (V : ι → Set X) {x : X} {l : ι}
    (hx : x ∈ V l) :
    ∃ s : {s : Finset ι // s.Nonempty}, x ∈ compactOpenMembershipCell V s := by
  classical
  refine ⟨⟨Finset.univ.filter (fun k ↦ x ∈ V k), ?_⟩, ?_⟩
  · exact ⟨l, by simp [hx]⟩
  · intro k
    simp

/-- If [all subsets in the finite family are compact](hyp:hV) and
[both open and closed](hyp:hcl), then [the complex indicator of any one subset equals
the sum of the indicators of membership cells whose patterns contain its index](goal). -/
-- @node: compactOpenIndicatorComplex_membershipCells
lemma compactOpenIndicatorComplex_membershipCells (V : ι → Set X)
    (hV : ∀ l, IsCompact (V l)) (hcl : ∀ l, IsClopen (V l)) (l : ι) :
    compactOpenIndicatorComplex (V l) (hV l) (hcl l) =
      ∑ s : {s : Finset ι // s.Nonempty},
        (if l ∈ s.1 then (1 : ℂ) else 0) •
          compactOpenIndicatorComplex (compactOpenMembershipCell V s)
            (compactOpenMembershipCell_isCompact V hV hcl s)
            (compactOpenMembershipCell_isClopen V hcl s) := by
  classical
  ext x
  rw [c0Complex_sum_apply]
  simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ V l
  · obtain ⟨s, hs⟩ := compactOpenMembershipCell_exists V hx
    rw [Finset.sum_eq_single s]
    · simp [compactOpenIndicatorComplex_apply, hx, hs, (hs l).mp hx]
    · intro t _ hts
      have hxt : x ∉ compactOpenMembershipCell V t := fun ht ↦
        Set.disjoint_left.mp (compactOpenMembershipCell_disjoint V hts) ht hs
      simp [compactOpenIndicatorComplex_apply, hxt]
    · simp
  · rw [compactOpenIndicatorComplex_apply, if_neg hx]
    symm
    apply Finset.sum_eq_zero
    intro s _
    by_cases hl : l ∈ s.1
    · have hxs : x ∉ compactOpenMembershipCell V s := fun hs ↦ hx ((hs l).mpr hl)
      simp [compactOpenIndicatorComplex_apply, hxs]
    · simp [hl]


/-- Suppose [the finitely many supports are compact](hyp:hV) and
[both open and closed](hyp:hcl), [the operator field is diagonal with rank profile
given by the chosen weight](hyp:ha), and [on each support the weight is at least
its assigned matrix size](hyp:hVN). Then [one finite-dimensional complex star
subalgebra, contained in the hereditary algebra of that field, contains every
scalar multiple of every matrix unit supported on each support at its assigned size](goal). -/
-- @node: compactOpen_steps_common_finiteDimensional_subalgebra
lemma compactOpen_steps_common_finiteDimensional_subalgebra
    (V : ι → Set X) (hV : ∀ l, IsCompact (V l)) (hcl : ∀ l, IsClopen (V l))
    (n : ι → ℕ) (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (hVN : ∀ l, V l ⊆ {x | n l ≤ w x}) :
    ∃ D : NonUnitalStarSubalgebra ℂ (CompactOperatorFields X),
      FiniteDimensional ℂ D ∧ D ≤ hereditaryAlgebra a ∧
        ∀ (l : ι) (i j : Fin (n l)) (c : ℂ),
          matrixEntryField (c • compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j ∈ D := by
  classical
  let W := compactOpenMembershipCell V
  let hW := compactOpenMembershipCell_isCompact V hV hcl
  let hWcl := compactOpenMembershipCell_isClopen V hcl
  let m : {s : Finset ι // s.Nonempty} → ℕ := fun s ↦ s.1.sup n
  let hd := compactOpenMembershipCell_disjoint V
  let D := compactOpenMatrixAlgebra W hW hWcl m hd
  refine ⟨D, compactOpenMatrixAlgebra_finiteDimensional W hW hWcl m hd,
    compactOpenMatrixAlgebra_le_hereditary W hW hWcl m hd w ha ?_, ?_⟩
  · intro s x hx
    change s.1.sup n ≤ w x
    exact Finset.sup_le (fun l hl ↦ hVN l ((hx l).mpr hl))
  · intro l i j c
    rw [compactOpenIndicatorComplex_membershipCells V hV hcl l,
      Finset.smul_sum, matrixEntryField_sum]
    apply D.sum_mem
    intro s _
    by_cases hl : l ∈ s.1
    · simp only [if_pos hl, one_smul]
      have hn : n l ≤ m s := Finset.le_sup (f := n) hl
      exact compactOpenMatrixAlgebra_entry_mem W hW hWcl m hd s
        ⟨i, lt_of_lt_of_le i.isLt hn⟩ ⟨j, lt_of_lt_of_le j.isLt hn⟩ c
    · have hz : matrixEntryField
          (c • ((if l ∈ s.1 then (1 : ℂ) else 0) •
            compactOpenIndicatorComplex (W s) (hW s) (hWcl s))) i j = 0 := by
        ext x : 1
        apply Subtype.ext
        simp [matrixEntryField, hl]
      rw [hz]
      exact D.zero_mem


/-- Suppose [the operator field is diagonal with the chosen rank profile](hyp:ha),
[the locus where each pair of matrix indices fits below the rank is open](hyp:hU),
and [each coefficient function vanishes outside its corresponding locus](hyp:hzero).
For [a positive error tolerance](hyp:hε), [there is one finite-dimensional complex
star subalgebra contained in the field's hereditary algebra that approximates every
one of these matrix-entry fields in norm with error less than that tolerance](goal). -/
-- @node: matrixEntries_common_finiteDimensional_approximation
lemma matrixEntries_common_finiteDimensional_approximation
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : ι → C₀(X, ℂ)) (i j : ι → ℕ)
    (hU : ∀ k, IsOpen {x | max (i k) (j k) + 1 ≤ w x})
    (hzero : ∀ k x, ¬ max (i k) (j k) + 1 ≤ w x → g k x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : NonUnitalStarSubalgebra ℂ (CompactOperatorFields X),
      FiniteDimensional ℂ D ∧ D ≤ hereditaryAlgebra a ∧
        ∀ k, ∃ b : D, ‖matrixEntryField (g k) (i k) (j k) -
          (b : CompactOperatorFields X)‖ < ε := by
  classical
  choose N V hV c hdis hVU herr using fun k ↦
    matrixEntryField_compactOpen_approximation (g k) _ (hU k) (hzero k) (i k) (j k) ε hε
  let W : (Σ k, Fin (N k)) → Set X := fun p ↦ V p.1 p.2
  let hW : ∀ p, IsCompact (W p) := fun p ↦ (hV p.1 p.2).1
  let hWcl : ∀ p, IsClopen (W p) := fun p ↦
    ⟨(hV p.1 p.2).1.isClosed, (hV p.1 p.2).2⟩
  let n : (Σ k, Fin (N k)) → ℕ := fun p ↦ max (i p.1) (j p.1) + 1
  obtain ⟨D, hfd, hD, hmem⟩ :=
    compactOpen_steps_common_finiteDimensional_subalgebra W hW hWcl n w ha
      (fun p ↦ hVU p.1 p.2)
  refine ⟨D, hfd, hD, ?_⟩
  intro k
  have hb : matrixEntryField
      (∑ l, c k l • compactOpenIndicatorComplex (V k l) (hV k l).1
        ⟨(hV k l).1.isClosed, (hV k l).2⟩) (i k) (j k) ∈ D := by
    rw [matrixEntryField_sum]
    apply D.sum_mem
    intro l _
    exact hmem ⟨k, l⟩ ⟨i k, Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩
      ⟨j k, Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩ (c k l)
  exact ⟨⟨_, hb⟩, herr k⟩

/-- Assume [the operator field is diagonal with the prescribed rank profile](hyp:ha),
[each matrix entry's admissible rank locus is open](hyp:hU), and
[each coefficient vanishes off its admissible locus](hyp:hzero). Given
[a positive tolerance](hyp:hε), [a single finite-dimensional complex star subalgebra
of the hereditary algebra provides approximants to all the matrix-entry fields,
each with ambient operator norm error less than that tolerance](goal). -/
-- @node: matrixEntries_hereditary_common_finiteDimensional_approximation
lemma matrixEntries_hereditary_common_finiteDimensional_approximation
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : ι → C₀(X, ℂ)) (i j : ι → ℕ)
    (hU : ∀ k, IsOpen {x | max (i k) (j k) + 1 ≤ w x})
    (hzero : ∀ k x, ¬ max (i k) (j k) + 1 ≤ w x → g k x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : NonUnitalStarSubalgebra ℂ (hereditaryAlgebra a),
      FiniteDimensional ℂ B ∧ ∀ k, ∃ b : B,
        ‖matrixEntryField (g k) (i k) (j k) -
          ((b : hereditaryAlgebra a) : CompactOperatorFields X)‖ < ε := by
  obtain ⟨D, hfd, hD, happ⟩ :=
    matrixEntries_common_finiteDimensional_approximation w ha g i j hU hzero ε hε
  choose b hb using happ
  let B := NonUnitalStarSubalgebra.comap
    (NonUnitalStarSubalgebraClass.subtype (hereditaryAlgebra a)) D
  let f : B →ₗ[ℂ] D :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ D := hfd
  refine ⟨B, FiniteDimensional.of_injective (K := ℂ) (V := B) (V₂ := D) f ?_, ?_⟩
  · intro b c hbc
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun d : D ↦ (d : CompactOperatorFields X)) hbc
  · intro k
    exact ⟨⟨⟨(b k).1, hD (b k).2⟩, (b k).2⟩, hb k⟩

/-- Assume [the base space is nonempty, locally compact, second countable, and
Hausdorff](hyp:hX), [the natural-number-valued weight is at least one everywhere
and is lower semicontinuous](hyp:hw),
[the space has a basis of sets that are both open and closed](hyp:hzeroDim), and
[the operator field is diagonal with that weight as its rank profile](hyp:ha).
If [each coefficient vanishes where its matrix indices exceed the available
rank](hyp:hzero), then for [any positive tolerance](hyp:hε),
[one finite-dimensional complex star subalgebra of the hereditary algebra
approximates all the matrix-entry fields within that tolerance in norm](goal). -/
-- @node: fellOne_matrixEntries_common_finiteDimensional_approximation
lemma fellOne_matrixEntries_common_finiteDimensional_approximation
    (w : X → ℕ) (hX : FellOneSpace X) (hw : FellOneFunction X w)
    (hzeroDim : FellOneZeroDimensional X) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (g : ι → C₀(X, ℂ)) (i j : ι → ℕ)
    (hzero : ∀ k x, ¬ max (i k) (j k) + 1 ≤ w x → g k x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : NonUnitalStarSubalgebra ℂ (hereditaryAlgebra a),
      FiniteDimensional ℂ B ∧ ∀ k, ∃ b : B,
        ‖matrixEntryField (g k) (i k) (j k) -
          ((b : hereditaryAlgebra a) : CompactOperatorFields X)‖ < ε := by
  have : LocallyCompactSpace X := hX.2.1
  have : T2Space X := hX.2.2.2
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hzeroDim
  apply matrixEntries_hereditary_common_finiteDimensional_approximation w ha g i j _
    hzero ε hε
  intro k
  simpa only [Nat.succ_le_iff] using hw.2.isOpen (max (i k) (j k))


/-- Suppose [the operator field is diagonal with the chosen rank profile](hyp:ha),
[each matrix entry's admissible rank locus is open](hyp:hU), and
[each coefficient vanishes outside its admissible locus](hyp:hzero). For
[any positive tolerance](hyp:hε), [one finite-dimensional complex star subalgebra
contained in the hereditary algebra approximates each of the finitely many finite
sums of matrix-entry fields with norm error less than that tolerance](goal). -/
-- @node: matrixEntrySums_common_finiteDimensional_approximation
lemma matrixEntrySums_common_finiteDimensional_approximation
    {κ : Type} [Fintype κ]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : κ → ι → C₀(X, ℂ)) (i j : κ → ι → ℕ)
    (hU : ∀ k l, IsOpen {x | max (i k l) (j k l) + 1 ≤ w x})
    (hzero : ∀ k l x, ¬ max (i k l) (j k l) + 1 ≤ w x → g k l x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : NonUnitalStarSubalgebra ℂ (CompactOperatorFields X),
      FiniteDimensional ℂ D ∧ D ≤ hereditaryAlgebra a ∧
        ∀ k, ∃ b : D, ‖(∑ l, matrixEntryField (g k l) (i k l) (j k l)) -
          (b : CompactOperatorFields X)‖ < ε := by
  classical
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D, hfd, hD, happ⟩ := matrixEntries_common_finiteDimensional_approximation w ha
    (fun p : κ × ι ↦ g p.1 p.2) (fun p ↦ i p.1 p.2) (fun p ↦ j p.1 p.2)
    (fun p ↦ hU p.1 p.2) (fun p ↦ hzero p.1 p.2) δ hδ
  choose b hb using happ
  refine ⟨D, hfd, hD, ?_⟩
  intro k
  have hmem : (∑ l, (b (k, l) : CompactOperatorFields X)) ∈ D :=
    D.sum_mem (fun l _ ↦ (b (k, l)).2)
  refine ⟨⟨_, hmem⟩, ?_⟩
  change ‖(∑ l, matrixEntryField (g k l) (i k l) (j k l)) -
    ∑ l, (b (k, l) : CompactOperatorFields X)‖ < ε
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ l, (matrixEntryField (g k l) (i k l) (j k l) -
        (b (k, l) : CompactOperatorFields X))‖ ≤
        ∑ l, ‖matrixEntryField (g k l) (i k l) (j k l) -
          (b (k, l) : CompactOperatorFields X)‖ := norm_sum_le _ _
    _ ≤ ∑ _l : ι, δ := Finset.sum_le_sum (fun l _ ↦ (hb (k, l)).le)
    _ = (Fintype.card ι : ℝ) * δ := by simp
    _ < ε := by
      have heq : δ * ((Fintype.card ι : ℝ) + 1) = ε := by
        exact div_mul_cancel₀ ε (by positivity)
      nlinarith

end Papers.LiminaryCharacterization20261113




