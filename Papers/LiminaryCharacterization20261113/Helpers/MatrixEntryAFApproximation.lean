module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCellAlgebras

/-! # Finite-dimensional approximation of hereditary matrix entries

Compact-open step approximants of one matrix coefficient lie in a finite-dimensional
cell algebra inside the hereditary diagonal algebra. This supplies the matrix-entry
case of the local AF approximation argument.
-/

public section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Papers.LiminaryCharacterization20261113

open Set
open scoped ZeroAtInfty
open Helpers.ContinuousField

variable {X : Type} [TopologicalSpace X]

/-- If [each cell in a finite family is compact](hyp:hV), [each is both open and
closed](hyp:hcl), [distinct cells are disjoint](hyp:hdis), and [the chosen row index](hyp:hi)
and [the chosen column index](hyp:hj) are below every cell's matrix size, then [the
single-entry field whose coefficient is the sum of arbitrary complex constants times
the cell indicators belongs to the associated matrix-block algebra](goal). -/
-- @node: compactOpenMatrixAlgebra_sum_entry_mem
lemma compactOpenMatrixAlgebra_sum_entry_mem {ι : Type} [Fintype ι]
    (V : ι → Set X) (hV : ∀ l, IsCompact (V l)) (hcl : ∀ l, IsClopen (V l))
    (n : ι → ℕ) (hdis : Pairwise (Function.onFun Disjoint V))
    (i j : ℕ) (hi : ∀ l, i < n l) (hj : ∀ l, j < n l) (c : ι → ℂ) :
    matrixEntryField (∑ l, c l • compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j ∈
      compactOpenMatrixAlgebra V hV hcl n hdis := by
  classical
  rw [matrixEntryField_sum]
  apply (compactOpenMatrixAlgebra V hV hcl n hdis).sum_mem
  intro l _
  exact compactOpenMatrixAlgebra_entry_mem V hV hcl n hdis l
    ⟨i, hi l⟩ ⟨j, hj l⟩ (c l)

/-- On a locally compact, Hausdorff, totally disconnected space, suppose [the
compact-operator field has nonnegative diagonal coefficients, positive exactly up to
the prescribed rank, with the prescribed geometric norm bounds](hyp:ha), [the locus
where the rank exceeds both chosen entry indices is open](hyp:hU), and [the continuous
scalar field vanishing at infinity is zero outside that locus](hyp:hzero). For
[any positive error tolerance](hyp:hε), [there is a finite-dimensional complex
subalgebra closed under adjoints, contained in the hereditary algebra of the diagonal
field, with an element approximating the chosen single-entry field within that
tolerance in the ambient operator-field norm](goal). -/
-- @node: matrixEntryField_finiteDimensional_approximation
lemma matrixEntryField_finiteDimensional_approximation
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : C₀(X, ℂ)) (i j : ℕ) (hU : IsOpen {x | max i j + 1 ≤ w x})
    (hzero : ∀ x, ¬ max i j + 1 ≤ w x → g x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : NonUnitalStarSubalgebra ℂ (CompactOperatorFields X),
      FiniteDimensional ℂ D ∧ D ≤ hereditaryAlgebra a ∧
        ∃ b : D, ‖matrixEntryField g i j - (b : CompactOperatorFields X)‖ < ε := by
  classical
  obtain ⟨N, V, hV, c, hdis, hVU, herr⟩ :=
    matrixEntryField_compactOpen_approximation g _ hU hzero i j ε hε
  let hcompact : ∀ l, IsCompact (V l) := fun l ↦ (hV l).1
  let hcl : ∀ l, IsClopen (V l) := fun l ↦ ⟨(hV l).1.isClosed, (hV l).2⟩
  let n : Fin N → ℕ := fun _ ↦ max i j + 1
  let D := compactOpenMatrixAlgebra V hcompact hcl n hdis
  have hmem : matrixEntryField
      (∑ l, c l • compactOpenIndicatorComplex (V l) (hcompact l) (hcl l)) i j ∈ D :=
    compactOpenMatrixAlgebra_sum_entry_mem V hcompact hcl n hdis i j
      (fun _ ↦ Nat.lt_succ_of_le (Nat.le_max_left i j))
      (fun _ ↦ Nat.lt_succ_of_le (Nat.le_max_right i j)) c
  refine ⟨D, compactOpenMatrixAlgebra_finiteDimensional V hcompact hcl n hdis,
    compactOpenMatrixAlgebra_le_hereditary V hcompact hcl n hdis w ha hVU,
    ⟨_, hmem⟩, ?_⟩
  exact herr

/-- On a locally compact, Hausdorff, totally disconnected space, suppose [the
compact-operator field has nonnegative diagonal coefficients, positive exactly up to
the prescribed rank, with the prescribed geometric norm bounds](hyp:ha), [the locus
where the rank exceeds both chosen entry indices is open](hyp:hU), and [the continuous
scalar field vanishing at infinity is zero outside that locus](hyp:hzero). For
[any positive error tolerance](hyp:hε), [the hereditary algebra of the diagonal field
contains a finite-dimensional complex subalgebra closed under adjoints and an element
of that subalgebra whose inclusion into the ambient field algebra approximates the
chosen single-entry field within that tolerance in norm](goal). -/
-- @node: matrixEntryField_hereditary_finiteDimensional_approximation
lemma matrixEntryField_hereditary_finiteDimensional_approximation
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : C₀(X, ℂ)) (i j : ℕ) (hU : IsOpen {x | max i j + 1 ≤ w x})
    (hzero : ∀ x, ¬ max i j + 1 ≤ w x → g x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : NonUnitalStarSubalgebra ℂ (hereditaryAlgebra a),
      FiniteDimensional ℂ B ∧ ∃ b : B,
        ‖matrixEntryField g i j - ((b : hereditaryAlgebra a) : CompactOperatorFields X)‖
          < ε := by
  obtain ⟨D, hfd, hD, b, herr⟩ :=
    matrixEntryField_finiteDimensional_approximation w ha g i j hU hzero ε hε
  let B := NonUnitalStarSubalgebra.comap
    (NonUnitalStarSubalgebraClass.subtype (hereditaryAlgebra a)) D
  let f : B →ₗ[ℂ] D :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ D := hfd
  refine ⟨B, FiniteDimensional.of_injective (K := ℂ) (V := B) (V₂ := D) f ?_,
    ⟨⟨b.1, hD b.2⟩, b.2⟩, herr⟩
  intro b c hbc
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun d : D ↦ (d : CompactOperatorFields X)) hbc

/-- Suppose [the space is nonempty, locally compact, second countable, and
Hausdorff](hyp:hX), [the natural-number rank function is lower semicontinuous and at
least one everywhere](hyp:hw), and [sets that are both open and closed form a basis](hyp:hzeroDim).
If [the compact-operator field has nonnegative diagonal coefficients, positive exactly
up to that rank, with the prescribed geometric norm bounds](hyp:ha), and [the continuous
scalar field vanishing at infinity is zero wherever the rank does not exceed both
chosen entry indices](hyp:hzero), then [for any positive error tolerance](hyp:hε)
[the hereditary algebra of the diagonal field contains a finite-dimensional complex
subalgebra closed under adjoints and an element approximating the chosen single-entry
field within that tolerance in the ambient operator-field norm](goal). -/
-- @node: fellOne_matrixEntry_finiteDimensional_approximation
lemma fellOne_matrixEntry_finiteDimensional_approximation (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) (hzeroDim : FellOneZeroDimensional X)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : C₀(X, ℂ)) (i j : ℕ)
    (hzero : ∀ x, ¬ max i j + 1 ≤ w x → g x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : NonUnitalStarSubalgebra ℂ (hereditaryAlgebra a),
      FiniteDimensional ℂ B ∧ ∃ b : B,
        ‖matrixEntryField g i j - ((b : hereditaryAlgebra a) : CompactOperatorFields X)‖
          < ε := by
  have : LocallyCompactSpace X := hX.2.1
  have : T2Space X := hX.2.2.2
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hzeroDim
  apply matrixEntryField_hereditary_finiteDimensional_approximation w ha g i j _ hzero ε hε
  simpa only [Nat.succ_le_iff] using hw.2.isOpen (max i j)

end Papers.LiminaryCharacterization20261113

