module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticSlices
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticGenerators
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticBranches
public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateValidity

/-!
# Arithmetic formulas for indexed coordinate tests

The table and branch tests quantify over cell indices inside the
number formula. The truth table, input, output, and proposed branch
are named real parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

universe u

variable {ρ : Type u}

inductive TableReal where
  | code
  | truth
  | point

def tableInputs (code truth point : ρ) : TableReal → CellInput ρ
  | .code => .slice code
  | .truth => .slice truth
  | .point => .whole point

/-- Check one truth assignment using the two in-scope cell indices. -/
def cellTruthFormula (code truth point : ρ) : Formula ρ 2 :=
  formulaAtCell (tableInputs code truth point)
    (truthAssignmentFormula TableReal.code TableReal.truth
      (coordinateMembershipFormula TableReal.point (level (Fin.last 1))))

theorem holds_cellTruthFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ)
    (xs : Fin 2 → ℕ) :
    Holds reals (cellTruthFormula code truth point) xs ↔
      TruthAssignment (labelsOfReal (coordinateSlice (reals code) (xs 0) (xs 1)))
        (fun i => reals point ∈ baireGenerator i) []
        (coordinateSlice (reals truth) (xs 0) (xs 1)) := by
  rw [cellTruthFormula, holds_formulaAtCell]
  have hEmpty : (xs ∘ (Fin.natAdd 2 : Fin 0 → Fin 2)) = Fin.elim0 := Subsingleton.elim _ _
  rw [hEmpty, holds_baireTruthAssignmentFormula] <;> rfl

/-- Check the packed truth table at every cell. -/
def coordinateTruthTableFormula (code truth point : ρ) : Formula ρ 0 :=
  .all (.all (cellTruthFormula code truth point))

theorem holds_coordinateTruthTableFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ) :
    Holds reals (coordinateTruthTableFormula code truth point) Fin.elim0 ↔
      CoordinateTruthTable baireGenerator (reals code) (reals point) (reals truth) := by
  have hLast : (1 : Fin 2) = Fin.last 1 := rfl
  simp only [coordinateTruthTableFormula, holds_all, Fin.snoc_zero, holds_cellTruthFormula,
    Fin.snoc_apply_zero, hLast, Fin.snoc_last, CoordinateTruthTable]

/-- The same table applies to a representative in a Baire subtype. -/
theorem holds_carrierCoordinateTruthTableFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ)
    {S : Set (ℕ → ℕ)} (x : S) (hx : reals point = x.val) :
    Holds reals (coordinateTruthTableFormula code truth point) Fin.elim0 ↔
      CoordinateTruthTable (baireCarrierGenerator S) (reals code) x (reals truth) := by
  rw [holds_coordinateTruthTableFormula, hx] <;> rfl

def branchInputs (code branch : ρ) : Bool → CellInput ρ
  | false => .slice code
  | true => .whole branch

def cellBranchFormula (code branch : ρ) : Formula ρ 2 :=
  formulaAtCell (branchInputs code branch) (infiniteBranchFormula false true)

theorem holds_cellBranchFormula (reals : ρ → ℕ → ℕ) (code branch : ρ) (xs : Fin 2 → ℕ) :
    Holds reals (cellBranchFormula code branch) xs ↔
      InfiniteBranchFrom (labelsOfReal (coordinateSlice (reals code) (xs 0) (xs 1)))
        [] (reals branch) := by
  rw [cellBranchFormula, holds_formulaAtCell]
  have hEmpty : (xs ∘ (Fin.natAdd 2 : Fin 0 → Fin 2)) = Fin.elim0 := Subsingleton.elim _ _
  rw [hEmpty, holds_infiniteBranchFormula] <;> rfl

/-- Test whether the proposed branch occurs in some coordinate cell. -/
def coordinateBranchFormula (code branch : ρ) : Formula ρ 0 :=
  (cellBranchFormula code branch).ex.ex

theorem holds_coordinateBranchFormula (reals : ρ → ℕ → ℕ) (code branch : ρ) :
    Holds reals (coordinateBranchFormula code branch) Fin.elim0 ↔
      ∃ row cell : ℕ,
        InfiniteBranchFrom (labelsOfReal (coordinateSlice (reals code) row cell)) [] (reals branch) := by
  have hLast : (1 : Fin 2) = Fin.last 1 := rfl
  simp only [coordinateBranchFormula, holds_ex, Fin.snoc_zero, holds_cellBranchFormula,
    Fin.snoc_apply_zero, hLast, Fin.snoc_last]

/-- Validity of the whole coordinate code excludes every real satisfying
the arithmetic coordinate-branch formula. -/
theorem coordinateTreesValid_iff_forall_not_holds (code : ℕ → ℕ) :
    CoordinateTreesValid code ↔
      ∀ branch : ℕ → ℕ,
        ¬ Holds (fun which : Bool => if which then branch else code)
          (coordinateBranchFormula false true) Fin.elim0 := by
  simp only [holds_coordinateBranchFormula, Bool.false_eq_true, if_false, if_true,
    CoordinateTreesValid]
  constructor
  · intro h branch
    rintro ⟨row, cell, hBranch⟩
    exact h row cell branch hBranch
  · intro h row cell branch hBranch
    exact h branch ⟨row, cell, hBranch⟩

variable {n : ℕ}

def rootBitTerm (truth : ρ) (row cell : Term ρ n) : Term ρ n :=
  read truth (coordinateIndex row cell (number (Encodable.encode ([] : Address))))

@[simp] theorem eval_rootBitTerm (reals : ρ → ℕ → ℕ) (truth : ρ)
    (row cell : Term ρ n) (xs : Fin n → ℕ) :
    eval reals (rootBitTerm truth row cell) xs =
      coordinateRootBit (reals truth) (eval reals row xs) (eval reals cell xs) := by
  simp only [rootBitTerm, eval_read, eval_coordinateIndex, eval_number, coordinateRootBit,
    labelsOfReal, coordinateSlice]

theorem holds_not (reals : ρ → ℕ → ℕ) (φ : Formula ρ n) (xs : Fin n → ℕ) :
    Holds reals φ.not xs ↔ ¬ Holds reals φ xs := Iff.rfl

/-- Test a missing value or a pair of distinct occupied cells in the
row stored at level zero. -/
def rowFailureFormula (truth : ρ) : Formula ρ 1 :=
  let row : Term ρ 2 := level ((0 : Fin 1).castSucc)
  let cell : Term ρ 2 := level (Fin.last 1)
  let sameRow : Term ρ 3 := level ((0 : Fin 1).castSucc.castSucc)
  let first : Term ρ 3 := level ((Fin.last 1).castSucc)
  let second : Term ρ 3 := level (Fin.last 2)
  let collision : Formula ρ 3 :=
    (FirstOrder.Language.BoundedFormula.equal first second).not ⊓
      (FirstOrder.Language.BoundedFormula.equal (rootBitTerm truth sameRow first) (number 1) ⊓
        FirstOrder.Language.BoundedFormula.equal (rootBitTerm truth sameRow second) (number 1))
  .all (.equal (rootBitTerm truth row cell) (number 0)) ⊔ collision.ex.ex

theorem holds_rowFailureFormula (reals : ρ → ℕ → ℕ) (truth : ρ) (row : ℕ) :
    Holds reals (rowFailureFormula truth) (fun _ => row) ↔
      CoordinateRowFailure (reals truth) row := by
  simp only [rowFailureFormula, holds_sup, holds_all, holds_ex, holds_equal, holds_inf,
    holds_not, eval_rootBitTerm, eval_level, eval_number, Fin.snoc_castSucc, Fin.snoc_last,
    CoordinateRowFailure]

/-- Check that the candidate output selects an occupied cell in each row. -/
def coordinateReadingFormula (truth output : ρ) : Formula ρ 0 :=
  let row : Term ρ 1 := level (Fin.last 0)
  .all (.equal (rootBitTerm truth row (read output row)) (number 1))

theorem holds_coordinateReadingFormula (reals : ρ → ℕ → ℕ) (truth output : ρ) :
    Holds reals (coordinateReadingFormula truth output) Fin.elim0 ↔
      ReadsCoordinates (reals truth) (reals output) := by
  simp only [coordinateReadingFormula, holds_all, holds_equal, eval_rootBitTerm, eval_level,
    eval_read, eval_number, Fin.snoc_last, ReadsCoordinates]

/-- Check an entire truth table and a row in it that fails the partition test. -/
def tableRowCounterexampleFormula (code truth point : ρ) : Formula ρ 0 :=
  coordinateTruthTableFormula code truth point ⊓ (rowFailureFormula truth).ex

theorem holds_tableRowCounterexampleFormula (reals : ρ → ℕ → ℕ) (code truth point : ρ) :
    Holds reals (tableRowCounterexampleFormula code truth point) Fin.elim0 ↔
      ∃ row : ℕ, CoordinateTruthTable baireGenerator (reals code) (reals point) (reals truth) ∧
        CoordinateRowFailure (reals truth) row := by
  simp only [tableRowCounterexampleFormula, holds_inf, holds_ex, Fin.snoc_zero,
    holds_coordinateTruthTableFormula, holds_rowFailureFormula]
  constructor
  · rintro ⟨hTable, row, hRow⟩
    exact ⟨row, hTable, hRow⟩
  · rintro ⟨row, hTable, hRow⟩
    exact ⟨hTable, row, hRow⟩

/-- Check both the submitted truth table and the submitted reading of it. -/
def tableReadingFormula (code truth point output : ρ) : Formula ρ 0 :=
  coordinateTruthTableFormula code truth point ⊓ coordinateReadingFormula truth output

theorem holds_tableReadingFormula (reals : ρ → ℕ → ℕ) (code truth point output : ρ) :
    Holds reals (tableReadingFormula code truth point output) Fin.elim0 ↔
      CoordinateTruthTable baireGenerator (reals code) (reals point) (reals truth) ∧
        ReadsCoordinates (reals truth) (reals output) := by
  simp only [tableReadingFormula, holds_inf, holds_coordinateTruthTableFormula,
    holds_coordinateReadingFormula]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
