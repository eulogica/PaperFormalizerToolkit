module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateTruthTable
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeCounterexamples

/-!
# Validity of raw coordinate-code reals

The local truth tests characterize precisely when a raw real is a
coordinate code. Each cell is defined by the root-one test, so the
proof does not select a denotation separately for every cell.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set

/-- Every numbered cell tree has no infinite active branch. -/
def CoordinateTreesValid (code : ℕ → ℕ) : Prop :=
  ∀ (n k : ℕ) (b : ℕ → ℕ), ¬ InfiniteBranchFrom (labelsOfReal (coordinateSlice code n k)) [] b

/-- A raw real can be interpreted as a coordinate code exactly when its
cell trees are valid and no row failure has a truth-table witness. -/
theorem exists_coordinateCode_iff_valid_no_truthFailure {X : Type*}
    (g : ℕ → Set X) (code : ℕ → ℕ) :
    (∃ c : CoordinateCode g, c.real = code) ↔
      CoordinateTreesValid code ∧
        ¬ ∃ (x : X) (t : ℕ → ℕ) (n : ℕ),
          CoordinateTruthTable g code x t ∧ CoordinateRowFailure t n := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, (coordinatePartitions_iff_no_truthFailure c.denotes).mp c.partition⟩
    intro n k b
    have h := (exists_represents_iff_forall_not_infiniteBranch g (coordinateSlice c.real n k)).mp
      ⟨c.cell n k, c.denotes n k⟩
    exact h b
  · rintro ⟨hValid, hNo⟩
    let cells (n k : ℕ) : Set X := {x | ∃ v : ℕ → ℕ,
      TruthAssignment (labelsOfReal (coordinateSlice code n k)) (fun i => x ∈ g i) [] v ∧
        labelsOfReal v [] = 1}
    have hCells (n k : ℕ) : Represents g (coordinateSlice code n k) (cells n k) := by
      obtain ⟨S, hS⟩ := (exists_represents_iff_forall_not_infiniteBranch g (coordinateSlice code n k)).mpr
        (hValid n k)
      have hEq : cells n k = S := by
        ext x
        exact (hS.mem_iff_exists_truthAssignment x).symm
      rw [hEq]
      exact hS
    exact ⟨⟨code, cells, hCells, (coordinatePartitions_iff_no_truthFailure hCells).mpr hNo⟩, rfl⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
