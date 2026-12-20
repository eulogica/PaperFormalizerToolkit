module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateCode
public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeTruthAssignment

/-!
# Truth tables for coordinate partitions

A single real holds the truth assignment for each cell of a coordinate
code, at one input point. Missing and conflicting coordinate values,
and failures of range containment, then have explicit real witnesses.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set

/-- A real storing a truth assignment for every coordinate cell. -/
def CoordinateTruthTable {X : Type*} (g : ℕ → Set X) (code : ℕ → ℕ)
    (x : X) (table : ℕ → ℕ) : Prop :=
  ∀ n k, TruthAssignment (labelsOfReal (coordinateSlice code n k))
    (fun i => x ∈ g i) [] (coordinateSlice table n k)

/-- Read the root bit for a cell in a truth table. -/
def coordinateRootBit (table : ℕ → ℕ) (n k : ℕ) : ℕ :=
  labelsOfReal (coordinateSlice table n k) []

/-- All cells can be evaluated by packing instances of one uniform
truth-real construction. -/
theorem exists_coordinateTruthTable {X : Type*} {g : ℕ → Set X} {code : ℕ → ℕ}
    {cells : ℕ → ℕ → Set X} (hCells : ∀ n k, Represents g (coordinateSlice code n k) (cells n k))
    (x : X) : ∃ t : ℕ → ℕ, CoordinateTruthTable g code x t := by
  obtain ⟨witness, hw⟩ := exists_uniformTruthReal g
  refine ⟨packCoordinateSlices (fun n k => witness (labelsOfReal (coordinateSlice code n k)) x), ?_⟩
  intro n k
  rw [coordinateSlice_packCoordinateSlices]
  exact hw _ [] _ (hCells n k).2 x

theorem coordinateRootBit_one_iff {X : Type*} {g : ℕ → Set X} {code t : ℕ → ℕ}
    {x : X} {n k : ℕ} {S : Set X} (ht : CoordinateTruthTable g code x t)
    (hS : Represents g (coordinateSlice code n k) S) :
    coordinateRootBit t n k = 1 ↔ x ∈ S :=
  hS.2.truthAssignment_iff_mem (ht n k) .root

theorem coordinateRootBit_zero_iff {X : Type*} {g : ℕ → Set X} {code t : ℕ → ℕ}
    {x : X} {n k : ℕ} {S : Set X} (ht : CoordinateTruthTable g code x t)
    (hS : Represents g (coordinateSlice code n k) S) :
    coordinateRootBit t n k = 0 ↔ x ∉ S := by
  have hOne := coordinateRootBit_one_iff ht hS
  have hBit : coordinateRootBit t n k = 0 ∨ coordinateRootBit t n k = 1 :=
    (ht n k [] .root).bit
  constructor
  · intro hZero hx
    exact (by decide : (0 : ℕ) ≠ 1) (hZero.symm.trans (hOne.mpr hx))
  · intro hNot
    rcases hBit with h0 | h1
    · exact h0
    · exact (hNot (hOne.mp h1)).elim

/-- A row fails the partition condition when it has no occupied cell
or has two distinct occupied cells. -/
def CoordinateRowFailure (t : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, coordinateRootBit t n k = 0) ∨
    ∃ j k, j ≠ k ∧ coordinateRootBit t n j = 1 ∧ coordinateRootBit t n k = 1

/-- Failure of the coordinate partition condition is witnessed by one
input point, a single truth-table real, and a coordinate index. -/
theorem coordinatePartitions_iff_no_truthFailure {X : Type*} {g : ℕ → Set X}
    {code : ℕ → ℕ} {cells : ℕ → ℕ → Set X}
    (hCells : ∀ n k, Represents g (coordinateSlice code n k) (cells n k)) :
    (∀ (x : X) n, ∃! k : ℕ, x ∈ cells n k) ↔
      ¬ ∃ (x : X) (t : ℕ → ℕ) (n : ℕ),
        CoordinateTruthTable g code x t ∧ CoordinateRowFailure t n := by
  classical
  constructor
  · intro hP
    rintro ⟨x, t, n, ht, hFail⟩
    rcases hFail with hEmpty | ⟨j, k, hNe, hj, hk⟩
    · obtain ⟨k, hk, _⟩ := hP x n
      have hOne := (coordinateRootBit_one_iff ht (hCells n k)).mpr hk
      exact (by decide : (0 : ℕ) ≠ 1) ((hEmpty k).symm.trans hOne)
    · exact hNe ((hP x n).unique
        ((coordinateRootBit_one_iff ht (hCells n j)).mp hj)
        ((coordinateRootBit_one_iff ht (hCells n k)).mp hk))
  · intro hNo x n
    obtain ⟨t, ht⟩ := exists_coordinateTruthTable hCells x
    by_cases h : ∃ k, x ∈ cells n k
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, hk, ?_⟩
      intro j hj
      by_contra hNe
      exact hNo ⟨x, t, n, ht, Or.inr ⟨j, k, hNe,
        (coordinateRootBit_one_iff ht (hCells n j)).mpr hj,
        (coordinateRootBit_one_iff ht (hCells n k)).mpr hk⟩⟩
    · exact (hNo ⟨x, t, n, ht, Or.inl fun k =>
        (coordinateRootBit_zero_iff ht (hCells n k)).mpr (fun hk => h ⟨k, hk⟩)⟩).elim

/-- A candidate output reads the occupied cell in every row. -/
def ReadsCoordinates (t y : ℕ → ℕ) : Prop :=
  ∀ n, coordinateRootBit t n (y n) = 1

namespace CoordinateCode

variable {X : Type*} {g : ℕ → Set X} (c : CoordinateCode g)

/-- A decoded output is characterized by one real truth table. -/
theorem decode_eq_iff_exists_truthTable (x : X) (y : ℕ → ℕ) :
    c.decode x = y ↔ ∃ t : ℕ → ℕ, CoordinateTruthTable g c.real x t ∧ ReadsCoordinates t y := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_coordinateTruthTable c.denotes x
    refine ⟨t, ht, fun n => ?_⟩
    exact (coordinateRootBit_one_iff ht (c.denotes n (y n))).mpr
      ((c.mem_cell_iff_decode_eq x n (y n)).mpr (congrFun h n))
  · rintro ⟨t, ht, hy⟩
    funext n
    exact (c.mem_cell_iff_decode_eq x n (y n)).mp
      ((coordinateRootBit_one_iff ht (c.denotes n (y n))).mp (hy n))

/-- Failure of range containment in a coded Baire set is witnessed
by an input, its output, and two truth reals. -/
theorem mapsTo_iff_no_truthCounterexample
    {h : ℕ → Set (ℕ → ℕ)} {r : ℕ → ℕ} {Y : Set (ℕ → ℕ)} (hY : Represents h r Y) :
    (∀ x, c.decode x ∈ Y) ↔
      ¬ ∃ (x : X) (y t v : ℕ → ℕ),
        CoordinateTruthTable g c.real x t ∧ ReadsCoordinates t y ∧
        TruthAssignment (labelsOfReal r) (fun n => y ∈ h n) [] v ∧
        labelsOfReal v [] = 0 := by
  classical
  constructor
  · intro hRange
    rintro ⟨x, y, t, v, ht, hy, hv, h0⟩
    have he := (c.decode_eq_iff_exists_truthTable x y).mpr ⟨t, ht, hy⟩
    exact ((hY.not_mem_iff_exists_truthAssignment y).mpr ⟨v, hv, h0⟩) (he ▸ hRange x)
  · intro hNo x
    by_contra hx
    obtain ⟨t, ht, hReads⟩ := (c.decode_eq_iff_exists_truthTable x (c.decode x)).mp rfl
    obtain ⟨v, hv, h0⟩ := (hY.not_mem_iff_exists_truthAssignment (c.decode x)).mp hx
    exact hNo ⟨x, c.decode x, t, v, ht, hReads, hv, h0⟩

end CoordinateCode

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
