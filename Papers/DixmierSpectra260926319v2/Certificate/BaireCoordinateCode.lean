module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
import Mathlib.Tactic.Choose

/-!
# Baire-space maps coded by coordinate partitions

One real contains the set codes for all coordinate cells. A partition
at each coordinate determines a unique point of Baire space. This is the
map coding used in the coded-embedding lemma, where the map is given by
its coordinate partitions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set MeasurableSpace

/-- The set code for the cell specifying value `k` at coordinate `n`. -/
def coordinateSlice (r : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ :=
  fun j => r (Encodable.encode (n, k, j))

/-- Store all coordinate-cell codes in a single real. -/
def packCoordinateSlices (r : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ :=
  fun j => ((Encodable.decode (α := ℕ × ℕ × ℕ) j).map fun p => r p.1 p.2.1 p.2.2).getD 0

@[simp] theorem coordinateSlice_packCoordinateSlices (r : ℕ → ℕ → ℕ → ℕ) (n k : ℕ) :
    coordinateSlice (packCoordinateSlices r) n k = r n k := by
  funext j
  simp [coordinateSlice, packCoordinateSlices, Encodable.encodek]

/-- A real with a denotation for every cell and a partition at every output coordinate. -/
structure CoordinateCode {X : Type*} (generators : ℕ → Set X) where
  real : ℕ → ℕ
  cell : ℕ → ℕ → Set X
  denotes : ∀ n k, Represents generators (coordinateSlice real n k) (cell n k)
  partition : ∀ (x : X) (n : ℕ), ∃! k : ℕ, x ∈ cell n k

namespace CoordinateCode

variable {X : Type*} {g : ℕ → Set X}

/-- Read the unique value in each coordinate partition. -/
noncomputable def decode (c : CoordinateCode g) (x : X) (n : ℕ) : ℕ :=
  Classical.choose (c.partition x n).exists

theorem decode_mem_cell (c : CoordinateCode g) (x : X) (n : ℕ) :
    x ∈ c.cell n (c.decode x n) :=
  Classical.choose_spec (c.partition x n).exists

/-- The decoded coordinate is characterized by the cell containing the input. -/
theorem mem_cell_iff_decode_eq (c : CoordinateCode g) (x : X) (n k : ℕ) :
    x ∈ c.cell n k ↔ c.decode x n = k := by
  constructor
  · intro hk
    exact (c.partition x n).unique (c.decode_mem_cell x n) hk
  · intro h
    rw [← h]
    exact c.decode_mem_cell x n

/-- The decoded function is measurable for the given ambient sigma-algebra
whenever the numbered generators are measurable. -/
theorem measurable_decode [MeasurableSpace X] (c : CoordinateCode g)
    (hGenerators : ∀ n, MeasurableSet (g n)) : Measurable c.decode := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_to_countable'
  intro k
  have hCell : (fun x => c.decode x n) ⁻¹' {k} = c.cell n k := by
    ext x
    exact (c.mem_cell_iff_decode_eq x n k).symm
  rw [hCell]
  exact (c.denotes n k).measurableSet hGenerators

/-- If the coded output lands in a specified subtype of Baire space,
it gives a map into that subtype. -/
noncomputable def decodeInto (c : CoordinateCode g) {Y : Set (ℕ → ℕ)}
    (hRange : ∀ x, c.decode x ∈ Y) : X → Y :=
  fun x => ⟨c.decode x, hRange x⟩

/-- Restricting the codomain gives a measurable map for the induced sigma-algebra. -/
theorem measurable_decodeInto [MeasurableSpace X] (c : CoordinateCode g)
    (hGenerators : ∀ n, MeasurableSet (g n)) {Y : Set (ℕ → ℕ)}
    (hRange : ∀ x, c.decode x ∈ Y) : Measurable (c.decodeInto hRange) :=
  (c.measurable_decode hGenerators).subtype_mk (h := hRange)

/-- A shared real gives equal decoded outputs at points that agree on
all numbered generators, whenever both coordinate interpretations exist. -/
theorem decode_eq_of_generatorAgreement (c : CoordinateCode g)
    {X' : Type*} {g' : ℕ → Set X'} (d : CoordinateCode g') (hReal : c.real = d.real)
    {x : X} {y : X'} (hGenerators : ∀ n, x ∈ g n ↔ y ∈ g' n) :
    c.decode x = d.decode y := by
  funext n
  let k := c.decode x n
  have hDenotes : Represents g' (coordinateSlice c.real n k) (d.cell n k) := by
    rw [hReal]
    exact d.denotes n k
  have hAgree : x ∈ c.cell n k ↔ y ∈ d.cell n k :=
    (c.denotes n k).2.mem_iff_of_generatorAgreement hGenerators hDenotes.2
  exact ((d.mem_cell_iff_decode_eq y n k).mp (hAgree.mp (c.decode_mem_cell x n))).symm

/-- In the ambient Lean universe every measurable map into Baire space
has a coordinate-partition code, over any fixed generating sequence. -/
theorem exists_of_measurable [m : MeasurableSpace X]
    (hg : generateFrom (range g) = m) {f : X → ℕ → ℕ} (hf : Measurable f) :
    ∃ c : CoordinateCode g, c.decode = f := by
  have hExists (n k : ℕ) : ∃ r : ℕ → ℕ, Represents g r {x | f x n = k} :=
    exists_realCode_of_measurableSet g hg <|
      measurableSet_eq_fun (measurable_pi_iff.mp hf n) measurable_const
  choose r hr using hExists
  let c : CoordinateCode g :=
    { real := packCoordinateSlices r
      cell := fun n k => {x | f x n = k}
      denotes := fun n k => by
        rw [coordinateSlice_packCoordinateSlices]
        exact hr n k
      partition := fun x n => ⟨f x n, rfl, fun _ hk => hk.symm⟩ }
  refine ⟨c, ?_⟩
  funext x n
  exact (c.mem_cell_iff_decode_eq x n (f x n)).mp rfl

end CoordinateCode

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
