module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Fixed generators for Baire presentations

A numbered generator tests one coordinate. Products use rectangles of
these generators, and carriers use their inverse images. The displayed
membership tests only read natural-number coordinates.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set MeasurableSpace

local notation "Baire" => (ℕ → ℕ)

/-- The set of reals taking the specified value at the specified index. -/
def baireGenerator (n : ℕ) : Set Baire :=
  {x | x (Nat.unpair n).1 = (Nat.unpair n).2}

@[simp] theorem mem_baireGenerator_pair (x : Baire) (i k : ℕ) :
    x ∈ baireGenerator (Nat.pair i k) ↔ x i = k := by
  simp [baireGenerator, Nat.unpair_pair]

theorem measurableSet_baireGenerator (n : ℕ) : MeasurableSet (baireGenerator n) := by
  change MeasurableSet ((fun x : Baire => x (Nat.unpair n).1) ⁻¹' {(Nat.unpair n).2})
  exact (measurable_pi_apply (Nat.unpair n).1) (measurableSet_singleton _)

/-- The countably many coordinate equalities generate the full Baire sigma-algebra. -/
theorem baire_eq_generateFrom_coordinates :
    (inferInstance : MeasurableSpace Baire) = generateFrom (range baireGenerator) := by
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i, A, _, rfl⟩
    have hProjection : Function.eval i ⁻¹' A =
        ⋃ k : A, baireGenerator (Nat.pair i k.val) := by
      ext x
      simp only [mem_iUnion, mem_baireGenerator_pair]
      change x i ∈ A ↔ ∃ k : A, x i = k.val
      constructor
      · intro hx
        exact ⟨⟨x i, hx⟩, rfl⟩
      · rintro ⟨k, hk⟩
        rw [hk]
        exact k.property
    rw [hProjection]
    exact MeasurableSet.iUnion fun k => measurableSet_generateFrom (mem_range_self (Nat.pair i k.val))
  · apply generateFrom_le
    rintro _ ⟨n, rfl⟩
    exact measurableSet_baireGenerator n

private theorem baireGenerator_countablySpanning : IsCountablySpanning (range baireGenerator) := by
  refine ⟨fun k => baireGenerator (Nat.pair 0 k), fun k => mem_range_self _, ?_⟩
  ext x
  simp only [mem_univ, iff_true, mem_iUnion, mem_baireGenerator_pair]
  exact ⟨x 0, rfl⟩

/-- A rectangle of coordinate tests, numbered by a single natural. -/
def bairePairGenerator (n : ℕ) : Set (Baire × Baire) :=
  baireGenerator (Nat.unpair n).1 ×ˢ baireGenerator (Nat.unpair n).2

theorem bairePair_eq_generateFrom_coordinates :
    (inferInstance : MeasurableSpace (Baire × Baire)) =
      generateFrom (range bairePairGenerator) := by
  have hRange : range bairePairGenerator =
      image2 (· ×ˢ ·) (range baireGenerator) (range baireGenerator) := by
    ext s
    constructor
    · rintro ⟨n, rfl⟩
      exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨Nat.pair i j, by simp [bairePairGenerator, Nat.unpair_pair]⟩
  rw [hRange]
  exact (generateFrom_eq_prod baire_eq_generateFrom_coordinates.symm
    baire_eq_generateFrom_coordinates.symm baireGenerator_countablySpanning
    baireGenerator_countablySpanning).symm

/-- The same coordinate tests restricted to points of a carrier. -/
def baireCarrierGenerator (S : Set Baire) (n : ℕ) : Set S :=
  (Subtype.val : S → Baire) ⁻¹' baireGenerator n

theorem baireCarrier_eq_generateFrom_coordinates (S : Set Baire) :
    (inferInstance : MeasurableSpace S) = generateFrom (range (baireCarrierGenerator S)) := by
  change (inferInstance : MeasurableSpace Baire).comap
      (Subtype.val : S → Baire) = _
  rw [baire_eq_generateFrom_coordinates, comap_generateFrom, ← range_comp'] <;> rfl

/-- The relation generators restricted to a pair of carriers. -/
def baireCarrierPairGenerator (S T : Set Baire) (n : ℕ) : Set (S × T) :=
  (fun x : S × T => (x.1.val, x.2.val)) ⁻¹' bairePairGenerator n

theorem baireCarrierPair_eq_generateFrom_coordinates (S T : Set Baire) :
    (inferInstance : MeasurableSpace (S × T)) =
      generateFrom (range (baireCarrierPairGenerator S T)) := by
  let e : S × T → Baire × Baire := fun x => (x.1.val, x.2.val)
  have hComap : (inferInstance : MeasurableSpace (S × T)) =
      (inferInstance : MeasurableSpace (Baire × Baire)).comap e := by
    change _ = (MeasurableSpace.prod _ _).comap
      (fun x : S × T => ((Subtype.val : S → Baire) x.1, (Subtype.val : T → Baire) x.2))
    rw [comap_prodMk]
    change ((inferInstance : MeasurableSpace Baire).comap (Subtype.val : S → Baire)).comap
        (Prod.fst : S × T → S) ⊔
      ((inferInstance : MeasurableSpace Baire).comap (Subtype.val : T → Baire)).comap
        (Prod.snd : S × T → T) = _
    simp only [comap_comp, Function.comp_def]
  rw [hComap, bairePair_eq_generateFrom_coordinates, comap_generateFrom, ← range_comp'] <;> rfl

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
