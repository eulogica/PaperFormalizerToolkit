module

public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateTruthTable

/-!
# Real counterexamples to the coded relation tests

For a coded map into a Baire realization, reading an output uses a
single coordinate truth table. Saturation, reduction and the inverse
identities can therefore be tested by forbidding finite tuples of
points and real assignments with prescribed root bits.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set

/-- A truth real with a specified root bit. -/
def TruthValueAt {X : Type*} (g : ℕ → Set X) (r : ℕ → ℕ) (x : X)
    (w : ℕ → ℕ) (bit : ℕ) : Prop :=
  TruthAssignment (labelsOfReal r) (fun n => x ∈ g n) [] w ∧ labelsOfReal w [] = bit

/-- A coordinate code for a map into an existing Baire realization. -/
structure CoordinateRealization {X Y : Type*} (g : ℕ → Set X) (e : Y → ℕ → ℕ) where
  code : CoordinateCode g
  toFun : X → Y
  decode_eq : ∀ x, code.decode x = e (toFun x)

/-- One table real certifies that the coded output is the given point. -/
def CoordinateRealization.Reads {X Y : Type*} {g : ℕ → Set X} {e : Y → ℕ → ℕ}
    (F : CoordinateRealization g e) (x : X) (y : Y) (t : ℕ → ℕ) : Prop :=
  CoordinateTruthTable g F.code.real x t ∧ ReadsCoordinates t (e y)

theorem CoordinateRealization.exists_reads_iff {X Y : Type*}
    {g : ℕ → Set X} {e : Y → ℕ → ℕ} (F : CoordinateRealization g e)
    (he : Function.Injective e) (x : X) (y : Y) :
    (∃ t, F.Reads x y t) ↔ F.toFun x = y := by
  change (∃ t, CoordinateTruthTable g F.code.real x t ∧ ReadsCoordinates t (e y)) ↔ _
  rw [← F.code.decode_eq_iff_exists_truthTable x (e y), F.decode_eq]
  exact he.eq_iff

/-- A violation of saturation is a pair in the relation with opposite
membership bits in the proposed saturated set. -/
theorem saturation_iff_no_truthCounterexample {Y : Type*}
    {gS : ℕ → Set Y} {gR : ℕ → Set (Y × Y)} {rS rR : ℕ → ℕ}
    {S : Set Y} {R : Set (Y × Y)} (hS : Represents gS rS S) (hR : Represents gR rR R) :
    (∀ y z, (y, z) ∈ R → y ∈ S → z ∈ S) ↔
      ¬ ∃ (y z : Y) (a b c : ℕ → ℕ),
        TruthValueAt gR rR (y, z) a 1 ∧ TruthValueAt gS rS y b 1 ∧
          TruthValueAt gS rS z c 0 := by
  classical
  constructor
  · intro hSat
    rintro ⟨y, z, a, b, c, ha, hb, hc⟩
    exact ((hS.not_mem_iff_exists_truthAssignment z).mpr ⟨c, hc⟩)
      (hSat y z ((hR.mem_iff_exists_truthAssignment (y, z)).mpr ⟨a, ha⟩)
        ((hS.mem_iff_exists_truthAssignment y).mpr ⟨b, hb⟩))
  · intro hNo y z hRyz hy
    by_contra hz
    obtain ⟨a, ha⟩ := (hR.mem_iff_exists_truthAssignment (y, z)).mp hRyz
    obtain ⟨b, hb⟩ := (hS.mem_iff_exists_truthAssignment y).mp hy
    obtain ⟨c, hc⟩ := (hS.not_mem_iff_exists_truthAssignment z).mp hz
    exact hNo ⟨y, z, a, b, c, ha, hb, hc⟩

/-- A failure of reduction is an input pair, its output pair, and
truth witnesses giving unequal bits for the two relations. -/
theorem CoordinateRealization.reduces_iff_no_truthCounterexample {X Y : Type*}
    {g : ℕ → Set X} {e : Y → ℕ → ℕ} (F : CoordinateRealization g e)
    (he : Function.Injective e)
    {gE : ℕ → Set (X × X)} {gR : ℕ → Set (Y × Y)} {rE rR : ℕ → ℕ}
    {E : Set (X × X)} {R : Set (Y × Y)} (hE : Represents gE rE E) (hR : Represents gR rR R) :
    (∀ x x', (x, x') ∈ E ↔ (F.toFun x, F.toFun x') ∈ R) ↔
      ¬ ∃ (x x' : X) (y y' : Y) (t t' a b : ℕ → ℕ),
        F.Reads x y t ∧ F.Reads x' y' t' ∧
          ((TruthValueAt gE rE (x, x') a 1 ∧ TruthValueAt gR rR (y, y') b 0) ∨
           (TruthValueAt gE rE (x, x') a 0 ∧ TruthValueAt gR rR (y, y') b 1)) := by
  classical
  constructor
  · intro hRed
    rintro ⟨x, x', y, y', t, t', a, b, ht, ht', hMismatch⟩
    have hy := (F.exists_reads_iff he x y).mp ⟨t, ht⟩
    have hy' := (F.exists_reads_iff he x' y').mp ⟨t', ht'⟩
    subst y
    subst y'
    rcases hMismatch with ⟨hOne, hZero⟩ | ⟨hZero, hOne⟩
    · exact ((hR.not_mem_iff_exists_truthAssignment _).mpr ⟨b, hZero⟩)
        ((hRed x x').mp ((hE.mem_iff_exists_truthAssignment _).mpr ⟨a, hOne⟩))
    · exact ((hE.not_mem_iff_exists_truthAssignment _).mpr ⟨a, hZero⟩)
        ((hRed x x').mpr ((hR.mem_iff_exists_truthAssignment _).mpr ⟨b, hOne⟩))
  · intro hNo x x'
    obtain ⟨t, ht⟩ := (F.exists_reads_iff he x (F.toFun x)).mpr rfl
    obtain ⟨t', ht'⟩ := (F.exists_reads_iff he x' (F.toFun x')).mpr rfl
    constructor
    · intro hx
      by_contra hy
      obtain ⟨a, ha⟩ := (hE.mem_iff_exists_truthAssignment _).mp hx
      obtain ⟨b, hb⟩ := (hR.not_mem_iff_exists_truthAssignment _).mp hy
      exact hNo ⟨x, x', F.toFun x, F.toFun x', t, t', a, b, ht, ht', Or.inl ⟨ha, hb⟩⟩
    · intro hy
      by_contra hx
      obtain ⟨a, ha⟩ := (hE.not_mem_iff_exists_truthAssignment _).mp hx
      obtain ⟨b, hb⟩ := (hR.mem_iff_exists_truthAssignment _).mp hy
      exact hNo ⟨x, x', F.toFun x, F.toFun x', t, t', a, b, ht, ht', Or.inr ⟨ha, hb⟩⟩

/-- A failure of an inverse identity is an input, the two successive
outputs, and a zero-bit witness for the required relation. -/
theorem CoordinateRealization.inverseIdentity_iff_no_truthCounterexample {X Y : Type*}
    {gX : ℕ → Set X} {gY : ℕ → Set Y} {eX : X → ℕ → ℕ} {eY : Y → ℕ → ℕ}
    (F : CoordinateRealization gX eY) (G : CoordinateRealization gY eX)
    (heX : Function.Injective eX) (heY : Function.Injective eY)
    {gE : ℕ → Set (X × X)} {rE : ℕ → ℕ} {E : Set (X × X)}
    (hE : Represents gE rE E) :
    (∀ x, (G.toFun (F.toFun x), x) ∈ E) ↔
      ¬ ∃ (x : X) (y : Y) (z : X) (t u v : ℕ → ℕ),
        F.Reads x y t ∧ G.Reads y z u ∧ TruthValueAt gE rE (z, x) v 0 := by
  classical
  constructor
  · intro hInverse
    rintro ⟨x, y, z, t, u, v, ht, hu, hv⟩
    have hy := (F.exists_reads_iff heY x y).mp ⟨t, ht⟩
    subst y
    have hz := (G.exists_reads_iff heX (F.toFun x) z).mp ⟨u, hu⟩
    subst z
    exact ((hE.not_mem_iff_exists_truthAssignment _).mpr ⟨v, hv⟩) (hInverse x)
  · intro hNo x
    by_contra hx
    obtain ⟨t, ht⟩ := (F.exists_reads_iff heY x (F.toFun x)).mpr rfl
    obtain ⟨u, hu⟩ := (G.exists_reads_iff heX (F.toFun x) (G.toFun (F.toFun x))).mpr rfl
    obtain ⟨v, hv⟩ := (hE.not_mem_iff_exists_truthAssignment _).mp hx
    exact hNo ⟨x, F.toFun x, G.toFun (F.toFun x), t, u, v, ht, hu, hv⟩

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
