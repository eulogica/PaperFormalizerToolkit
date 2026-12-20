module

public import Papers.DixmierSpectra260926319v2.Certificate.EssentiallyHyperfiniteQuotientPiece

/-!
# Countable unions of essentially hyperfinite quotient pieces

A representative in the union has a least piece index, constant on its
class. Pair that index with the reduction on the selected piece and
encode the pair by repeating the parameter bits.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.EssentiallyHyperfinitePiece

open Set

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {P : BorelQuotientPresentation X}

/-- A sequence of measurable essentially hyperfinite pieces has an
essentially hyperfinite union, including when the pieces overlap. -/
theorem iUnion_nat (H : ℕ → Set (Quotient P.relation))
    (hH : ∀ n, MeasurableSet (H n)) (hEH : ∀ n, EssentiallyHyperfinitePiece P (H n)) :
    EssentiallyHyperfinitePiece P (⋃ n, H n) := by
  classical
  unfold EssentiallyHyperfinitePiece at hEH ⊢
  choose f hf hReduce using hEH
  let U : Set X := P.quotientMap ⁻¹' (⋃ n, H n)
  let B (n : ℕ) : Set U := (fun x : U ↦ P.quotientMap x.val) ⁻¹' H n
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (P.measurable_quotientMap.comp measurable_subtype_coe) (hH n)
  have hCover (x : U) : ∃ n, x ∈ B n := by
    have hx : P.quotientMap x.val ∈ ⋃ n, H n := x.property
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n, hn⟩
  let firstIndex (x : U) : ℕ := Nat.find (hCover x)
  have hFirst (x : U) : x ∈ B (firstIndex x) := Nat.find_spec (hCover x)
  have hIndex : Measurable firstIndex := measurable_find hCover hB
  let toPiece (n : ℕ) (x : B n) : (P.quotientMap ⁻¹' H n : Set X) :=
    ⟨x.val.val, x.property⟩
  have hToPiece (n : ℕ) : Measurable (toPiece n) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let g (n : ℕ) (x : U) : ℕ → Bool :=
    if hx : x ∈ B n then f n (toPiece n ⟨x, hx⟩) else fun _ ↦ false
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.dite ((hf n).comp (hToPiece n)) measurable_const (hB n)
  have hEval (n : ℕ) (x : U) (hx : x ∈ B n) : g n x = f n ⟨x.val, hx⟩ := by
    simp only [g, dif_pos hx, toPiece]
  have hSelected : Measurable (fun x : U ↦ g (firstIndex x) x) :=
    Measurable.find (f := g) (p := fun n x ↦ x ∈ B n) hg hB hCover
  let pair (x : U) : ℕ × (ℕ → Bool) := (firstIndex x, g (firstIndex x) x)
  have hPair : Measurable pair := hIndex.prodMk hSelected
  have hSameIndex {x y : U} (h : P.relation.r x.val y.val) : firstIndex x = firstIndex y := by
    have he := P.quotientMap_eq_iff.mpr h
    have hMem (n : ℕ) : x ∈ B n ↔ y ∈ B n := by
      change P.quotientMap x.val ∈ H n ↔ P.quotientMap y.val ∈ H n
      rw [he]
    exact le_antisymm
      (Nat.find_min' (hCover x) ((hMem (firstIndex y)).mpr (hFirst y)))
      (Nat.find_min' (hCover y) ((hMem (firstIndex x)).mp (hFirst x)))
  have hWithin (x y : U) (he : firstIndex x = firstIndex y) :
      P.relation.r x.val y.val ↔ beckerKechrisE0 (g (firstIndex x) x) (g (firstIndex y) y) := by
    have hy : y ∈ B (firstIndex x) := he.symm ▸ hFirst y
    rw [show g (firstIndex y) y = g (firstIndex x) y from congrArg (fun n ↦ g n y) he.symm,
      hEval (firstIndex x) x (hFirst x), hEval (firstIndex x) y hy]
    exact hReduce (firstIndex x) ⟨x.val, hFirst x⟩ ⟨y.val, hy⟩
  have hClass (x y : U) : P.relation.r x.val y.val ↔
      (pair x).1 = (pair y).1 ∧ beckerKechrisE0 (pair x).2 (pair y).2 := by
    constructor
    · intro h
      exact ⟨hSameIndex h, (hWithin x y (hSameIndex h)).mp h⟩
    · rintro ⟨he, h⟩
      exact (hWithin x y he).mpr h
  obtain ⟨code, hCode, hCodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℕ
  exact ⟨encodeParametrizedE0 code ∘ pair, (measurable_encodeParametrizedE0 hCode).comp hPair,
    fun x y ↦ (hClass x y).trans (encodeParametrizedE0_reduces hCodeInj (pair x) (pair y))⟩

/-- Countable index types reduce to a sequence by decoding natural-number
indices and using the empty piece at indices outside the code. -/
theorem iUnion_countable {ι : Type*} [Countable ι] (H : ι → Set (Quotient P.relation))
    (hH : ∀ i, MeasurableSet (H i)) (hEH : ∀ i, EssentiallyHyperfinitePiece P (H i)) :
    EssentiallyHyperfinitePiece P (⋃ i, H i) := by
  classical
  letI : Encodable ι := Encodable.ofCountable ι
  let A (n : ℕ) : Set (Quotient P.relation) :=
    match Encodable.decode (α := ι) n with
    | none => ∅
    | some i => H i
  have hA (n : ℕ) : MeasurableSet (A n) := by
    cases h : Encodable.decode (α := ι) n with
    | none => simpa only [A, h] using (MeasurableSet.empty : MeasurableSet (∅ : Set (Quotient P.relation)))
    | some i => simpa only [A, h] using hH i
  have hAEH (n : ℕ) : EssentiallyHyperfinitePiece P (A n) := by
    cases h : Encodable.decode (α := ι) n with
    | none => simpa only [A, h] using empty P
    | some i => simpa only [A, h] using hEH i
  have hEq : (⋃ n, A n) = ⋃ i, H i := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hq⟩
      cases h : Encodable.decode (α := ι) n with
      | none =>
        have hEmpty : q ∈ (∅ : Set (Quotient P.relation)) := by simpa only [A, h] using hq
        exact (notMem_empty q hEmpty).elim
      | some i => exact ⟨i, by simpa only [A, h] using hq⟩
    · rintro ⟨i, hq⟩
      exact ⟨Encodable.encode i, by simpa only [A, Encodable.encodek] using hq⟩
  rw [← hEq]
  exact iUnion_nat A hA hAEH

end Papers.DixmierSpectra260926319v2.Certificate.EssentiallyHyperfinitePiece
