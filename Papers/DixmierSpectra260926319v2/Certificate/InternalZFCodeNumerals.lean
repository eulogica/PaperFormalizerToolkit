module

public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNumericalTuples
public import Papers.DixmierSpectra260926319v2.Certificate.InternalZFNaturalPairing

/-! The Borel code's finite operation tags have a fixed numerical interpretation. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open ModelTheory
open Toolkit.Foundations.SetTheory.ModelZF (SatisfiesZF kuratowskiPair_exists)

/-- A fixed external finite numeral denotes the corresponding successor of zero
in a model. Its definition uses no external enumeration of the model's omega. -/
def IsInternalCodeNumeral (M : MembershipModel) : ℕ → M.Carrier → Prop
  | 0, x => M.IsEmptySet x
  | n + 1, x => ∃ y, IsInternalCodeNumeral M n y ∧ M.IsSuccessor y x

theorem zfModel_internalCodeNumeral_unique (M : MembershipModel) (hZF : SatisfiesZF M)
    {n : ℕ} {x y : M.Carrier}
    (hx : IsInternalCodeNumeral M n x) (hy : IsInternalCodeNumeral M n y) : x = y := by
  induction n generalizing x y with
  | zero => exact hZF.extensionality x y fun z =>
      ⟨fun h => (hx z h).elim, fun h => (hy z h).elim⟩
  | succ n ih =>
    obtain ⟨a, ha, hx'⟩ := hx
    obtain ⟨b, hb, hy'⟩ := hy
    have hEq := ih ha hb
    subst b
    exact hZF.extensionality x y fun z => (hx' z).trans (hy' z).symm

/-- Select the distinct tags as the first finitely many numerals. -/
theorem zfModel_finiteOmegaCodeNumerals (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega : M.Carrier} (hOmega : IsInternalOmega M omega) (n : ℕ) :
    ∃ tags : Fin n → M.Carrier, Function.Injective tags ∧
      ∀ i, M.mem (tags i) omega ∧ IsInternalCodeNumeral M i.val (tags i) := by
  classical
  obtain ⟨zero, hEmpty, hZero⟩ := hOmega.1.1
  let N := {x : M.Carrier // M.mem x omega}
  let next (x : N) : N :=
    ⟨Classical.choose (hOmega.1.2 x.val x.property),
      (Classical.choose_spec (hOmega.1.2 x.val x.property)).2⟩
  let number : ℕ → N := Nat.rec ⟨zero, hZero⟩ (fun _ x => next x)
  have hSuccessor (k : ℕ) : M.IsSuccessor (number k).val (number (k + 1)).val := by
    change M.IsSuccessor (number k).val (next (number k)).val
    exact (Classical.choose_spec (hOmega.1.2 (number k).val (number k).property)).1
  have hNumeral (k : ℕ) : IsInternalCodeNumeral M k (number k).val := by
    induction k with
    | zero => exact hEmpty
    | succ k ih => exact ⟨(number k).val, ih, hSuccessor k⟩
  have hStep (k : ℕ) : M.mem (number k).val (number (k + 1)).val :=
    ((hSuccessor k) (number k).val).mpr (Or.inr rfl)
  have hLt {i j : ℕ} (hij : i < j) : M.mem (number i).val (number j).val := by
    induction j generalizing i with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ k ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | hEq
      · have hOrdinal := (zfModel_internalOmega_member_ordinal_subset M hZF hOmega
          (number (k + 1)).property).1
        exact hOrdinal.1 (number k).val (hStep k) (number i).val (ih h)
      · rw [hEq]
        exact hStep k
  refine ⟨fun i => (number i.val).val, ?_, fun i => ⟨(number i.val).property, hNumeral i.val⟩⟩
  intro i j hEq
  change (number i.val).val = (number j.val).val at hEq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hMem := hLt h
    rw [hEq] at hMem
    exact (zfModel_internalMem_irrefl M hZF (number j.val).val hMem).elim
  · exact h
  · have hMem := hLt h
    rw [← hEq] at hMem
    exact (zfModel_internalMem_irrefl M hZF (number i.val).val hMem).elim

/-- The triangular pairing reads a pair of zeros at numerical index zero. -/
theorem zfModel_numericalPairValue_zero (M : MembershipModel) (hZF : SatisfiesZF M)
    {omega square pairing zero : M.Carrier}
    (hOmega : IsInternalOmega M omega) (hZero : M.IsEmptySet zero)
    (hZeroMem : M.mem zero omega) (hSquare : IsInternalCartesianProduct M omega omega square)
    (hLookup : ∀ pair index, InternalFunctionValue M pairing pair index ↔
      M.mem pair square ∧ IsInternalNaturalPairCode M omega zero pair index) :
    InternalNumericalPairValue M pairing zero zero zero := by
  obtain ⟨entry, hp⟩ := kuratowskiPair_exists M hZF zero zero
  have hAdd := (zfModel_internalNaturalAddition_zero_iff M hZF hOmega hZero hZeroMem).mpr rfl
  have hTri := (zfModel_internalNaturalTriangular_zero_iff M hZF hOmega hZero).mpr rfl
  exact ⟨entry, hp, (hLookup entry zero).mpr
    ⟨(hSquare entry).mpr ⟨zero, zero, hZeroMem, hZeroMem, hp⟩,
      zero, zero, hp, zero, hAdd, zero, hTri, hAdd⟩⟩

theorem numericalTupleValue_allZero (M : MembershipModel) {pairing zero : M.Carrier}
    (hPair : InternalNumericalPairValue M pairing zero zero zero) (n : ℕ) :
    InternalNumericalTupleValue M pairing zero (fun _ : Fin n => zero) zero := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨zero, ih, hPair⟩

end Papers.DixmierSpectra260926319v2.Certificate
