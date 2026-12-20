module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelIndexCharacterization

/-! The index cases in the manuscript's compact Banach realization argument. -/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Order BorelHierarchy
open scoped Ordinal

namespace FractionalOrdinal

/-- The manuscript's `I_B`: the effective fractional indices with nonzero limit whole
indices removed. -/
def IsBanachIndex (ξ : FractionalOrdinal) : Prop :=
  IsDeltaIndex ξ ∧ ¬ (tag ξ = 0 ∧ IsSuccLimit (base ξ).val)

/-- The exact cases of the compact realization argument, with successor multiplicative,
additive and difference cases all at the same base `λ + (n + 1)`. -/
theorem isBanachIndex_iff_cases (ξ : FractionalOrdinal) :
    IsBanachIndex ξ ↔
      ξ = whole CountableOrdinal.zero ∨
      ∃ limitBase : CountableOrdinal, (limitBase.val = 0 ∨ IsSuccLimit limitBase.val) ∧
        (ξ = half limitBase ∨ ξ = upper limitBase ∨
          ∃ n : ℕ, ξ = whole (additiveRangePredecessor limitBase n).succ ∨
            ξ = nextLower (additiveRangePredecessor limitBase n) ∨
            ξ = half (additiveRangePredecessor limitBase n).succ) := by
  constructor
  · intro ⟨hDelta, hWhole⟩
    obtain ⟨limitBase, n, hLimit, hOrdinal⟩ := (base ξ).exists_limitBase_add_nat
    have hTag : tag ξ = 0 ∨ tag ξ = 1 ∨ tag ξ = 2 ∨ tag ξ = 3 := by omega
    cases n with
    | zero =>
      have hb : base ξ = limitBase := Subtype.ext (by simpa using hOrdinal)
      rcases hTag with ht | ht | ht | ht
      · have hZero : limitBase.val = 0 :=
          hLimit.resolve_right (fun hLim ↦ hWhole ⟨ht, hb.symm ▸ hLim⟩)
        have hb0 : base ξ = CountableOrdinal.zero := hb.trans (Subtype.ext hZero)
        exact Or.inl (eq_of_base_tag_eq (by simpa using hb0) (by simpa using ht))
      · have hs : ∃ b : Ordinal.{0}, limitBase.val = b + 1 :=
          hb ▸ lower_base_is_successor ξ ht
        exact (not_successor_of_zero_or_limit limitBase hLimit hs).elim
      · exact Or.inr ⟨limitBase, hLimit, Or.inl
          (eq_of_base_tag_eq (by simpa using hb) (by simpa using ht))⟩
      · exact Or.inr ⟨limitBase, hLimit, Or.inr (Or.inl
          (eq_of_base_tag_eq (by simpa using hb) (by simpa using ht)))⟩
    | succ n =>
      let a := additiveRangePredecessor limitBase n
      have hb : base ξ = a.succ :=
        Subtype.ext (hOrdinal.trans (additiveRangePredecessor_add_one limitBase n).symm)
      apply Or.inr
      refine ⟨limitBase, hLimit, Or.inr (Or.inr ⟨n, ?_⟩)⟩
      rcases hTag with ht | ht | ht | ht
      · exact Or.inl (eq_of_base_tag_eq (by simpa [a] using hb) (by simpa using ht))
      · exact Or.inr (Or.inl
          (eq_of_base_tag_eq (by simpa [a] using hb) (by simpa using ht)))
      · exact Or.inr (Or.inr
          (eq_of_base_tag_eq (by simpa [a] using hb) (by simpa using ht)))
      · exact (hDelta ⟨ht, ⟨a.val, congrArg Subtype.val hb⟩⟩).elim
  · rintro (rfl | ⟨limitBase, hLimit, h⟩)
    · simp [IsBanachIndex, IsDeltaIndex, CountableOrdinal.zero, Ordinal.not_isSuccLimit_zero]
    · rcases h with rfl | rfl | ⟨n, rfl | rfl | rfl⟩
      · simp [IsBanachIndex, IsDeltaIndex]
      · simpa [IsBanachIndex, IsDeltaIndex, HasSuccessorBase] using
          not_successor_of_zero_or_limit limitBase hLimit
      · simp [IsBanachIndex, IsDeltaIndex]
      · simp [IsBanachIndex, IsDeltaIndex]
      · simp [IsBanachIndex, IsDeltaIndex]

/-- Both factors of a successor product have the manuscript level `1 + λ + n + 2`. -/
theorem successorRank_additiveRangePredecessor_succ (limitBase : CountableOrdinal) (n : ℕ) :
    successorRank (additiveRangePredecessor limitBase n).succ.val =
      1 + limitBase.val + (n : Ordinal) + 2 := by
  change 1 + (limitBase.val + (n : Ordinal) + 1) + 1 = 1 + limitBase.val + (n : Ordinal) + 2
  rw [← add_assoc (1 : Ordinal) (limitBase.val + n) 1,
    ← add_assoc (1 : Ordinal) limitBase.val n,
    add_assoc, one_add_one_eq_two]

end FractionalOrdinal
end Papers.ComplexityPolishSubgroups20261115
