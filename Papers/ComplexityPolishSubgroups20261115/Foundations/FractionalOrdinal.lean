module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Order.WellFounded

/-!
# The draft's formal fractional ordinal indices

Source: the frozen manuscript, lines154–186. These are countable ordinal bases with finite
ordered tags, not real fractions or arithmetic involving a real epsilon. The lower half tag
is present only above a successor base. No Borel pointclass or classification is assumed here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open scoped Ordinal Cardinal

/-- The countable ordinals, as the actual ordinals strictly below the first uncountable one. -/
abbrev CountableOrdinal := {α : Ordinal.{0} // α < ω₁}

namespace CountableOrdinal

/-- The ordinal sum of two countable ordinals is countable. -/
theorem add_lt_omega_one {α β : Ordinal.{0}} (hα : α < ω₁) (hβ : β < ω₁) :
    α + β < ω₁ := by
  rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff] at hα hβ ⊢
  rw [Ordinal.card_add]
  calc
    α.card + β.card ≤ ℵ₀ + ℵ₀ := add_le_add hα hβ
    _ = ℵ₀ := by simp

/-- Ordinary ordinal addition, with its operands in their stated order. -/
def add (β α : CountableOrdinal) : CountableOrdinal :=
  ⟨β.val + α.val, add_lt_omega_one β.property α.property⟩

/-- The countable ordinal one. -/
def one : CountableOrdinal :=
  ⟨1, Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one⟩

/-- The actual ordinal successor. -/
def succ (α : CountableOrdinal) : CountableOrdinal := add α one

@[simp] theorem add_val (β α : CountableOrdinal) : (add β α).val = β.val + α.val := rfl

@[simp] theorem succ_val (α : CountableOrdinal) : (succ α).val = α.val + 1 := rfl

theorem add_strictMono (β : CountableOrdinal) : StrictMono (add β) := by
  intro α γ h
  change β.val + α.val < β.val + γ.val
  have h' : α.val < γ.val := h
  exact (add_lt_add_iff_left β.val).2 h'

end CountableOrdinal

/-- Finite tags in the order whole, lower half, half, upper half. A lower half exists only
when the countable ordinal base is a successor. -/
abbrev FractionalOrdinal :=
  {p : CountableOrdinal ×ₗ Fin 4 //
    (ofLex p).2 = 1 → ∃ β : Ordinal.{0}, (ofLex p).1.val = β + 1}

namespace FractionalOrdinal

/-- The underlying countable ordinal base. -/
def base (ξ : FractionalOrdinal) : CountableOrdinal := (ofLex ξ.val).1

/-- The finite tag; the proof in FractionalOrdinal excludes illegal lower-half tags. -/
def tag (ξ : FractionalOrdinal) : Fin 4 := (ofLex ξ.val).2

/-- The integral index alpha. -/
def whole (α : CountableOrdinal) : FractionalOrdinal :=
  ⟨toLex (α, 0), by simp⟩

/-- The formal index alpha+1/2. -/
def half (α : CountableOrdinal) : FractionalOrdinal :=
  ⟨toLex (α, 2), by simp⟩

/-- The formal index alpha+1/2+epsilon. -/
def upper (α : CountableOrdinal) : FractionalOrdinal :=
  ⟨toLex (α, 3), by simp⟩

/-- The formal index sigma+1/2-epsilon, with the required successor-base witness. -/
def lower (σ : CountableOrdinal) (hσ : ∃ β : Ordinal.{0}, σ.val = β + 1) :
    FractionalOrdinal :=
  ⟨toLex (σ, 1), fun _ ↦ hσ⟩

/-- The manuscript's abbreviation alpha+3/2-epsilon, parsed as (alpha+1)+1/2-epsilon. -/
def nextLower (α : CountableOrdinal) : FractionalOrdinal :=
  lower (CountableOrdinal.succ α) ⟨α.val, rfl⟩

instance : WellFoundedLT FractionalOrdinal := inferInstance

/-- The formal index order is genuinely well founded. -/
theorem wellFounded : WellFounded ((· < ·) : FractionalOrdinal → FractionalOrdinal → Prop) :=
  wellFounded_lt

/-- Any nonempty collection of formal indices has a least element. To apply this to a Borel
set one still has to prove nonempty membership in the actual cumulative pointclasses. -/
theorem exists_isLeast (s : Set FractionalOrdinal) (hs : s.Nonempty) :
    ∃ ξ, IsLeast s ξ := by
  obtain ⟨ξ, hξ, hmin⟩ := wellFounded.has_min s hs
  exact ⟨ξ, hξ, fun η hη ↦ le_of_not_gt (hmin η hη)⟩

@[simp] theorem base_whole (α : CountableOrdinal) : base (whole α) = α := rfl
@[simp] theorem base_half (α : CountableOrdinal) : base (half α) = α := rfl
@[simp] theorem base_upper (α : CountableOrdinal) : base (upper α) = α := rfl
@[simp] theorem base_lower (α : CountableOrdinal) (hα) : base (lower α hα) = α := rfl

@[simp] theorem tag_whole (α : CountableOrdinal) : tag (whole α) = 0 := rfl
@[simp] theorem tag_half (α : CountableOrdinal) : tag (half α) = 2 := rfl
@[simp] theorem tag_upper (α : CountableOrdinal) : tag (upper α) = 3 := rfl
@[simp] theorem tag_lower (α : CountableOrdinal) (hα) : tag (lower α hα) = 1 := rfl

@[simp] theorem base_nextLower (α : CountableOrdinal) :
    base (nextLower α) = CountableOrdinal.succ α := rfl

@[simp] theorem tag_nextLower (α : CountableOrdinal) : tag (nextLower α) = 1 := rfl

theorem lt_iff {ξ η : FractionalOrdinal} :
    ξ < η ↔ base ξ < base η ∨ base ξ = base η ∧ tag ξ < tag η :=
  Prod.Lex.lt_iff

theorem whole_lt_half (α : CountableOrdinal) : whole α < half α := by
  simp [lt_iff]

theorem half_lt_upper (α : CountableOrdinal) : half α < upper α := by
  simp [lt_iff]

theorem whole_lt_lower (σ : CountableOrdinal) (hσ) : whole σ < lower σ hσ := by
  simp [lt_iff]

theorem lower_lt_half (σ : CountableOrdinal) (hσ) : lower σ hσ < half σ := by
  simp [lt_iff]

theorem upper_lt_succ (α : CountableOrdinal) : upper α < whole (CountableOrdinal.succ α) := by
  apply lt_iff.mpr
  left
  change α.val < α.val + 1
  exact lt_add_one α.val

/-- Extend ordinal addition on the LEFT, preserving the fractional tag. The successor-base
condition is proved for the output lower tag, rather than added as an unsupported premise. -/
def leftAdd (β : CountableOrdinal) (ξ : FractionalOrdinal) : FractionalOrdinal :=
  ⟨toLex (CountableOrdinal.add β (base ξ), tag ξ), by
    intro h
    obtain ⟨γ, hγ⟩ := ξ.property h
    change (base ξ).val = γ + 1 at hγ
    refine ⟨β.val + γ, ?_⟩
    change β.val + (base ξ).val = (β.val + γ) + 1
    rw [hγ, add_assoc]⟩

@[simp] theorem base_leftAdd (β : CountableOrdinal) (ξ : FractionalOrdinal) :
    base (leftAdd β ξ) = CountableOrdinal.add β (base ξ) := rfl

@[simp] theorem tag_leftAdd (β : CountableOrdinal) (ξ : FractionalOrdinal) :
    tag (leftAdd β ξ) = tag ξ := rfl

@[simp] theorem leftAdd_whole (β α : CountableOrdinal) :
    leftAdd β (whole α) = whole (CountableOrdinal.add β α) := rfl

@[simp] theorem leftAdd_half (β α : CountableOrdinal) :
    leftAdd β (half α) = half (CountableOrdinal.add β α) := rfl

@[simp] theorem leftAdd_upper (β α : CountableOrdinal) :
    leftAdd β (upper α) = upper (CountableOrdinal.add β α) := rfl

@[simp] theorem leftAdd_lower (β σ : CountableOrdinal) (hσ) :
    leftAdd β (lower σ hσ) = lower (CountableOrdinal.add β σ) (by
      obtain ⟨γ, hγ⟩ := hσ
      refine ⟨β.val + γ, ?_⟩
      change β.val + σ.val = (β.val + γ) + 1
      rw [hγ, add_assoc]) := rfl

theorem leftAdd_strictMono (β : CountableOrdinal) : StrictMono (leftAdd β) := by
  intro ξ η h
  apply lt_iff.mpr
  rcases lt_iff.mp h with hbase | ⟨hbase, htag⟩
  · exact Or.inl (CountableOrdinal.add_strictMono β hbase)
  · exact Or.inr ⟨congrArg (CountableOrdinal.add β) hbase, htag⟩

theorem lower_base_is_successor (ξ : FractionalOrdinal) (h : tag ξ = 1) :
    ∃ β : Ordinal.{0}, (base ξ).val = β + 1 :=
  ξ.property h

#check FractionalOrdinal
#check leftAdd
#check whole_lt_half
#check half_lt_upper
#check whole_lt_lower
#check lower_lt_half
#check upper_lt_succ
#check leftAdd_strictMono
#check exists_isLeast
#print axioms wellFounded
#print axioms exists_isLeast
#print axioms CountableOrdinal.add_lt_omega_one
#print axioms leftAdd
#print axioms leftAdd_strictMono
#print axioms lower_base_is_successor

end FractionalOrdinal

end Papers.ComplexityPolishSubgroups20261115
