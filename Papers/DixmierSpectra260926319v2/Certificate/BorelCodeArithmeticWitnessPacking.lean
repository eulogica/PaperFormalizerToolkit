module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticLanguage
public import Mathlib.Data.Nat.Pairing

/-!
# Packing witness reals into a single real

The slot and entry of a finite tuple are numbered by natural pairing.
The packed real can be read one slot at a time in an arithmetic term.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

universe u

variable {k n : ℕ} {ρ : Type u}

/-- Read the selected slot of the packed witness. -/
def unpackRealTuple (witness : ℕ → ℕ) (slot : Fin k) (entry : ℕ) : ℕ :=
  witness (Nat.pair slot.val entry)

/-- Pack a finite tuple, using zero for indices outside its slots. -/
def packRealTuple (slots : Fin k → ℕ → ℕ) (entry : ℕ) : ℕ :=
  let idx := Nat.unpair entry
  if h : idx.1 < k then slots ⟨idx.1, h⟩ idx.2 else 0

@[simp] theorem unpackRealTuple_packRealTuple (slots : Fin k → ℕ → ℕ) :
    unpackRealTuple (packRealTuple slots) = slots := by
  funext slot entry
  simp [unpackRealTuple, packRealTuple, Nat.unpair_pair, slot.isLt]

/-- All assignments of the witness slots can be tested by ranging over
a single packed real. -/
theorem forall_slots_iff_forall_packed (test : (Fin k → ℕ → ℕ) → Prop) :
    (∀ slots, test slots) ↔ ∀ witness : ℕ → ℕ, test (unpackRealTuple witness) := by
  constructor
  · intro h witness
    exact h (unpackRealTuple witness)
  · intro h slots
    simpa only [unpackRealTuple_packRealTuple] using h (packRealTuple slots)

/-- The same coding packs an existential tuple, such as the proposed
image and the two map codes. -/
theorem exists_slots_iff_exists_packed (test : (Fin k → ℕ → ℕ) → Prop) :
    (∃ slots, test slots) ↔ ∃ witness : ℕ → ℕ, test (unpackRealTuple witness) := by
  constructor
  · rintro ⟨slots, h⟩
    exact ⟨packRealTuple slots, by simpa only [unpackRealTuple_packRealTuple] using h⟩
  · rintro ⟨witness, h⟩
    exact ⟨unpackRealTuple witness, h⟩

/-- The arithmetic term for an entry of a packed slot. -/
def packedReadTerm (witness : ρ) (slot : Fin k) (entry : Term ρ n) : Term ρ n :=
  read witness (binary Nat.pair Primrec₂.natPair (number slot.val) entry)

@[simp] theorem eval_packedReadTerm (reals : ρ → ℕ → ℕ) (witness : ρ) (slot : Fin k)
    (entry : Term ρ n) (xs : Fin n → ℕ) :
    eval reals (packedReadTerm witness slot entry) xs =
      unpackRealTuple (reals witness) slot (eval reals entry xs) := by
  simp only [packedReadTerm, eval_read, eval_binary, eval_number, unpackRealTuple]

/-- Preserve the fixed reals and read the named witness slots from the
single packed real. -/
theorem forall_slotRealizations_iff_forall_packed (fixed : ρ → ℕ → ℕ)
    (formula : Formula (ρ ⊕ Fin k) 0) :
    (∀ slots : Fin k → ℕ → ℕ, Holds (Sum.elim fixed slots) formula Fin.elim0) ↔
      ∀ witness : ℕ → ℕ,
        Holds (Sum.elim fixed (unpackRealTuple witness)) formula Fin.elim0 :=
  forall_slots_iff_forall_packed (fun slots => Holds (Sum.elim fixed slots) formula Fin.elim0)

/-- Replace each witness slot by an entry read from the single witness
symbol. Fixed real symbols and bound numerical variables are preserved. -/
def termOnPackedWitness : Term (ρ ⊕ Fin k) n → Term (ρ ⊕ Unit) n
  | .var i => .var i
  | .func f ts =>
    match f, ts with
    | .numeral j, _ => number j
    | .unary op hop, args => unary op hop (termOnPackedWitness (args 0))
    | .binary op hop, args => binary op hop (termOnPackedWitness (args 0))
        (termOnPackedWitness (args 1))
    | .read (.inl r), args => read (.inl r) (termOnPackedWitness (args 0))
    | .read (.inr slot), args => packedReadTerm (.inr ()) slot (termOnPackedWitness (args 0))

theorem eval_termOnPackedWitness (fixed : ρ → ℕ → ℕ) (witness : ℕ → ℕ)
    (t : Term (ρ ⊕ Fin k) n) (xs : Fin n → ℕ) :
    eval (Sum.elim fixed (fun _ : Unit => witness)) (termOnPackedWitness t) xs =
      eval (Sum.elim fixed (unpackRealTuple witness)) t xs := by
  let target := Sum.elim fixed (fun _ : Unit => witness)
  let source := Sum.elim fixed (unpackRealTuple (k := k) witness)
  change eval target (termOnPackedWitness t) xs = eval source t xs
  induction t with
  | var i => rfl
  | func f ts ih =>
      cases f with
      | numeral j => rfl
      | unary op hop =>
          change eval target (unary op hop (termOnPackedWitness (ts 0))) xs =
            op (eval source (ts 0) xs)
          rw [eval_unary, ih 0]
      | binary op hop =>
          change eval target (binary op hop (termOnPackedWitness (ts 0))
              (termOnPackedWitness (ts 1))) xs =
            op (eval source (ts 0) xs) (eval source (ts 1) xs)
          rw [eval_binary, ih 0, ih 1]
      | read r =>
          cases r with
          | inl r =>
              change eval target (read (.inl r) (termOnPackedWitness (ts 0))) xs =
                fixed r (eval source (ts 0) xs)
              rw [eval_read, ih 0] <;> rfl
          | inr slot =>
              change eval target (packedReadTerm (.inr ()) slot (termOnPackedWitness (ts 0))) xs =
                unpackRealTuple witness slot (eval source (ts 0) xs)
              rw [eval_packedReadTerm, ih 0] <;> rfl

/-- Translate a formula into the signature with one witness real. -/
def formulaOnPackedWitness (φ : Formula (ρ ⊕ Fin k) n) : Formula (ρ ⊕ Unit) n :=
  φ.mapTermRel (g := id) (fun _ => termOnPackedWitness) (fun _ r => r) (fun _ => id)

theorem holds_formulaOnPackedWitness (fixed : ρ → ℕ → ℕ) (witness : ℕ → ℕ)
    (φ : Formula (ρ ⊕ Fin k) n) (xs : Fin n → ℕ) :
    Holds (Sum.elim fixed (fun _ : Unit => witness)) (formulaOnPackedWitness φ) xs ↔
      Holds (Sum.elim fixed (unpackRealTuple witness)) φ xs := by
  letI := natStructure (Sum.elim fixed (unpackRealTuple (k := k) witness))
  letI := natStructure (Sum.elim fixed (fun _ : Unit => witness))
  simp only [Holds, formulaOnPackedWitness]
  apply FirstOrder.Language.BoundedFormula.realize_mapTermRel_id
  · intro l t env
    exact eval_termOnPackedWitness fixed witness t env
  · intro l rel args
    cases rel
    rfl

/-- Quantifying over witness slots is equivalent to quantifying over
one real in the translated arithmetical formula. -/
theorem forall_slotFormula_iff_forall_packedFormula (fixed : ρ → ℕ → ℕ)
    (φ : Formula (ρ ⊕ Fin k) 0) :
    (∀ slots : Fin k → ℕ → ℕ, Holds (Sum.elim fixed slots) φ Fin.elim0) ↔
      ∀ witness : ℕ → ℕ,
        Holds (Sum.elim fixed (fun _ : Unit => witness)) (formulaOnPackedWitness φ) Fin.elim0 :=
  (forall_slotRealizations_iff_forall_packed fixed φ).trans
    (forall_congr' fun witness => (holds_formulaOnPackedWitness fixed witness φ Fin.elim0).symm)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
