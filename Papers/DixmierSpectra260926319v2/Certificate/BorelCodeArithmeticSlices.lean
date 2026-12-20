module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticLanguage
public import Papers.DixmierSpectra260926319v2.Certificate.BaireCoordinateCode

/-!
# Interpreting arithmetic formulas on coordinate slices

The first two natural variables are the row and cell indices. A source
real symbol can read a whole target real or its cell at those indices.
All later variables retain their order under the formula's quantifiers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Encodable

universe u v

variable {ρ : Type u} {σ : Type v} {n : ℕ}

/-- The exact index used by `coordinateSlice`, as a number term. -/
def coordinateIndex (row cell entry : Term ρ n) : Term ρ n :=
  binary Nat.pair Primrec₂.natPair row (binary Nat.pair Primrec₂.natPair cell entry)

@[simp] theorem eval_coordinateIndex (reals : ρ → ℕ → ℕ)
    (row cell entry : Term ρ n) (xs : Fin n → ℕ) :
    eval reals (coordinateIndex row cell entry) xs =
      encode (eval reals row xs, eval reals cell xs, eval reals entry xs) := by
  simp only [coordinateIndex, eval_binary, encode_prod_val, encode_nat]

/-- Interpretation of a real symbol inside a formula placed at a cell. -/
inductive CellInput (ρ : Type u) where
  | whole (symbol : ρ)
  | slice (symbol : ρ)

def CellInput.realize (reals : ρ → ℕ → ℕ) (row cell : ℕ) : CellInput ρ → ℕ → ℕ
  | .whole symbol => reals symbol
  | .slice symbol => coordinateSlice (reals symbol) row cell

/-- Read an entry from a whole real or a slice selected by the first
two variables. -/
def CellInput.readTerm (input : CellInput ρ) (entry : Term ρ (2 + n)) : Term ρ (2 + n) :=
  match input with
  | .whole symbol => read symbol entry
  | .slice symbol =>
      read symbol (coordinateIndex (level ((0 : Fin 2).castAdd n))
        (level ((1 : Fin 2).castAdd n)) entry)

def cellParameters (reals : ρ → ℕ → ℕ) (inputs : σ → CellInput ρ)
    (xs : Fin (2 + n) → ℕ) (r : σ) : ℕ → ℕ :=
  (inputs r).realize reals (xs ((0 : Fin 2).castAdd n)) (xs ((1 : Fin 2).castAdd n))

@[simp] theorem eval_readTerm (reals : ρ → ℕ → ℕ) (input : CellInput ρ)
    (entry : Term ρ (2 + n)) (xs : Fin (2 + n) → ℕ) :
    eval reals (input.readTerm entry) xs =
      input.realize reals (xs ((0 : Fin 2).castAdd n)) (xs ((1 : Fin 2).castAdd n))
        (eval reals entry xs) := by
  cases input <;>
    simp only [CellInput.readTerm, CellInput.realize, eval_read, eval_coordinateIndex,
      eval_level, coordinateSlice]

@[simp] theorem cellParameters_snoc (reals : ρ → ℕ → ℕ) (inputs : σ → CellInput ρ)
    (xs : Fin (2 + n) → ℕ) (value : ℕ) :
    cellParameters (n := n + 1) reals inputs (Fin.snoc xs value) =
      cellParameters (n := n) reals inputs xs := by
  funext r
  simp only [cellParameters, Fin.snoc_castAdd]

/-- Insert two leading number variables and translate each real read
using the assigned cell interpretation. -/
def termAtCell (inputs : σ → CellInput ρ) : Term σ n → Term ρ (2 + n)
  | .var (.inl impossible) => Empty.elim impossible
  | .var (.inr i) => level (Fin.natAdd 2 i)
  | .func f ts =>
    match f, ts with
    | .numeral k, _ => number k
    | .unary op hop, args => unary op hop (termAtCell inputs (args 0))
    | .binary op hop, args => binary op hop (termAtCell inputs (args 0)) (termAtCell inputs (args 1))
    | .read r, args => (inputs r).readTerm (termAtCell inputs (args 0))

theorem eval_termAtCell (reals : ρ → ℕ → ℕ) (inputs : σ → CellInput ρ)
    (t : Term σ n) (xs : Fin (2 + n) → ℕ) :
    eval reals (termAtCell inputs t) xs =
      eval (cellParameters reals inputs xs) t (xs ∘ Fin.natAdd 2) := by
  induction t with
  | var i =>
      rcases i with impossible | i
      · exact impossible.elim
      · rfl
  | func f ts ih =>
      cases f with
      | numeral k => rfl
      | unary op hop =>
          change eval reals (unary op hop (termAtCell inputs (ts 0))) xs =
            op (eval (cellParameters reals inputs xs) (ts 0) (xs ∘ Fin.natAdd 2))
          rw [eval_unary, ih 0]
      | binary op hop =>
          change eval reals
              (binary op hop (termAtCell inputs (ts 0)) (termAtCell inputs (ts 1))) xs =
            op (eval (cellParameters reals inputs xs) (ts 0) (xs ∘ Fin.natAdd 2))
              (eval (cellParameters reals inputs xs) (ts 1) (xs ∘ Fin.natAdd 2))
          rw [eval_binary, ih 0, ih 1]
      | read r =>
          change eval reals ((inputs r).readTerm (termAtCell inputs (ts 0))) xs =
            cellParameters reals inputs xs r
              (eval (cellParameters reals inputs xs) (ts 0) (xs ∘ Fin.natAdd 2))
          rw [eval_readTerm, ih 0] <;> rfl

/-- Interpret an existing first-order formula at the cell specified by
the two leading number variables. -/
def formulaAtCell (inputs : σ → CellInput ρ) (φ : Formula σ n) : Formula ρ (2 + n) :=
  φ.mapTermRel (g := fun k => 2 + k) (fun _ => termAtCell inputs) (fun _ r => r) (fun _ => id)

theorem holds_formulaAtCell (reals : ρ → ℕ → ℕ) (inputs : σ → CellInput ρ)
    (φ : Formula σ n) (xs : Fin (2 + n) → ℕ) :
    Holds reals (formulaAtCell inputs φ) xs ↔
      Holds (cellParameters reals inputs xs) φ (xs ∘ Fin.natAdd 2) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
      simp only [formulaAtCell, FirstOrder.Language.BoundedFormula.mapTermRel, holds_equal,
        eval_termAtCell]
  | rel rel ts =>
      cases rel
      change eval reals (termAtCell inputs (ts 0)) xs <
          eval reals (termAtCell inputs (ts 1)) xs ↔
        eval (cellParameters reals inputs xs) (ts 0) (xs ∘ Fin.natAdd 2) <
          eval (cellParameters reals inputs xs) (ts 1) (xs ∘ Fin.natAdd 2)
      simp only [eval_termAtCell]
  | imp φ ψ ihφ ihψ =>
      change (Holds reals (formulaAtCell inputs φ) xs → Holds reals (formulaAtCell inputs ψ) xs) ↔
        (Holds (cellParameters reals inputs xs) φ (xs ∘ Fin.natAdd 2) →
          Holds (cellParameters reals inputs xs) ψ (xs ∘ Fin.natAdd 2))
      rw [ihφ xs, ihψ xs]
  | all φ ih =>
      change (∀ value : ℕ, Holds reals (formulaAtCell inputs φ) (Fin.snoc xs value)) ↔
        ∀ value : ℕ, Holds (cellParameters reals inputs xs) φ
          (Fin.snoc (xs ∘ Fin.natAdd 2) value)
      apply forall_congr'
      intro value
      rw [ih (Fin.snoc xs value), cellParameters_snoc, Fin.snoc_comp_natAdd]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
