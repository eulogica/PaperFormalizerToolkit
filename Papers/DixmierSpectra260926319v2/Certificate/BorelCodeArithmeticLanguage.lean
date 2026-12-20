module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.ModelTheory.Semantics

/-!
# First-order arithmetic with named real parameters

The domain of the structure is the naturals. Function symbols comprise
numerals, unary and binary primitive recursive operations on naturals,
and evaluations of the named real parameters.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open FirstOrder

universe u

/-- A real parameter enters the language through its unary evaluation symbol. -/
inductive FunctionSymbol (ρ : Type u) : ℕ → Type u where
  | numeral (k : ℕ) : FunctionSymbol ρ 0
  | unary (f : ℕ → ℕ) (hf : Primrec f) : FunctionSymbol ρ 1
  | binary (f : ℕ → ℕ → ℕ) (hf : Primrec₂ f) : FunctionSymbol ρ 2
  | read (r : ρ) : FunctionSymbol ρ 1

/-- Strict inequality on naturals is the sole relation symbol. -/
inductive RelationSymbol : ℕ → Type where
  | less : RelationSymbol 2

def language (ρ : Type u) : FirstOrder.Language.{u, 0} :=
  ⟨FunctionSymbol ρ, RelationSymbol⟩

/-- Interpret each real symbol by the specified function on the naturals. -/
def natStructure {ρ : Type u} (reals : ρ → ℕ → ℕ) : (language ρ).Structure ℕ where
  funMap
    | .numeral k, _ => k
    | .unary f _, a => f (a 0)
    | .binary f _, a => f (a 0) (a 1)
    | .read r, a => reals r (a 0)
  RelMap
    | .less, a => a 0 < a 1

abbrev Term (ρ : Type u) (n : ℕ) := (language ρ).Term (Empty ⊕ Fin n)

abbrev Formula (ρ : Type u) (n : ℕ) := (language ρ).BoundedFormula Empty n

variable {ρ : Type u} {n : ℕ}

def level (i : Fin n) : Term ρ n :=
  .var (.inr i)

def number (k : ℕ) : Term ρ n :=
  Language.Constants.term (L := language ρ) (FunctionSymbol.numeral k)

def read (r : ρ) (t : Term ρ n) : Term ρ n :=
  Language.Functions.apply₁ (L := language ρ) (FunctionSymbol.read r) t

def unary (f : ℕ → ℕ) (hf : Primrec f) (t : Term ρ n) : Term ρ n :=
  Language.Functions.apply₁ (L := language ρ) (FunctionSymbol.unary f hf) t

def binary (f : ℕ → ℕ → ℕ) (hf : Primrec₂ f) (t s : Term ρ n) : Term ρ n :=
  Language.Functions.apply₂ (L := language ρ) (FunctionSymbol.binary f hf) t s

def less (t s : Term ρ n) : Formula ρ n :=
  Language.Relations.boundedFormula₂ (L := language ρ) RelationSymbol.less t s

/-- Evaluate a term in the natural-number structure. -/
def eval (reals : ρ → ℕ → ℕ) (t : Term ρ n) (xs : Fin n → ℕ) : ℕ :=
  letI := natStructure reals
  t.realize (Sum.elim Empty.elim xs)

/-- Realization of a formula with the specified natural variable assignment. -/
def Holds (reals : ρ → ℕ → ℕ) (φ : Formula ρ n) (xs : Fin n → ℕ) : Prop :=
  letI := natStructure reals
  φ.Realize Empty.elim xs

variable (reals : ρ → ℕ → ℕ) (xs : Fin n → ℕ)

@[simp] theorem eval_level (i : Fin n) : eval reals (level i) xs = xs i := rfl

@[simp] theorem eval_number (k : ℕ) : eval reals (number k) xs = k := rfl

@[simp] theorem eval_read (r : ρ) (t : Term ρ n) :
    eval reals (read r t) xs = reals r (eval reals t xs) := rfl

@[simp] theorem eval_unary (f : ℕ → ℕ) (hf : Primrec f) (t : Term ρ n) :
    eval reals (unary f hf t) xs = f (eval reals t xs) := rfl

@[simp] theorem eval_binary (f : ℕ → ℕ → ℕ) (hf : Primrec₂ f) (t s : Term ρ n) :
    eval reals (binary f hf t s) xs = f (eval reals t xs) (eval reals s xs) := rfl

@[simp] theorem holds_equal (t s : Term ρ n) :
    Holds reals (.equal t s) xs ↔ eval reals t xs = eval reals s xs := Iff.rfl

@[simp] theorem holds_less (t s : Term ρ n) :
    Holds reals (less t s) xs ↔ eval reals t xs < eval reals s xs := Iff.rfl

@[simp] theorem holds_imp (φ ψ : Formula ρ n) :
    Holds reals (φ.imp ψ) xs ↔ (Holds reals φ xs → Holds reals ψ xs) := Iff.rfl

@[simp] theorem holds_inf (φ ψ : Formula ρ n) :
    Holds reals (φ ⊓ ψ) xs ↔ (Holds reals φ xs ∧ Holds reals ψ xs) := by
  simp only [Holds, Language.BoundedFormula.realize_inf]

@[simp] theorem holds_sup (φ ψ : Formula ρ n) :
    Holds reals (φ ⊔ ψ) xs ↔ (Holds reals φ xs ∨ Holds reals ψ xs) := by
  simp only [Holds, Language.BoundedFormula.realize_sup]

@[simp] theorem holds_iff (φ ψ : Formula ρ n) :
    Holds reals (φ.iff ψ) xs ↔ (Holds reals φ xs ↔ Holds reals ψ xs) := by
  simp only [Holds, Language.BoundedFormula.realize_iff]

@[simp] theorem holds_all (φ : Formula ρ (n + 1)) :
    Holds reals (.all φ) xs ↔ ∀ k : ℕ, Holds reals φ (Fin.snoc xs k) := Iff.rfl

@[simp] theorem holds_ex (φ : Formula ρ (n + 1)) :
    Holds reals φ.ex xs ↔ ∃ k : ℕ, Holds reals φ (Fin.snoc xs k) := by
  simp only [Holds, Language.BoundedFormula.realize_ex]

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
