module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBoundednessStatement
public import Mathlib.Logic.Denumerable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation

open FirstOrder

/-- A symbol carries its arity and its function or relation sort. -/
abbrev Symbol (L : Language.{0, 0}) := Σ n, L.Functions n ⊕ L.Relations n

abbrev Tuple (L : Language.{0, 0}) := Σ s : Symbol L, Fin s.1 → ℕ

abbrev Argument (L : Language.{0, 0}) := Σ t : Tuple L, Fin t.1.1

/-- The proper vertices consist of elements, one truth vertex, symbol tuples,
and a separate vertex for each position in each symbol tuple. -/
abbrev Vertex (L : Language.{0, 0}) := (ℕ ⊕ Unit) ⊕ (Tuple L ⊕ Argument L)

abbrev Color (L : Language.{0, 0}) := (Unit ⊕ Unit) ⊕ (Symbol L ⊕ ℕ)

variable {L : Language.{0, 0}}

abbrev element (n : ℕ) : Vertex L := .inl (.inl n)

abbrev truth : Vertex L := .inl (.inr ())

abbrev tuple (t : Tuple L) : Vertex L := .inr (.inl t)

abbrev argument (t : Tuple L) (i : Fin t.1.1) : Vertex L := .inr (.inr ⟨t, i⟩)

abbrev functionTuple {n : ℕ} (f : L.Functions n) (t : Fin n → ℕ) : Tuple L :=
  ⟨⟨n, .inl f⟩, t⟩

abbrev relationTuple {n : ℕ} (r : L.Relations n) (t : Fin n → ℕ) : Tuple L :=
  ⟨⟨n, .inr r⟩, t⟩

def colorOf : Vertex L → Color L
  | .inl (.inl _) => .inl (.inl ())
  | .inl (.inr _) => .inl (.inr ())
  | .inr (.inl t) => .inr (.inl t.1)
  | .inr (.inr a) => .inr (.inr a.2.val)

/-- The edges record incidence, tuple positions, function values, and relation truth.
All tuples are present, including the empty tuple for nullary symbols. -/
noncomputable def languageEdges (c : LanguageCode L) : Vertex L → Vertex L → Bool := by
  classical
  exact fun
    | .inr (.inl t), .inr (.inr a) => decide (t = a.1)
    | .inr (.inr a), .inl (.inl k) => decide (a.1.2 a.2 = k)
    | .inr (.inl ⟨⟨n, .inl f⟩, t⟩), .inl (.inl k) => decide (c.1 n f t = k)
    | .inr (.inl ⟨⟨n, .inr r⟩, t⟩), .inl (.inr _) => c.2 n r t
    | _, _ => false

theorem languageEdges_loopless (c : LanguageCode L) (v : Vertex L) :
    languageEdges c v v = false := by
  rcases v with (n | u) | (⟨⟨n, f | r⟩, t⟩ | a) <;> rfl

theorem languageEdges_tuple_argument_eq_true (c : LanguageCode L)
    (s t : Tuple L) (j : Fin t.1.1) :
    languageEdges c (tuple s) (argument t j) = true ↔ s = t := by
  classical
  exact of_eq decide_eq_true_eq

theorem languageEdges_argument_element_eq_true (c : LanguageCode L)
    (t : Tuple L) (i : Fin t.1.1) (k : ℕ) :
    languageEdges c (argument t i) (element k) = true ↔ t.2 i = k :=
  of_eq decide_eq_true_eq

theorem languageEdges_function_element_eq_true (c : LanguageCode L)
    {n : ℕ} (f : L.Functions n) (t : Fin n → ℕ) (k : ℕ) :
    languageEdges c (tuple (functionTuple f t)) (element k) = true ↔ c.1 n f t = k :=
  of_eq decide_eq_true_eq

theorem languageEdges_relation_truth (c : LanguageCode L)
    {n : ℕ} (r : L.Relations n) (t : Fin n → ℕ) :
    languageEdges c (tuple (relationTuple r t)) truth = c.2 n r t := rfl

theorem continuous_languageEdges_coordinate (x y : Vertex L) :
    Continuous (fun c : LanguageCode L ↦ languageEdges c x y) := by
  rcases x with (i | u) | (⟨⟨n, f | r⟩, t⟩ | a) <;>
    rcases y with (j | v) | (s | b) <;> try exact continuous_const
  · have h : Continuous (fun c : LanguageCode L ↦ c.1 n f t) :=
      (continuous_apply t).comp ((continuous_apply f).comp
        ((continuous_apply n).comp continuous_fst))
    exact (continuous_of_discreteTopology : Continuous (fun k : ℕ ↦ decide (k = j))).comp h
  · exact (continuous_apply t).comp ((continuous_apply r).comp
      ((continuous_apply n).comp continuous_snd))

/-- The countable colors get labels fixed by the language. -/
noncomputable def colorEmbedding (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) : Color L ↪ ℕ := by
  letI : ∀ n, Countable (L.Functions n) := hFunctions
  letI : ∀ n, Countable (L.Relations n) := hRelations
  let h := Countable.exists_injective_nat (Color L)
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/-- The vertex enumeration depends only on the language. The outer ℕ is the marker set. -/
noncomputable def vertexEnumeration (hFunctions : ∀ n, Countable (L.Functions n))
    (hRelations : ∀ n, Countable (L.Relations n)) : (ℕ ⊕ Vertex L) ≃ ℕ := by
  letI : ∀ n, Countable (L.Functions n) := hFunctions
  letI : ∀ n, Countable (L.Relations n) := hRelations
  letI : ∀ s : Symbol L, Countable (Fin s.1 → ℕ) := fun _ ↦ inferInstance
  letI : Infinite (ℕ ⊕ Vertex L) := Infinite.of_injective Sum.inl Sum.inl_injective
  exact Classical.choice (inferInstance : Nonempty ((ℕ ⊕ Vertex L) ≃ ℕ))

/-- Relabel the coordinates while keeping the symbol fixed. -/
def tuplePerm (σ : Equiv.Perm ℕ) : Equiv.Perm (Tuple L) :=
  Equiv.sigmaCongrRight fun s ↦ Equiv.piCongrRight fun _ : Fin s.1 ↦ σ

@[simp] theorem tuplePerm_symbol (σ : Equiv.Perm ℕ) (t : Tuple L) :
    (tuplePerm σ t).1 = t.1 := rfl

def argumentPerm (σ : Equiv.Perm ℕ) : Equiv.Perm (Argument L) :=
  Equiv.sigmaCongr (tuplePerm σ) fun t ↦ Equiv.refl (Fin t.1.1)

def vertexPerm (σ : Equiv.Perm ℕ) : Equiv.Perm (Vertex L) :=
  Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl Unit))
    (Equiv.sumCongr (tuplePerm σ) (argumentPerm σ))

@[simp] theorem vertexPerm_element (σ : Equiv.Perm ℕ) (n : ℕ) :
    vertexPerm (L := L) σ (element n) = element (σ n) := rfl

@[simp] theorem vertexPerm_truth (σ : Equiv.Perm ℕ) :
    vertexPerm (L := L) σ truth = truth := rfl

@[simp] theorem vertexPerm_tuple (σ : Equiv.Perm ℕ) (t : Tuple L) :
    vertexPerm σ (tuple t) = tuple (tuplePerm σ t) := rfl

@[simp] theorem vertexPerm_argument (σ : Equiv.Perm ℕ) (t : Tuple L) (i : Fin t.1.1) :
    vertexPerm σ (argument t i) = argument (tuplePerm σ t) i := rfl

theorem colorOf_vertexPerm (σ : Equiv.Perm ℕ) (v : Vertex L) :
    colorOf v = colorOf (vertexPerm σ v) := by
  rcases v with (n | u) | (t | a)
  · rfl
  · cases u
    rfl
  · rfl
  · rcases a with ⟨t, i⟩
    rfl

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.FriedmanBinaryRelation
