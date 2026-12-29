module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.WellFounded

/-!
# Jech's well-founded recursion theorem

This module proves the predecessor-restriction form of Jech, *Set Theory*, 3rd
Millennium Edition (Springer, 2003), Chapter 6, Theorem 6.11; publisher record:
https://doi.org/10.1007/3-540-44761-X.

The source states the theorem for a well-founded relation E on a set P and a function G on
V x V. Here Set (Prod V V) is the set-coded graph type for a predecessor-restricted function.
The equation is exactly F(x) = G(x, F restricted to ext_E(x)), where ext_E(x) consists of the
E-predecessors of x.

This is the external well-founded-recursion interface only. In particular, this theorem does
not turn a model's internally well-founded relation into an externally well-founded relation and
does not assert that a recursion graph belongs to an arbitrary semantic ZFC model. Applying it to
Corazza's model-relative atomic Boolean valuation still requires a model-relativization and
amenability/definability bridge for the step operation.
-/

@[expose] public section

namespace Toolkit.Foundations.SetTheory.JechRecursion

universe u

/-- E is well-founded on P in the minimal-subset formulation: every nonempty subset of P has an
E-minimal element. The orientation is E y x, with y a predecessor of x. -/
def IsWellFoundedOn {V : Type u} (P : Set V) (E : V -> V -> Prop) : Prop :=
  forall S : Set V, S ⊆ P -> S.Nonempty ->
    exists x, x ∈ S ∧ forall y, y ∈ S -> ¬ E y x

/-- The graph of F restricted to the E-predecessors of x. -/
def predecessorGraph {V : Type u} (P : Set V) (E : V -> V -> Prop)
    (F : {x // x ∈ P} -> V) (x : {x // x ∈ P}) : Set (Prod V V) :=
  {p | exists y : {x // x ∈ P}, E y.1 x.1 ∧ p = (y.1, F y)}

/-- The Jech recursion equation on every x in P, with the recursive input equal to the actual
graph restriction to ext_E(x). -/
def SatisfiesRecursion {V : Type u} (P : Set V) (E : V -> V -> Prop)
    (G : V -> Set (Prod V V) -> V) (F : {x // x ∈ P} -> V) : Prop :=
  forall x, F x = G x.1 (predecessorGraph P E F x)

/-- **Well-founded recursion** (Jech, §6, Theorem 6.11).

For a well-founded relation E on the set P and a class function G on V x V, there is a unique
function F on P satisfying F(x) = G(x, F restricted to ext_E(x)). The statement is encoded using
the exact predecessor-restricted graph as G's second argument.

This is the external class-function theorem. It must not be instantiated with a mere external
operation when the desired conclusion is an internal graph in a semantic ZFC model; that application
needs an additional formalized relativization.
-/
theorem jech_ch6_theorem6_11 {V : Type u} (P : Set V) (E : V -> V -> Prop)
    (hE : IsWellFoundedOn P E) (G : V -> Set (Prod V V) -> V) :
    ∃! F : {x // x ∈ P} -> V, SatisfiesRecursion P E G F := by
  have hwf : WellFounded fun y x : {x // x ∈ P} ↦ E y.1 x.1 := by
    refine WellFounded.wellFounded_iff_has_min.mpr fun S hS ↦ ?_
    obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := hE (Subtype.val '' S) (by rintro _ ⟨x, _, rfl⟩; exact x.2)
      (hS.image _)
    exact ⟨x, hx, fun y hy ↦ hmin y.1 ⟨y, hy, rfl⟩⟩
  let F : {x // x ∈ P} → V := hwf.fix fun x F' ↦
    G x.1 {p | ∃ (y : {x // x ∈ P}) (h : E y.1 x.1), p = (y.1, F' y h)}
  have hF : SatisfiesRecursion P E G F := by
    intro x
    change hwf.fix _ x = _
    rw [hwf.fix_eq]
    congr 1
    ext p
    simp only [predecessorGraph, Set.mem_ofPred_eq, exists_prop]
    rfl
  refine ⟨F, hF, fun F' hF' ↦ funext fun x ↦ ?_⟩
  induction x using hwf.induction with
  | _ x ih =>
    rw [hF x, hF' x]
    congr 1
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [ih y hy]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [ih y hy]⟩

end Toolkit.Foundations.SetTheory.JechRecursion

end