module

public import Mathlib.Logic.Encodable.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# Well-founded real codes for sets in a countably generated sigma-algebra

A code is a real in Baire space. It labels finite paths in a countably
branching tree, with leaves numbered by a fixed generating sequence.
The interpretation is relative to that sequence.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

open Set MeasurableSpace

/-- A finite sequence of child indices addresses a node of the code. -/
abbrev Address := List ℕ

/-- Numeric labels: 0 is empty, 1 is complement, 2 is union, and
`n + 3` is the generator numbered `n`. -/
abbrev Labels := Address → ℕ

/-- Only the zero child of a complement and the numbered children of
a union are active. -/
def Child (labels : Labels) (q p : Address) : Prop :=
  ∃ n : ℕ, q = p ++ [n] ∧ (labels p = 2 ∨ labels p = 1 ∧ n = 0)

/-- The label at a path is stored at its fixed natural-number encoding. -/
def labelsOfReal (r : ℕ → ℕ) : Labels :=
  fun p => r (Encodable.encode p)

/-- Serialize labels as a real, filling unused numbers with zero. -/
def serialize (labels : Labels) : ℕ → ℕ :=
  fun n => ((Encodable.decode (α := List ℕ) n).map labels).getD 0

@[simp] theorem labelsOfReal_serialize (labels : Labels) :
    labelsOfReal (serialize labels) = labels := by
  funext p
  simp [labelsOfReal, serialize, Encodable.encodek]

/-- The recursive interpretation of the labeled tree at an address. -/
inductive DenotesAt {X : Type*} (labels : Labels) (generators : ℕ → Set X) :
    Address → Set X → Prop
  | empty {p} : labels p = 0 → DenotesAt labels generators p ∅
  | basic {p} (n : ℕ) : labels p = n + 3 → DenotesAt labels generators p (generators n)
  | compl {p S} : labels p = 1 → DenotesAt labels generators (p ++ [0]) S →
      DenotesAt labels generators p Sᶜ
  | iUnion {p} (S : ℕ → Set X) : labels p = 2 →
      (∀ n, DenotesAt labels generators (p ++ [n]) (S n)) →
      DenotesAt labels generators p (⋃ n, S n)

/-- A real represents a set if its reachable tree is well-founded and
its root has the given denotation. -/
def Represents {X : Type*} (generators : ℕ → Set X) (r : ℕ → ℕ) (S : Set X) : Prop :=
  Acc (Child (labelsOfReal r)) [] ∧ DenotesAt (labelsOfReal r) generators [] S

/-- The same labels give the same membership test at points that agree
on every numbered generator, even on different carriers. -/
theorem DenotesAt.mem_iff_of_generatorAgreement {X Y : Type*} {labels : Labels}
    {g : ℕ → Set X} {k : ℕ → Set Y} {p : Address} {S : Set X} {T : Set Y}
    {x : X} {y : Y} (hGenerators : ∀ n, x ∈ g n ↔ y ∈ k n)
    (hS : DenotesAt labels g p S) (hT : DenotesAt labels k p T) :
    x ∈ S ↔ y ∈ T := by
  induction hS generalizing T with
  | empty h0 =>
      cases hT with
      | empty _ => simp
      | basic n hn => omega
      | compl h1 _ => omega
      | iUnion S h2 _ => omega
  | basic n hn =>
      cases hT with
      | empty h0 => omega
      | basic m hm =>
          have h : n = m := by omega
          simpa only [← h] using hGenerators n
      | compl h1 _ => omega
      | iUnion S h2 _ => omega
  | compl h1 _ ih =>
      cases hT with
      | empty h0 => omega
      | basic n hn => omega
      | compl _ hOther => exact not_congr (ih hOther)
      | iUnion S h2 _ => omega
  | iUnion S h2 _ ih =>
      cases hT with
      | empty h0 => omega
      | basic n hn => omega
      | compl h1 _ => omega
      | iUnion T _ hOther =>
          simp only [mem_iUnion]
          exact exists_congr fun n => ih n (hOther n)

/-- A code has at most one denotation for a fixed generating sequence. -/
theorem Represents.unique {X : Type*} {generators : ℕ → Set X}
    {r : ℕ → ℕ} {S T : Set X} (hS : Represents generators r S)
    (hT : Represents generators r T) : S = T := by
  ext x
  exact hS.2.mem_iff_of_generatorAgreement (fun _ => Iff.rfl) hT.2

private theorem denotesAt_measurableSet {X : Type*} [MeasurableSpace X]
    {labels : Labels} {generators : ℕ → Set X}
    (hGenerators : ∀ n, MeasurableSet (generators n))
    {p : Address} {S : Set X} (hS : DenotesAt labels generators p S) : MeasurableSet S := by
  induction hS with
  | empty _ => exact MeasurableSet.empty
  | basic n _ => exact hGenerators n
  | compl _ _ ih => exact ih.compl
  | iUnion _ _ _ ih => exact MeasurableSet.iUnion ih

/-- The denotation is measurable when every generator is measurable. -/
theorem Represents.measurableSet {X : Type*} [MeasurableSpace X]
    {generators : ℕ → Set X} (hGenerators : ∀ n, MeasurableSet (generators n))
    {r : ℕ → ℕ} {S : Set X} (hS : Represents generators r S) : MeasurableSet S :=
  denotesAt_measurableSet hGenerators hS.2

private inductive Expression
  | empty
  | basic (n : ℕ)
  | compl (S : Expression)
  | iUnion (S : ℕ → Expression)

private def Expression.eval {X : Type*} (g : ℕ → Set X) : Expression → Set X
  | .empty => ∅
  | .basic n => g n
  | .compl S => (S.eval g)ᶜ
  | .iUnion S => ⋃ n, (S n).eval g

private def Expression.labels : Expression → Labels
  | .empty, _ => 0
  | .basic n, [] => n + 3
  | .basic _, _ :: _ => 0
  | .compl _, [] => 1
  | .compl S, i :: p => if i = 0 then S.labels p else 0
  | .iUnion _, [] => 2
  | .iUnion S, i :: p => (S i).labels p

private theorem acc_cons (labels : Labels) (i : ℕ) {p : Address}
    (h : Acc (Child (fun q => labels (i :: q))) p) :
    Acc (Child labels) (i :: p) := by
  induction h with
  | intro p _ ih =>
      refine Acc.intro (i :: p) ?_
      rintro _ ⟨n, rfl, hn⟩
      exact ih (p ++ [n]) ⟨n, rfl, hn⟩

private theorem Expression.accessible (S : Expression) : Acc (Child S.labels) [] := by
  induction S with
  | empty =>
      refine Acc.intro [] ?_
      rintro _ ⟨n, _, hn⟩
      simp [Expression.labels] at hn
  | basic k =>
      refine Acc.intro [] ?_
      rintro _ ⟨n, _, hn⟩
      simp only [Expression.labels] at hn
      rcases hn with hn | ⟨hn, _⟩ <;> omega
  | compl S ih =>
      refine Acc.intro [] ?_
      rintro _ ⟨n, rfl, hn⟩
      have hn0 : n = 0 := by simpa [Expression.labels] using hn
      subst n
      apply acc_cons
      simpa [Expression.labels] using ih
  | iUnion S ih =>
      refine Acc.intro [] ?_
      rintro _ ⟨n, rfl, _⟩
      apply acc_cons
      exact ih n

private theorem Expression.denotesAt {X : Type*} (g : ℕ → Set X)
    (S : Expression) {labels : Labels} {p : Address}
    (hLabels : ∀ q : Address, labels (p ++ q) = S.labels q) :
    DenotesAt labels g p (S.eval g) := by
  induction S generalizing p with
  | empty =>
      exact .empty (by simpa [Expression.labels] using hLabels [])
  | basic n =>
      exact .basic n (by simpa [Expression.labels] using hLabels [])
  | compl S ih =>
      refine .compl (by simpa [Expression.labels] using hLabels []) (ih ?_)
      intro q
      simpa [List.append_assoc, Expression.labels] using hLabels (0 :: q)
  | iUnion S ih =>
      refine .iUnion (fun i => (S i).eval g) (by simpa [Expression.labels] using hLabels []) ?_
      intro i
      apply ih i
      intro q
      simpa [List.append_assoc, Expression.labels] using hLabels (i :: q)

private theorem exists_expression {X : Type*} (g : ℕ → Set X) {S : Set X}
    (hS : @MeasurableSet X (generateFrom (range g)) S) :
    ∃ e : Expression, e.eval g = S := by
  change GenerateMeasurable (range g) S at hS
  induction hS with
  | basic u hu =>
      obtain ⟨n, rfl⟩ := hu
      exact ⟨.basic n, rfl⟩
  | empty => exact ⟨.empty, rfl⟩
  | compl u _ ih =>
      obtain ⟨e, rfl⟩ := ih
      exact ⟨.compl e, rfl⟩
  | iUnion U _ ih =>
      choose e he using ih
      refine ⟨.iUnion e, ?_⟩
      change (⋃ n, (e n).eval g) = ⋃ n, U n
      simp only [he]

/-- Every set generated by a specified countable sequence has a real code. -/
theorem exists_realCode_of_generateFrom {X : Type*} (g : ℕ → Set X) {S : Set X}
    (hS : @MeasurableSet X (generateFrom (range g)) S) :
    ∃ r : ℕ → ℕ, Represents g r S := by
  obtain ⟨e, rfl⟩ := exists_expression g hS
  refine ⟨serialize e.labels, ?_⟩
  simp only [Represents, labelsOfReal_serialize]
  exact ⟨e.accessible, e.denotesAt g (fun _ => rfl)⟩

/-- A fixed countable generating sequence may be used for every
measurable set on the carrier. -/
theorem exists_realCode_of_measurableSet {X : Type*} [m : MeasurableSpace X]
    (g : ℕ → Set X) (hg : generateFrom (range g) = m) {S : Set X}
    (hS : MeasurableSet S) : ∃ r : ℕ → ℕ, Represents g r S :=
  exists_realCode_of_generateFrom g
    ((congrArg (fun space : MeasurableSpace X => @MeasurableSet X space S) hg).mpr hS)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode
