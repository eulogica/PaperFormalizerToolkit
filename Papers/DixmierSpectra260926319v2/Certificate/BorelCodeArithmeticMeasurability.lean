module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticLanguage
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Borel realization of number formulas with real parameters

Reading a real at a varying natural index is measurable by partitioning
the input space by that index. Number quantifiers in formulas become
countable intersections of measurable sets.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

open Set

universe u v

variable {ρ : Type u} {n : ℕ}

/-- Jointly read a measurable real at a measurable natural index. -/
theorem measurable_readAt {A : Type v} [MeasurableSpace A]
    {f : A → ℕ → ℕ} {index : A → ℕ} (hf : Measurable f) (hi : Measurable index) :
    Measurable (fun x => f x (index x)) := by
  intro U hU
  have hSplit : (fun x => f x (index x)) ⁻¹' U =
      ⋃ j : ℕ, {x | index x = j} ∩ {x | f x j ∈ U} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨index x, rfl, hx⟩
    · rintro ⟨j, hj, hx⟩
      rw [hj]
      exact hx
  rw [hSplit]
  apply MeasurableSet.iUnion
  intro j
  have hIndex : MeasurableSet {x | index x = j} := hi (measurableSet_singleton j)
  have hValue : MeasurableSet {x | f x j ∈ U} := ((measurable_pi_apply j).comp hf) hU
  exact hIndex.inter hValue

/-- A number term is measurable in all of its real parameters. -/
theorem measurable_arithmeticEval (t : Term ρ n) (xs : Fin n → ℕ) :
    Measurable (fun reals : ρ → ℕ → ℕ => eval reals t xs) := by
  induction t with
  | var i =>
      rcases i with impossible | i
      · exact impossible.elim
      · change Measurable (fun _ : ρ → ℕ → ℕ => xs i)
        exact measurable_const
  | func f args ih =>
      cases f with
      | numeral j =>
          change Measurable (fun _ : ρ → ℕ → ℕ => j)
          exact measurable_const
      | unary op _ =>
          change Measurable (fun reals => op (eval reals (args 0) xs))
          exact (measurable_of_countable op).comp (ih 0)
      | binary op _ =>
          change Measurable (fun reals => op (eval reals (args 0) xs) (eval reals (args 1) xs))
          exact (measurable_of_countable (fun p : ℕ × ℕ => op p.1 p.2)).comp
            ((ih 0).prodMk (ih 1))
      | read r =>
          change Measurable (fun reals : ρ → ℕ → ℕ => reals r (eval reals (args 0) xs))
          exact measurable_readAt (measurable_pi_apply r) (ih 0)

private theorem measurableSet_natComparison {A : Type v} [MeasurableSpace A]
    {f g : A → ℕ} (hf : Measurable f) (hg : Measurable g) (comparison : ℕ → ℕ → Prop) :
    MeasurableSet {x | comparison (f x) (g x)} :=
  (hf.prodMk hg) ({p : ℕ × ℕ | comparison p.1 p.2}.to_countable.measurableSet)

/-- A number formula defines a measurable set of its real parameters. -/
theorem measurableSet_arithmeticHolds (φ : Formula ρ n) (xs : Fin n → ℕ) :
    MeasurableSet {reals : ρ → ℕ → ℕ | Holds reals φ xs} := by
  induction φ with
  | falsum =>
      change MeasurableSet (∅ : Set (ρ → ℕ → ℕ))
      exact MeasurableSet.empty
  | equal t s =>
      change MeasurableSet {reals | eval reals t xs = eval reals s xs}
      exact measurableSet_natComparison (measurable_arithmeticEval t xs)
        (measurable_arithmeticEval s xs) (· = ·)
  | rel r args =>
      cases r
      change MeasurableSet {reals | eval reals (args 0) xs < eval reals (args 1) xs}
      exact measurableSet_natComparison (measurable_arithmeticEval (args 0) xs)
        (measurable_arithmeticEval (args 1) xs) (· < ·)
  | imp φ ψ ihφ ihψ =>
      have hSplit : {reals : ρ → ℕ → ℕ | Holds reals (φ.imp ψ) xs} =
          {reals | Holds reals φ xs}ᶜ ∪ {reals | Holds reals ψ xs} := by
        classical
        ext reals
        by_cases h : Holds reals φ xs <;> simp [h]
      rw [hSplit]
      exact (ihφ xs).compl.union (ihψ xs)
  | all φ ih =>
      have hSplit : {reals : ρ → ℕ → ℕ | Holds reals (.all φ) xs} =
          ⋂ value : ℕ, {reals | Holds reals φ (Fin.snoc xs value)} := by
        ext reals
        simp only [mem_setOf_eq, mem_iInter, holds_all]
      rw [hSplit]
      exact MeasurableSet.iInter fun value => ih (Fin.snoc xs value)

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
