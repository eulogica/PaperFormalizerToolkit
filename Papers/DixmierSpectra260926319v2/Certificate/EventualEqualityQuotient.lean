module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelReductionSaturation
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedResults
public import Mathlib.Data.Fintype.Pi

/-!
# The countable source relation for uniform orbit-closure reductions

Eventual equality on Cantor space is Borel, and each class is a countable union
of the finite sets obtained by changing a fixed finite prefix. Adding an unchanged
Borel parameter preserves these properties. The inverse-incidence construction
then applies to the exact source relation of the uniform reduction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

def eventualEqualitySetoid : Setoid (ℕ → Bool) where
  r := beckerKechrisE0
  iseqv := by
    constructor
    · intro a
      exact ⟨0, fun _ _ ↦ rfl⟩
    · intro a b hab
      obtain ⟨N, hN⟩ := hab
      exact ⟨N, fun n hn ↦ (hN n hn).symm⟩
    · intro a b c hab hbc
      obtain ⟨N, hN⟩ := hab
      obtain ⟨M, hM⟩ := hbc
      exact ⟨max N M, fun n hn ↦ (hN n ((le_max_left N M).trans hn)).trans
        (hM n ((le_max_right N M).trans hn))⟩

theorem measurableSet_beckerKechrisE0 :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | beckerKechrisE0 p.1 p.2} := by
  let equalAt (n : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | p.1 n = p.2 n}
  have hEqualAt (n : ℕ) : MeasurableSet (equalAt n) :=
    measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
      ((measurable_pi_apply n).comp measurable_snd)
  let tests (N n : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    if N ≤ n then equalAt n else univ
  have hTests (N n : ℕ) : MeasurableSet (tests N n) := by
    by_cases h : N ≤ n
    · simpa only [tests, if_pos h] using hEqualAt n
    · simpa only [tests, if_neg h] using
        (MeasurableSet.univ : MeasurableSet (univ : Set ((ℕ → Bool) × (ℕ → Bool))))
  have hEq :
      {p : (ℕ → Bool) × (ℕ → Bool) | beckerKechrisE0 p.1 p.2} = ⋃ N, ⋂ n, tests N n := by
    ext p
    constructor
    · rintro ⟨N, hN⟩
      refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter.2 fun n ↦ ?_⟩
      by_cases h : N ≤ n
      · simpa only [tests, if_pos h] using (show p ∈ equalAt n from hN n h)
      · simp [tests, h]
    · intro h
      obtain ⟨N, hN⟩ := Set.mem_iUnion.1 h
      refine ⟨N, fun n hn ↦ ?_⟩
      exact (show p ∈ equalAt n from by simpa only [tests, if_pos hn] using Set.mem_iInter.1 hN n)
  rw [hEq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter (hTests N)

private def replaceEventualPrefix (a : ℕ → Bool) (N : ℕ) (b : Fin N → Bool) (n : ℕ) : Bool :=
  if h : n < N then b ⟨n, h⟩ else a n

theorem countable_beckerKechrisE0_class (a : ℕ → Bool) :
    Set.Countable {b | beckerKechrisE0 a b} := by
  have hCount : (⋃ N : ℕ, range (replaceEventualPrefix a N)).Countable :=
    Set.countable_iUnion fun N ↦ Set.countable_range (replaceEventualPrefix a N)
  apply hCount.mono
  intro b hb
  obtain ⟨N, hN⟩ := hb
  refine Set.mem_iUnion.2 ⟨N, ⟨fun n : Fin N ↦ b n.val, ?_⟩⟩
  funext n
  by_cases hn : n < N
  · simp [replaceEventualPrefix, hn]
  · simp [replaceEventualPrefix, hn, hN n (Nat.le_of_not_gt hn)]

/-- The paper's quotient (2^\mathbb{N}/E_0) with Mathlib's quotient σ-algebra. -/
def eventualEqualityPresentation : BorelQuotientPresentation (ℕ → Bool) where
  relation := eventualEqualitySetoid
  relation_measurable := measurableSet_beckerKechrisE0

section Product

variable (D : Type*) [MeasurableSpace D] [StandardBorelSpace D]

/-- The product source relation `Δ_D × E₀` at TeX 3709. -/
def parametrizedEventualEqualityPresentation : BorelQuotientPresentation (D × (ℕ → Bool)) where
  relation :=
    { r := fun a b ↦ a.1 = b.1 ∧ beckerKechrisE0 a.2 b.2
      iseqv := by
        constructor
        · intro a
          exact ⟨rfl, eventualEqualitySetoid.iseqv.refl a.2⟩
        · intro a b hab
          exact ⟨hab.1.symm, eventualEqualitySetoid.iseqv.symm hab.2⟩
        · intro a b c hab hbc
          exact ⟨hab.1.trans hbc.1, eventualEqualitySetoid.iseqv.trans hab.2 hbc.2⟩ }
  relation_measurable := by
    have hParam : MeasurableSet {p : (D × (ℕ → Bool)) × (D × (ℕ → Bool)) |
        p.1.1 = p.2.1} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
    have hTail : MeasurableSet {p : (D × (ℕ → Bool)) × (D × (ℕ → Bool)) |
        beckerKechrisE0 p.1.2 p.2.2} :=
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurableSet_beckerKechrisE0
    exact hParam.inter hTail

theorem countable_parametrizedEventualEquality_class (a : D × (ℕ → Bool)) :
    Set.Countable {b | (parametrizedEventualEqualityPresentation D).relation.r a b} := by
  have hCount := (countable_beckerKechrisE0_class a.2).image
    (fun b : ℕ → Bool ↦ (a.1, b))
  apply hCount.mono
  intro b hb
  have h : a.1 = b.1 ∧ beckerKechrisE0 a.2 b.2 := hb
  exact ⟨b.2, h.2, Prod.ext h.1 rfl⟩

/-- The representative-level reduction in the uniform orbit-closure lemma induces
the claimed classwise Borel embedding once its Borel map has been constructed. -/
theorem classwiseBorelEmbedding_of_parametrizedE0_reduction
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (R : BorelQuotientPresentation X) (f : D × (ℕ → Bool) → X)
    (hf : Measurable f)
    (hReduce : ∀ a b, (a.1 = b.1 ∧ beckerKechrisE0 a.2 b.2) ↔ R.relation.r (f a) (f b)) :
    Nonempty (ClasswiseBorelEmbedding (parametrizedEventualEqualityPresentation D) R) :=
  classwiseBorelEmbedding_of_countable_reduction (parametrizedEventualEqualityPresentation D)
    R f hf hReduce (countable_parametrizedEventualEquality_class D)

end Product

end Papers.DixmierSpectra260926319v2.Certificate

end
