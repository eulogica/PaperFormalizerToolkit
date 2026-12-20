module

public import Papers.DixmierSpectra260926319v2.Certificate.EventualEqualityQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedClasswiseResults
public import Mathlib.Logic.Denumerable
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Repeating the bits of a Borel parameter in an eventual-equality reduction

Use separate coordinates for the input sequence and for infinitely many copies
of each parameter bit. Finiteness of the disagreement set then detects equality
of the parameters and eventual equality of the input sequences.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

theorem beckerKechrisE0_iff_finite_disagreement (a b : ℕ → Bool) :
    beckerKechrisE0 a b ↔ {n | a n ≠ b n}.Finite := by
  rw [Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra h
    exact hn (hN n (Nat.le_of_lt (lt_of_not_ge h)))
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    by_contra hne
    exact (Nat.not_succ_le_self N) (hn.trans (hN hne))

def repeatedBitCoordinate : ((ℕ × ℕ) ⊕ ℕ) ≃ ℕ := Denumerable.eqv _

/-- Place the parameter bit `i` at every coordinate indexed by `(i,k)`.
The other coordinates carry the input sequence. -/
def encodeParametrizedE0 {D : Type*} (code : D → ℕ → Bool) (p : D × (ℕ → Bool)) (n : ℕ) :
    Bool :=
  match repeatedBitCoordinate.symm n with
  | .inl i => code p.1 i.1
  | .inr k => p.2 k

private theorem encode_at_parameter {D : Type*} (code : D → ℕ → Bool)
    (p : D × (ℕ → Bool)) (i k : ℕ) :
    encodeParametrizedE0 code p (repeatedBitCoordinate (.inl (i, k))) = code p.1 i := by
  simp only [encodeParametrizedE0, Equiv.symm_apply_apply]

private theorem encode_at_sequence {D : Type*} (code : D → ℕ → Bool)
    (p : D × (ℕ → Bool)) (k : ℕ) :
    encodeParametrizedE0 code p (repeatedBitCoordinate (.inr k)) = p.2 k := by
  simp only [encodeParametrizedE0, Equiv.symm_apply_apply]

theorem measurable_encodeParametrizedE0 {D : Type*} [MeasurableSpace D]
    {code : D → ℕ → Bool} (hCode : Measurable code) : Measurable (encodeParametrizedE0 code) := by
  apply measurable_pi_lambda
  intro n
  cases h : repeatedBitCoordinate.symm n with
  | inl i =>
    have hEval : Measurable (fun p : D × (ℕ → Bool) => code p.1 i.1) :=
      (hCode.comp measurable_fst).eval
    simpa only [encodeParametrizedE0, h] using hEval
  | inr k =>
    have hEval : Measurable (fun p : D × (ℕ → Bool) => p.2 k) := measurable_snd.eval
    simpa only [encodeParametrizedE0, h] using hEval

theorem encodeParametrizedE0_reduces {D : Type*} {code : D → ℕ → Bool}
    (hInject : Function.Injective code) (p q : D × (ℕ → Bool)) :
    (p.1 = q.1 ∧ beckerKechrisE0 p.2 q.2) ↔
      beckerKechrisE0 (encodeParametrizedE0 code p) (encodeParametrizedE0 code q) := by
  rw [beckerKechrisE0_iff_finite_disagreement p.2 q.2,
    beckerKechrisE0_iff_finite_disagreement]
  let S := {k | p.2 k ≠ q.2 k}
  let T := {n | encodeParametrizedE0 code p n ≠ encodeParametrizedE0 code q n}
  change (p.1 = q.1 ∧ S.Finite) ↔ T.Finite
  constructor
  · rintro ⟨hParam, hFinite⟩
    apply (hFinite.image (fun k ↦ repeatedBitCoordinate (.inr k))).subset
    intro n hn
    cases he : repeatedBitCoordinate.symm n with
    | inl i =>
      exact (hn (by simp [encodeParametrizedE0, he, hParam])).elim
    | inr k =>
      have hAt : repeatedBitCoordinate (.inr k) = n :=
        he ▸ repeatedBitCoordinate.apply_symm_apply n
      refine ⟨k, ?_, hAt⟩
      change p.2 k ≠ q.2 k
      intro hEq
      apply hn
      simp only [encodeParametrizedE0, he, hEq]
  · intro hFinite
    refine ⟨hInject (funext fun i ↦ ?_), ?_⟩
    · by_contra hNe
      let f (k : ℕ) := repeatedBitCoordinate (.inl (i, k))
      have hfi : Function.Injective f := fun _ _ h ↦
        congrArg Prod.snd (Sum.inl.inj (repeatedBitCoordinate.injective h))
      have hSubset : range f ⊆ T := by
        rintro _ ⟨k, rfl⟩
        simpa only [T, f, mem_setOf_eq, encode_at_parameter] using hNe
      exact Set.infinite_range_of_injective hfi (hFinite.subset hSubset)
    · let f (k : ℕ) := repeatedBitCoordinate (.inr k)
      have hfi : Function.Injective f := fun _ _ h ↦
        Sum.inr.inj (repeatedBitCoordinate.injective h)
      have hPre : f ⁻¹' T = S := by
        ext k
        simp only [T, S, f, mem_preimage, mem_setOf_eq, encode_at_sequence]
      rw [← hPre]
      exact Set.Finite.preimage hfi.injOn hFinite

/-- A nonempty standard Borel parameter space times `E₀` is classwise Borel
equivalent to `E₀`. Both reductions use the same argument for Borel inverse
lifts on their images as the uniform orbit-closure reduction. -/
theorem parametrizedEventualEquality_classwise_equiv (D : Type*) [MeasurableSpace D]
    [StandardBorelSpace D] (d : D) :
    Nonempty (MeasurableCantorBernstein.ClasswiseBorelEquivalence
      (parametrizedEventualEqualityPresentation D)
      eventualEqualityPresentation) := by
  obtain ⟨c, hc, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated D
  obtain ⟨F⟩ := classwiseBorelEmbedding_of_parametrizedE0_reduction
    D eventualEqualityPresentation (encodeParametrizedE0 c)
    (measurable_encodeParametrizedE0 hc) (encodeParametrizedE0_reduces hi)
  let r (a : ℕ → Bool) := (d, a)
  have hr : Measurable r := measurable_const.prodMk measurable_id
  have hReduce (a b : ℕ → Bool) : eventualEqualityPresentation.relation.r a b ↔
      (parametrizedEventualEqualityPresentation D).relation.r (r a) (r b) := by
    change beckerKechrisE0 a b ↔ d = d ∧ beckerKechrisE0 a b
    exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  obtain ⟨R⟩ := classwiseBorelEmbedding_of_countable_reduction eventualEqualityPresentation
    (parametrizedEventualEqualityPresentation D) r hr hReduce countable_beckerKechrisE0_class
  exact mottoRos2012_proposition_2_3 _ _ F R

end Papers.DixmierSpectra260926319v2.Certificate

end
