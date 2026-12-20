module

public import Papers.DixmierSpectra260926319v2.Certificate.CHCountableLabelPaths
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Relabeling the stages of a compatible path

Measurable equivalences of the coordinate spaces that intertwine the
bonding maps give a measurable bijection of the two path spaces.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Changing each label space along an equivalent Borel presentation
preserves the compatible-path space and acts coordinate by coordinate. -/
theorem exists_measurable_labelPathRelabeling
    {S : ℕ → Type*} {T : ℕ → Type*}
    [∀ n, MeasurableSpace (S n)] [∀ n, StandardBorelSpace (S n)]
    [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
    (a : ∀ n, S (n + 1) → S n) (b : ∀ n, T (n + 1) → T n)
    (e : ∀ n, S n ≃ᵐ T n) (hComm : ∀ (n : ℕ) (x : S (n + 1)),
      e n (a n x) = b n (e (n + 1) x)) :
    ∃ F : CompatibleLabelPath a → CompatibleLabelPath b,
      Measurable F ∧ Function.Bijective F ∧ ∀ p n, (F p).val n = e n (p.val n) := by
  let F (p : CompatibleLabelPath a) : CompatibleLabelPath b :=
    ⟨fun n => e n (p.val n), fun n => by
      rw [← hComm, p.property n]⟩
  have hMeas : Measurable F := by
    have hCoordinates : Measurable (fun p : CompatibleLabelPath a => fun n => e n (p.val n)) :=
      measurable_pi_lambda _ fun n =>
        (e n).measurable.comp (measurable_compatibleLabelPathCoordinate a n)
    exact hCoordinates.subtype_mk
  refine ⟨F, hMeas, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro p q hpq
    apply Subtype.ext
    funext n
    exact (e n).injective (congrArg (fun p : CompatibleLabelPath b => p.val n) hpq)
  · intro p
    let x (n : ℕ) := (e n).symm (p.val n)
    have hx (n : ℕ) : e n (x n) = p.val n := (e n).apply_symm_apply _
    have hBond (n : ℕ) : a n (x (n + 1)) = x n := by
      apply (e n).injective
      rw [hComm, hx (n + 1), hx n, p.property n]
    refine ⟨⟨x, hBond⟩, Subtype.ext (funext fun n => hx n)⟩

end Papers.DixmierSpectra260926319v2.Certificate
