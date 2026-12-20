module

public import Toolkit.Foundations.Operator.L2Embedding

/-!
# Creation operators on word-indexed Hilbert sums

Prefixing a letter defines a creation isometry. Its adjoint takes the
corresponding prefix coordinate. The common kernel of the adjoints is
the vacuum summand at the empty word.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert space with one copy of the coefficient space per finite word. -/
abbrev WordHilbertSum (I H : Type*) [NormedAddCommGroup H] :=
  HilbertSumL2 (List I) H

/-- Prefix a letter to a word. -/
def wordPrefix (i : I) : List I ↪ List I :=
  ⟨List.cons i, fun _ _ h => (List.cons.inj h).2⟩

/-- The creation operator given by the indicated letter. -/
def wordCreation (i : I) : WordHilbertSum I H →L[ℂ] WordHilbertSum I H :=
  (l2ExtendLinearIsometry (wordPrefix i)).toContinuousLinearMap

theorem isometry_wordCreation (i : I) :
    Isometry (wordCreation (H := H) i) :=
  (l2ExtendLinearIsometry (H := H) (wordPrefix i)).isometry

@[simp]
theorem wordCreation_apply_prefix (i : I) (v : WordHilbertSum I H) (w : List I) :
    wordCreation i v (i :: w) = v w :=
  l2Extend_apply_image (wordPrefix i) v w

theorem wordCreation_apply_other_prefix {i j : I} (h : i ≠ j)
    (v : WordHilbertSum I H) (w : List I) :
    wordCreation i v (j :: w) = 0 :=
  l2Extend_apply_outside (wordPrefix i) v (by
    rintro ⟨z, hz⟩
    exact h (List.cons.inj hz).1)

@[simp]
theorem wordCreation_adjoint_apply (i : I) (v : WordHilbertSum I H) (w : List I) :
    (wordCreation i).adjoint v w = v (i :: w) :=
  l2Extend_adjoint_apply (wordPrefix i) v w

theorem wordCreation_adjoint_apply_wordCreation (i : I) (v : WordHilbertSum I H) :
    (wordCreation i).adjoint (wordCreation i v) = v := by
  apply lp.ext
  funext w
  exact (wordCreation_adjoint_apply i _ w).trans (wordCreation_apply_prefix i v w)

theorem wordCreation_adjoint_apply_other {i j : I} (h : j ≠ i) (v : WordHilbertSum I H) :
    (wordCreation i).adjoint (wordCreation j v) = 0 := by
  apply lp.ext
  funext w
  simp only [wordCreation_adjoint_apply, wordCreation_apply_other_prefix h,
    lp.coeFn_zero, Pi.zero_apply]

/-- A vector lies in the vacuum summand exactly when every creation adjoint kills it. -/
theorem wordCreation_vacuum_iff (v : WordHilbertSum I H) :
    (∀ i : I, (wordCreation i).adjoint v = 0) ↔ ∀ w : List I, w ≠ [] → v w = 0 := by
  constructor
  · intro h w hw
    cases w with
    | nil => exact (hw rfl).elim
    | cons i w =>
      simpa only [wordCreation_adjoint_apply, lp.coeFn_zero, Pi.zero_apply] using
        congrArg (fun x : WordHilbertSum I H => x w) (h i)
  · intro h i
    apply lp.ext
    funext w
    simp only [wordCreation_adjoint_apply, lp.coeFn_zero, Pi.zero_apply]
    exact h (i :: w) (List.cons_ne_nil _ _)

/-- The common kernel is the image of the empty-word coordinate embedding. -/
theorem wordCreation_vacuum_iff_single [DecidableEq I] (v : WordHilbertSum I H) :
    (∀ i : I, (wordCreation i).adjoint v = 0) ↔
      ∃ x : H, lp.single 2 ([] : List I) x = v := by
  rw [wordCreation_vacuum_iff]
  constructor
  · intro hv
    refine ⟨v [], ?_⟩
    apply lp.ext
    funext w
    by_cases hw : w = []
    · subst w
      exact lp.single_apply_self _ _ _
    · exact (lp.single_apply_ne (E := fun _ : List I => H) 2 [] (v []) hw).trans (hv w hw).symm
  · rintro ⟨x, rfl⟩ w hw
    exact lp.single_apply_ne (E := fun _ : List I => H) 2 [] x hw

#print axioms wordCreation_vacuum_iff_single

end Toolkit.Foundations.Operator
