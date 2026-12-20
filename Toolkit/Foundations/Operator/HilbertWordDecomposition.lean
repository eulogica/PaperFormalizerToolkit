module

public import Toolkit.Foundations.Operator.HilbertWordCreation

/-!
# Vacuum and nonempty words

Split a word Hilbert sum into its empty-word and nonempty-word parts.
The nonempty part is indexed by the first letter and the remaining word.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I H : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def wordEmptyEmbedding : H →L[ℂ] WordHilbertSum I H :=
  lp.singleContinuousLinearMap ℂ (fun _ : List I => H) 2 []

def nonemptyWordIndex (I : Type*) : I × List I ↪ List I :=
  ⟨fun p => p.1 :: p.2, fun _ _ h =>
    Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

def wordNonemptyEmbedding : HilbertSumL2 (I × List I) H →L[ℂ] WordHilbertSum I H :=
  (l2ExtendLinearIsometry (nonemptyWordIndex I)).toContinuousLinearMap

@[simp]
theorem wordEmptyEmbedding_adjoint_apply (v : WordHilbertSum I H) :
    (wordEmptyEmbedding (I := I) (H := H)).adjoint v = v [] := by
  apply ext_inner_left ℂ
  intro x
  simpa only [wordEmptyEmbedding, lp.singleContinuousLinearMap_apply, lp.inner_single_left]
    using (wordEmptyEmbedding (I := I) (H := H)).adjoint_inner_right x v

@[simp]
theorem wordNonemptyEmbedding_adjoint_apply (v : WordHilbertSum I H) (p : I × List I) :
    (wordNonemptyEmbedding (I := I) (H := H)).adjoint v p = v (p.1 :: p.2) :=
  l2Extend_adjoint_apply (nonemptyWordIndex I) v p

@[simp]
theorem wordNonemptyEmbedding_apply_nil (v : HilbertSumL2 (I × List I) H) :
    wordNonemptyEmbedding v [] = 0 :=
  l2Extend_apply_outside (nonemptyWordIndex I) v (by
    rintro ⟨⟨i, w⟩, h⟩
    exact List.cons_ne_nil i w h)

@[simp]
theorem wordNonemptyEmbedding_apply_cons (v : HilbertSumL2 (I × List I) H)
    (i : I) (w : List I) :
    wordNonemptyEmbedding v (i :: w) = v (i, w) :=
  l2Extend_apply_image (nonemptyWordIndex I) v (i, w)

theorem wordEmptyEmbedding_adjoint_leftInverse (x : H) :
    (wordEmptyEmbedding (I := I) (H := H)).adjoint (wordEmptyEmbedding x) = x := by
  rw [wordEmptyEmbedding_adjoint_apply]
  exact lp.single_apply_self (E := fun _ : List I => H) 2 [] x

theorem wordNonemptyEmbedding_adjoint_leftInverse (v : HilbertSumL2 (I × List I) H) :
    (wordNonemptyEmbedding (I := I) (H := H)).adjoint (wordNonemptyEmbedding v) = v := by
  apply lp.ext
  funext p
  simp only [wordNonemptyEmbedding_adjoint_apply, wordNonemptyEmbedding_apply_cons]

theorem wordEmptyEmbedding_adjoint_apply_nonempty (v : HilbertSumL2 (I × List I) H) :
    (wordEmptyEmbedding (I := I) (H := H)).adjoint (wordNonemptyEmbedding v) = 0 := by
  simp only [wordEmptyEmbedding_adjoint_apply, wordNonemptyEmbedding_apply_nil]

theorem wordNonemptyEmbedding_adjoint_apply_empty (x : H) :
    (wordNonemptyEmbedding (I := I) (H := H)).adjoint (wordEmptyEmbedding x) = 0 := by
  apply lp.ext
  funext p
  rw [wordNonemptyEmbedding_adjoint_apply]
  exact lp.single_apply_ne (E := fun _ : List I => H) 2 [] x (List.cons_ne_nil _ _)

theorem word_vacuum_nonempty_decomposition (v : WordHilbertSum I H) :
    wordEmptyEmbedding ((wordEmptyEmbedding (I := I) (H := H)).adjoint v) +
      wordNonemptyEmbedding ((wordNonemptyEmbedding (I := I) (H := H)).adjoint v) = v := by
  apply lp.ext
  funext w
  cases w with
  | nil =>
    simp only [lp.coeFn_add, Pi.add_apply, wordNonemptyEmbedding_apply_nil, add_zero,
      wordEmptyEmbedding_adjoint_apply]
    exact lp.single_apply_self (E := fun _ : List I => H) 2 [] (v [])
  | cons i w =>
    have hZero : wordEmptyEmbedding (I := I) (v []) (i :: w) = 0 :=
      lp.single_apply_ne (E := fun _ : List I => H) 2 [] (v []) (List.cons_ne_nil i w)
    simp only [lp.coeFn_add, Pi.add_apply, wordEmptyEmbedding_adjoint_apply, hZero,
      wordNonemptyEmbedding_apply_cons, wordNonemptyEmbedding_adjoint_apply, zero_add]

#print axioms word_vacuum_nonempty_decomposition

end Toolkit.Foundations.Operator
