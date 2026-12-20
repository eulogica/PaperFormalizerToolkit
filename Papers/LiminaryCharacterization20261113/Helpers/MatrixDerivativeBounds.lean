module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerKernels
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSingleton

/-! # Upper bounds on derivatives of unital matrix amplifications

Corner compression is continuous and scales dimensions by the matrix size. Pullback
locality therefore puts each amplified derivative over the original derivative. In
particular, a singleton last derivative has at most one amplified survivor.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- If [the coefficient algebra is type I](hyp:hA), then [every point surviving a given
stage of the dimension-weight derivative of its matrix algebra compresses, at any
chosen diagonal index, to a point surviving the same stage for the coefficient algebra](goal). -/
-- @node: matrixUnital_weightDerivative_subset
lemma matrixUnital_weightDerivative_subset (hA : IsTypeI A) (o : Fin d)
    (α : Ordinal.{1}) :
    weightDerivative
        (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α ⊆
      amplificationCornerSpectrum hA o ⁻¹' weightDerivative (dimensionWeight A) α := by
  have heq :
      dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 =
        (fun t ↦ (d : ℕ∞) * dimensionWeight A t) ∘ amplificationCornerSpectrum hA o :=
    funext (amplificationCornerSpectrum_dimension hA o)
  rw [heq]
  have h := weightDerivative_pullback_subset
    (fun t ↦ (d : ℕ∞) * dimensionWeight A t) (amplificationCornerSpectrum hA o)
    (amplificationCornerSpectrum_continuous hA o) α
  rw [weightDerivative_nat_mul (dimensionWeight A) d
    (Nat.succ_le_of_lt (Nat.zero_lt_of_lt o.isLt))] at h
  exact h

/-- If [the coefficient algebra is type I](hyp:hA) and [its dimension-weight derivative
is empty at a given ordinal stage](hyp:hα), then [the dimension-weight derivative of
its matrix algebra is empty at that same stage](goal). -/
-- @node: matrixUnital_weightDerivative_eq_empty
lemma matrixUnital_weightDerivative_eq_empty (hA : IsTypeI A) (o : Fin d)
    (α : Ordinal.{1}) (hα : weightDerivative (dimensionWeight A) α = ∅) :
    weightDerivative
      (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α =
        ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := matrixUnital_weightDerivative_subset hA o α ht
  simpa only [Set.mem_preimage, hα, Set.mem_empty_iff_false] using h

/-- If [the coefficient algebra is type I with all irreducible representations of finite
dimension](hyp:hA) and [its dimension-weight derivative at a given stage consists of a
single chosen point](hyp:hα), then [the derivative of its matrix algebra at that stage
contains at most one point](goal). -/
-- @node: matrixUnital_weightDerivative_subsingleton
lemma matrixUnital_weightDerivative_subsingleton (hA : IsPreliminary A) (o : Fin d)
    (α : Ordinal.{1}) (p : Spectrum A)
    (hα : weightDerivative (dimensionWeight A) α = {p}) :
    (weightDerivative
      (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α).Subsingleton := by
  intro t ht s hs
  apply amplificationCornerSpectrum_injective hA o
  have ht' := matrixUnital_weightDerivative_subset hA.1 o α ht
  have hs' := matrixUnital_weightDerivative_subset hA.1 o α hs
  have htEq : amplificationCornerSpectrum hA.1 o t = p := by simpa [hα] using ht'
  have hsEq : amplificationCornerSpectrum hA.1 o s = p := by simpa [hα] using hs'
  exact htEq.trans hsEq.symm

/-- If [the coefficient algebra is type I with all irreducible representations of finite
dimension](hyp:hA), [its dimension-weight derivative at a given stage consists of a
single chosen point](hyp:hα), and [the derivative of its matrix algebra at that stage
is nonempty](hyp:hne), then [the latter derivative consists of a single point whose
compression at the chosen diagonal index is the chosen coefficient-spectrum point](goal). -/
-- @node: matrixUnital_weightDerivative_singleton_of_nonempty
lemma matrixUnital_weightDerivative_singleton_of_nonempty
    (hA : IsPreliminary A) (o : Fin d) (α : Ordinal.{1}) (p : Spectrum A)
    (hα : weightDerivative (dimensionWeight A) α = {p})
    (hne : (weightDerivative
      (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α).Nonempty) :
    ∃ q, weightDerivative
        (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α =
          {q} ∧ amplificationCornerSpectrum hA.1 o q = p := by
  obtain ⟨q, hq⟩ := hne
  refine ⟨q, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      exact (matrixUnital_weightDerivative_subsingleton hA o α p hα ht hq)
    · intro ht
      simpa only [Set.mem_singleton_iff.mp ht] using hq
  · have h := matrixUnital_weightDerivative_subset hA.1 o α hq
    simpa [hα] using h

end Papers.LiminaryCharacterization20261113
