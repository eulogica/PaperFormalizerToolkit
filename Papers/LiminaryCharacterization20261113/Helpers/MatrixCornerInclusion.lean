module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerKernels
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarHereditaryInduction

/-! # Full hereditary coefficient corners in matrix amplifications

The diagonal corner is closed and hereditary, and its matrix translates generate
all matrix entries. These facts allow representation induction from the coefficient
algebra to its amplification.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- [Embedding a coefficient into a fixed diagonal corner is one-to-one](goal). -/
-- @node: amplificationCornerEmbedding_injective
lemma amplificationCornerEmbedding_injective (o : Fin d) :
    Function.Injective (amplificationCornerEmbedding (A := A) o) := by
  intro a b h
  have hentry := congrArg (fun M ↦ M o o) h
  change Matrix.single o o a o o = Matrix.single o o b o o at hentry
  simpa using hentry

/-- [The range of the coefficient embedding is exactly the set of matrices unchanged
by multiplication on both sides by the chosen diagonal matrix unit](goal). -/
-- @node: amplificationCornerEmbedding_range
lemma amplificationCornerEmbedding_range (o : Fin d) :
    Set.range (amplificationCornerEmbedding (A := A) o) =
      {b | amplificationMatrixUnit o o * b * amplificationMatrixUnit o o = b} := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    change amplificationMatrixUnit o o * amplificationCornerEmbedding o a *
      amplificationMatrixUnit o o = amplificationCornerEmbedding o a
    rw [← amplificationCornerEmbedding_one, ← map_mul, ← map_mul, one_mul, mul_one]
  · intro hb
    exact ⟨b o o, (amplificationCornerEmbedding_sandwich o b).symm.trans hb⟩

/-- [The range of the coefficient embedding into a diagonal corner is closed](goal). -/
-- @node: amplificationCornerEmbedding_closedRange
lemma amplificationCornerEmbedding_closedRange (o : Fin d) :
    IsClosed (Set.range (amplificationCornerEmbedding (A := A) o)) := by
  rw [amplificationCornerEmbedding_range]
  apply isClosed_eq <;> fun_prop

/-- If [b belongs to the chosen diagonal corner](hyp:hb) and
[c belongs to that same corner](hyp:hc), then [multiplying any matrix z on the left
by b and on the right by c produces another element of the corner](goal). -/
-- @node: amplificationCornerEmbedding_range_corner
lemma amplificationCornerEmbedding_range_corner (o : Fin d)
    {b c z : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1}
    (hb : b ∈ Set.range (amplificationCornerEmbedding (A := A) o))
    (hc : c ∈ Set.range (amplificationCornerEmbedding (A := A) o)) :
    b * z * c ∈ Set.range (amplificationCornerEmbedding (A := A) o) := by
  rw [amplificationCornerEmbedding_range] at hb hc ⊢
  have hleft : amplificationMatrixUnit o o * b = b := by
    calc
      _ = amplificationMatrixUnit o o *
          (amplificationMatrixUnit o o * b * amplificationMatrixUnit o o) := congrArg _ hb.symm
      _ = amplificationMatrixUnit o o * b * amplificationMatrixUnit o o := by
        rw [← mul_assoc, ← mul_assoc, amplificationMatrixUnit_mul, if_pos rfl]
      _ = b := hb
  have hright : c * amplificationMatrixUnit o o = c := by
    calc
      _ = (amplificationMatrixUnit o o * c * amplificationMatrixUnit o o) *
          amplificationMatrixUnit o o := congrArg (fun x ↦ x * amplificationMatrixUnit o o) hc.symm
      _ = amplificationMatrixUnit o o * c * amplificationMatrixUnit o o := by
        rw [mul_assoc, amplificationMatrixUnit_mul, if_pos rfl]
      _ = c := hc
  change amplificationMatrixUnit o o * (b * z * c) * amplificationMatrixUnit o o = _
  calc
    _ = (amplificationMatrixUnit o o * b) * z *
        (c * amplificationMatrixUnit o o) := by simp only [mul_assoc]
    _ = b * z * c := by rw [hleft, hright]

/-- [The diagonal coefficient corner is hereditary: every positive matrix dominated
by a positive matrix in the corner also belongs to the corner](goal). -/
-- @node: amplificationCornerEmbedding_hereditary
lemma amplificationCornerEmbedding_hereditary (o : Fin d) :
    IsHereditaryInclusion (amplificationCornerEmbedding (A := A) o) := by
  exact closed_corner_implies_positive_hereditary
    (NonUnitalStarAlgHom.range (amplificationCornerEmbedding (A := A) o))
    (amplificationCornerEmbedding_closedRange o)
    (fun {_ _ _} hb hc ↦ amplificationCornerEmbedding_range_corner o hb hc)

/-- [The diagonal coefficient corner is full: every closed two-sided ideal containing
it is the entire matrix algebra](goal). -/
-- @node: amplificationCornerEmbedding_full
lemma amplificationCornerEmbedding_full (o : Fin d) :
    IsFullInclusion (amplificationCornerEmbedding (A := A) o) := by
  intro J _ hJ
  apply top_unique
  intro b _
  rw [amplificationCornerEmbedding_matrix_reconstruction o b]
  apply sum_mem
  intro i _
  apply sum_mem
  intro j _
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (hJ ⟨b i j, rfl⟩))

/-- [The diagonal coefficient embedding is one-to-one, has closed range, is hereditary
under domination of positive elements, and is contained in no proper closed two-sided
ideal of the matrix algebra](goal). -/
-- @node: amplificationCornerEmbedding_fullHereditary
lemma amplificationCornerEmbedding_fullHereditary (o : Fin d) :
    FullHereditaryInclusion (amplificationCornerEmbedding (A := A) o) :=
  ⟨amplificationCornerEmbedding_injective o, amplificationCornerEmbedding_closedRange o,
    amplificationCornerEmbedding_hereditary o, amplificationCornerEmbedding_full o⟩

end Papers.LiminaryCharacterization20261113



namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- [The range of the operator representing the chosen diagonal matrix unit is contained
in the closed linear span of the ranges of all represented corner coefficients](goal). -/
-- @node: amplificationCornerSpace_le_essentialSpace
lemma amplificationCornerSpace_le_essentialSpace
    (π : HilbertRepresentation.{0, 0}
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) (o : Fin d) :
    amplificationCornerSpace π o ≤ hereditaryEssentialSpace
      (amplificationCornerEmbedding (A := A) o) π := by
  change LinearMap.range (π.ρ (amplificationMatrixUnit o o)).toLinearMap ≤
    (⨆ a : A, LinearMap.range
      (π.ρ (amplificationCornerEmbedding o a)).toLinearMap).topologicalClosure
  rw [← amplificationCornerEmbedding_one]
  exact (le_iSup (fun a : A ↦ LinearMap.range
    (π.ρ (amplificationCornerEmbedding o a)).toLinearMap) 1).trans
      (Submodule.le_topologicalClosure _)

/-- Suppose [the linear isometry U maps onto the closed span of the ranges of the
represented corner coefficients](hyp:hU) and [U carries each coefficient action in
the coefficient representation to the corresponding embedded action in the matrix
representation](hyp:hint). Then [the embedded coefficient a acts as zero in the matrix
representation exactly when a acts as zero in the coefficient representation](goal). -/
-- @node: amplification_induction_kernel
lemma amplification_induction_kernel
    (σ : HilbertRepresentation.{0, 0} A)
    (π : HilbertRepresentation.{0, 0}
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    (o : Fin d) (U : σ.H →ₗᵢ[ℂ] π.H)
    (hU : Set.range U = (hereditaryEssentialSpace
      (amplificationCornerEmbedding (A := A) o) π : Set π.H))
    (hint : ∀ a x, U (σ.ρ a x) = π.ρ (amplificationCornerEmbedding o a) (U x))
    (a : A) : π.ρ (amplificationCornerEmbedding o a) = 0 ↔ σ.ρ a = 0 := by
  constructor
  · intro ha
    ext x
    apply U.injective
    simpa only [ha, zero_apply, map_zero] using hint a x
  · intro ha
    ext x
    have hx : π.ρ (amplificationMatrixUnit o o) x ∈
        hereditaryEssentialSpace (amplificationCornerEmbedding (A := A) o) π :=
      amplificationCornerSpace_le_essentialSpace π o ⟨x, rfl⟩
    change π.ρ (amplificationMatrixUnit o o) x ∈
      (hereditaryEssentialSpace (amplificationCornerEmbedding (A := A) o) π : Set π.H) at hx
    rw [← hU] at hx
    obtain ⟨y, hy⟩ := hx
    have hmul : amplificationCornerEmbedding (A := A) o a *
        amplificationMatrixUnit o o = amplificationCornerEmbedding o a := by
      rw [← amplificationCornerEmbedding_one, ← map_mul, mul_one]
    calc
      π.ρ (amplificationCornerEmbedding o a) x =
          π.ρ (amplificationCornerEmbedding o a)
            (π.ρ (amplificationMatrixUnit o o) x) := by
        change _ = (π.ρ (amplificationCornerEmbedding o a) *
          π.ρ (amplificationMatrixUnit o o)) x
        rw [← map_mul, hmul]
      _ = U (σ.ρ a y) := by rw [← hy, hint]
      _ = 0 := by rw [ha, zero_apply, map_zero]

/-- If [every irreducible representation of the coefficient algebra contains all compact
operators on its representation space in its image](hyp:hA), then [every unitary class
of irreducible coefficient representations is obtained by compressing an irreducible
matrix representation to the chosen diagonal corner](goal). -/
-- @node: amplificationCornerSpectrum_surjective
lemma amplificationCornerSpectrum_surjective (hA : IsTypeI A) (o : Fin d) :
    Function.Surjective (amplificationCornerSpectrum hA o) := by
  intro t
  induction t using Quotient.inductionOn with
  | h σ =>
    obtain ⟨π, U, hU, hint⟩ := blackadar_full_hereditary_representation_induction
      (amplificationCornerEmbedding (A := A) o)
      (amplificationCornerEmbedding_fullHereditary o) σ
    refine ⟨Quotient.mk _ π, ?_⟩
    apply Quotient.sound
    apply HilbertRepresentation.unitaryEquivalent_of_kernel_eq_of_compact _ _
      (hA (amplificationCornerRepresentation π o))
    ext a
    change amplificationCornerAction π o a = 0 ↔ σ.ρ a = 0
    rw [amplificationCornerAction_eq_zero_iff]
    exact amplification_induction_kernel σ π o U hU hint a

end Papers.LiminaryCharacterization20261113


namespace Papers.LiminaryCharacterization20261113

open Set

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- If [the coefficient algebra is type I and all its irreducible representations have
finite dimension](hyp:hA), then [there is a homeomorphism from the matrix algebra's
spectrum to the coefficient algebra's spectrum under which each matrix representation's
dimension equals the matrix size times the corresponding coefficient representation's
dimension](goal). -/
-- @node: matrixUnital_spectrum_correspondence
lemma matrixUnital_spectrum_correspondence (hA : IsPreliminary A) (o : Fin d) :
    ∃ e : Spectrum
        (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 ≃ₜ Spectrum A,
      ∀ t, dimensionWeight _ t = (d : ℕ∞) * dimensionWeight A (e t) := by
  let e := (Equiv.ofBijective (amplificationCornerSpectrum hA.1 o)
    ⟨amplificationCornerSpectrum_injective hA o,
      amplificationCornerSpectrum_surjective hA.1 o⟩).toHomeomorphOfIsInducing
        (amplificationCornerSpectrum_isInducing hA.1 o)
  exact ⟨e, amplificationCornerSpectrum_dimension hA.1 o⟩

/-- If [the coefficient algebra is type I with finite-dimensional irreducible
representations](hyp:hA) and [its dimension-weighted derivative at the ordinal α is
nonempty](hyp:hne), then [the dimension-weighted derivative of the matrix algebra at
the same ordinal is nonempty](goal). -/
-- @node: matrixUnital_weightDerivative_nonempty
lemma matrixUnital_weightDerivative_nonempty (hA : IsPreliminary A) (o : Fin d)
    (α : Ordinal.{1}) (hne : (weightDerivative (dimensionWeight A) α).Nonempty) :
    (weightDerivative (dimensionWeight
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) α).Nonempty := by
  obtain ⟨e, he⟩ := matrixUnital_spectrum_correspondence hA o
  have hD := weightDerivative_image_nat_mul_homeomorph (dimensionWeight A)
    (dimensionWeight (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    e d (Nat.succ_le_of_lt (Nat.zero_lt_of_lt o.isLt)) he α
  rw [← hD] at hne
  exact hne.of_image

end Papers.LiminaryCharacterization20261113
