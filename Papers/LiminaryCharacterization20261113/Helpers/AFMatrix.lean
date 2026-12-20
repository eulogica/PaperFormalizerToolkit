module

public import Papers.LiminaryCharacterization20261113.Helpers.AFUnitization

/-! # AF approximation under matrix amplification

Approximate all matrix entries in a common finite-dimensional subalgebra;
the continuous linear equivalence with ordinary matrices controls the operator norm.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped Matrix Matrix.Norms.Elementwise

variable {A : Type} [NonUnitalCStarAlgebra A]

section Entries

variable [PartialOrder A] [StarOrderedRing A]

-- @node: afMatrixSubalgebra
/-- Given [a star subalgebra of a complex C*-algebra](hyp:B) and [a matrix size](hyp:d),
the [associated matrix star subalgebra](goal) consists of square matrices of that size whose
entries all belong to the given subalgebra. -/
noncomputable def afMatrixSubalgebra (B : NonUnitalStarSubalgebra ℂ A) (d : ℕ) :
    NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin d) (Fin d) A) where
  carrier := {M | ∀ i j, M i j ∈ B}
  zero_mem' := fun _ _ ↦ B.zero_mem
  add_mem' hx hy := fun i j ↦ B.add_mem (hx i j) (hy i j)
  mul_mem' hx hy := by
    intro i j
    rw [CStarMatrix.mul_apply]
    exact B.sum_mem fun k _ ↦ B.mul_mem (hx i k) (hy k j)
  smul_mem' c _ hx := fun i j ↦ B.smul_mem c (hx i j)
  star_mem' hx := fun i j ↦ B.star_mem' (hx j i)

-- @node: afMatrixSubalgebra_finiteDimensional
/-- Given [a finite-dimensional complex star subalgebra](hyp:B) and [a matrix size](hyp:d),
[the algebra of square matrices of that size with entries in the subalgebra is
finite-dimensional over the complex numbers](goal). -/
lemma afMatrixSubalgebra_finiteDimensional (B : NonUnitalStarSubalgebra ℂ A)
    [FiniteDimensional ℂ B] (d : ℕ) : FiniteDimensional ℂ (afMatrixSubalgebra B d) := by
  let f : afMatrixSubalgebra B d →ₗ[ℂ] (Fin d → Fin d → B) :=
    { toFun := fun M i j ↦ ⟨M.1 i j, M.2 i j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply FiniteDimensional.of_injective f
  intro M N h
  apply Subtype.ext
  apply CStarMatrix.ext
  intro i j
  exact congrArg (fun M : Fin d → Fin d → B ↦ (M i j : A)) h

end Entries

-- @node: matrixAlgebra_isAF
/-- If [a complex C*-algebra admits arbitrarily accurate simultaneous approximation of finite
sets by finite-dimensional star subalgebras](hyp:hA), then, for [any matrix size](hyp:d),
[its algebra of square matrices of that size has the same approximation property](goal). -/
lemma matrixAlgebra_isAF (hA : IsAF A) (d : ℕ) : IsAF (matrixAlgebra A d).1 := by
  classical
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  change IsAF (CStarMatrix (Fin d) (Fin d) A)
  intro F ε hε
  have hcont : Continuous (CStarMatrix.ofMatrix : Matrix (Fin d) (Fin d) A →
      CStarMatrix (Fin d) (Fin d) A) := by
    first | fun_prop | exact CStarMatrix.ofMatrixL.continuous
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  let E : Finset A := F.biUnion fun M ↦ Finset.univ.biUnion fun i ↦
    Finset.univ.image fun j ↦ M i j
  obtain ⟨B, hB, happ⟩ := hA E (δ / 2) (half_pos hδ)
  have : FiniteDimensional ℂ B := hB
  refine ⟨afMatrixSubalgebra B d, afMatrixSubalgebra_finiteDimensional B d, ?_⟩
  intro M hM
  have hentry (i j : Fin d) : ∃ b : B, ‖M i j - (b : A)‖ < δ / 2 := by
    apply happ
    exact Finset.mem_biUnion.mpr ⟨M, hM, Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩
  choose b hb using hentry
  let N : afMatrixSubalgebra B d :=
    ⟨CStarMatrix.ofMatrix (fun i j ↦ (b i j : A)), fun i j ↦ (b i j).2⟩
  refine ⟨N, ?_⟩
  let Q : Matrix (Fin d) (Fin d) A := fun i j ↦ M i j - (b i j : A)
  have hQ : ‖Q‖ ≤ δ / 2 := by
    apply Matrix.norm_le_iff (half_pos hδ).le |>.mpr
    intro i j
    exact (hb i j).le
  have heq : M - (N : CStarMatrix (Fin d) (Fin d) A) = CStarMatrix.ofMatrix Q := rfl
  rw [heq]
  have hQlt : dist Q 0 < δ := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hQ (half_lt_self hδ)
  simpa only [dist_zero_right, show CStarMatrix.ofMatrix (0 : Matrix (Fin d) (Fin d) A) =
    0 from rfl] using hcontrol hQlt

end Papers.LiminaryCharacterization20261113



