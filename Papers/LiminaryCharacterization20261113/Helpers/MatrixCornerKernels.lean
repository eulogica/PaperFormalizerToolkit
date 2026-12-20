module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationTopology

/-! # Kernels of matrix representations and their corners

Matrix entries are extracted by off-diagonal matrix units. Reconstruction from those
entries shows that a matrix representation's kernel is determined by its corner kernel.
These are the algebraic kernel identities for the amplification spectrum correspondence.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers TopologicalSpace

variable {A : Type} [CStarAlgebra A] {d : ℕ}

/-- [Multiplying a matrix b on the left by the matrix unit in position (o, i) and on
the right by the matrix unit in position (j, o) gives the diagonal corner embedding
of the entry of b in position (i, j)](goal). -/
-- @node: amplificationCornerEmbedding_entry_sandwich
lemma amplificationCornerEmbedding_entry_sandwich (o i j : Fin d)
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    amplificationMatrixUnit o i * b * amplificationMatrixUnit j o =
      amplificationCornerEmbedding o (b i j) := by
  let b' : Matrix (Fin d) (Fin d) A := CStarMatrix.ofMatrix.symm b
  change CStarMatrix.ofMatrix (Matrix.single o i (1 : A) * b' * Matrix.single j o 1) =
    CStarMatrix.ofMatrix (Matrix.single o o (b' i j))
  simpa only [one_mul, mul_one] using
    congrArg CStarMatrix.ofMatrix (Matrix.single_mul_mul_single o i j o (1 : A) b' 1)

/-- [Multiplying the diagonal corner embedding of a coefficient a by the matrix units
in positions (i, o) and (o, j) on the left and right gives the matrix with a in
position (i, j) and zero in every other position](goal). -/
-- @node: amplificationCornerEmbedding_entry_reconstruction
lemma amplificationCornerEmbedding_entry_reconstruction (o i j : Fin d) (a : A) :
    amplificationMatrixUnit i o * amplificationCornerEmbedding o a *
        amplificationMatrixUnit o j = CStarMatrix.ofMatrix (Matrix.single i j a) := by
  change CStarMatrix.ofMatrix
    (Matrix.single i o (1 : A) * Matrix.single o o a * Matrix.single o j 1) = _
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, mul_one]

/-- [Every matrix b equals the sum, over all row and column positions (i, j), of its
entry in that position embedded in the chosen diagonal corner and multiplied on the
left and right by the matrix units in positions (i, o) and (o, j)](goal). -/
-- @node: amplificationCornerEmbedding_matrix_reconstruction
lemma amplificationCornerEmbedding_matrix_reconstruction (o : Fin d)
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    b = ∑ i : Fin d, ∑ j : Fin d,
      amplificationMatrixUnit i o * amplificationCornerEmbedding o (b i j) *
        amplificationMatrixUnit o j := by
  trans (∑ i : Fin d, ∑ j : Fin d,
    CStarMatrix.ofMatrix (Matrix.single i j (b i j)))
  · exact Matrix.matrix_eq_sum_single b
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (amplificationCornerEmbedding_entry_reconstruction o i j (b i j)).symm

variable (π : HilbertRepresentation.{0, 0}
    (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) (o : Fin d)

/-- [A coefficient a acts as zero on the chosen corner subspace exactly when its
embedded matrix acts as zero on the whole representation space](goal). -/
-- @node: amplificationCornerAction_eq_zero_iff
lemma amplificationCornerAction_eq_zero_iff (a : A) :
    amplificationCornerAction π o a = 0 ↔ π.ρ (amplificationCornerEmbedding o a) = 0 := by
  constructor
  · intro h
    ext x
    let y : amplificationCornerSpace π o :=
      ⟨π.ρ (amplificationMatrixUnit o o) x, ⟨x, rfl⟩⟩
    have hy := congrArg (fun T : amplificationCornerSpace π o →L[ℂ]
      amplificationCornerSpace π o ↦ (T y).1) h
    change π.ρ (amplificationCornerEmbedding o a)
      (π.ρ (amplificationMatrixUnit o o) x) = 0 at hy
    have hmul : amplificationCornerEmbedding (A := A) o a *
        amplificationMatrixUnit o o = amplificationCornerEmbedding o a := by
      rw [← amplificationCornerEmbedding_one, ← map_mul, mul_one]
    change π.ρ (amplificationCornerEmbedding o a) x = 0
    simpa only [← mul_apply_eq_comp, ← map_mul, hmul] using hy
  · intro h
    ext x
    change π.ρ (amplificationCornerEmbedding o a) x.1 = 0
    rw [h]
    rfl

/-- [A matrix b acts as zero in the matrix representation exactly when each of its
entries acts as zero in the representation compressed to the chosen corner](goal). -/
-- @node: amplificationRepresentation_eq_zero_iff_entries
lemma amplificationRepresentation_eq_zero_iff_entries
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    π.ρ b = 0 ↔ ∀ i j, amplificationCornerAction π o (b i j) = 0 := by
  constructor
  · intro hb i j
    apply (amplificationCornerAction_eq_zero_iff π o _).mpr
    rw [← amplificationCornerEmbedding_entry_sandwich o i j, map_mul, map_mul,
      hb, mul_zero, zero_mul]
  · intro hb
    rw [amplificationCornerEmbedding_matrix_reconstruction o b, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, map_mul, (amplificationCornerAction_eq_zero_iff π o _).mp (hb i j),
      mul_zero, zero_mul]

/-- [Two matrix representations annihilate exactly the same matrices if and only if
their compressions to the chosen diagonal corner annihilate exactly the same
coefficients](goal). -/
-- @node: amplificationRepresentation_same_kernel_iff_corner
lemma amplificationRepresentation_same_kernel_iff_corner
    (σ : HilbertRepresentation.{0, 0}
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    (∀ b, π.ρ b = 0 ↔ σ.ρ b = 0) ↔
      (∀ a, amplificationCornerAction π o a = 0 ↔ amplificationCornerAction σ o a = 0) := by
  constructor
  · intro h a
    rw [amplificationCornerAction_eq_zero_iff, amplificationCornerAction_eq_zero_iff]
    exact h _
  · intro h b
    rw [amplificationRepresentation_eq_zero_iff_entries π o,
      amplificationRepresentation_eq_zero_iff_entries σ o]
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ h (b i j)

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA) and [the matrix representations π and σ are
unitarily equivalent](hyp:h), then [their representations compressed to the chosen
diagonal corner are unitarily equivalent](goal). -/
-- @node: amplificationCornerRepresentation_unitaryEquivalent
lemma amplificationCornerRepresentation_unitaryEquivalent (hA : IsTypeI A)
    (σ : HilbertRepresentation.{0, 0}
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1)
    (h : π.UnitaryEquivalent σ) :
    (amplificationCornerRepresentation π o).UnitaryEquivalent
      (amplificationCornerRepresentation σ o) := by
  apply HilbertRepresentation.unitaryEquivalent_of_kernel_eq_of_compact _ _
    (hA (amplificationCornerRepresentation π o))
  apply Set.ext
  intro a
  change amplificationCornerAction π o a = 0 ↔ amplificationCornerAction σ o a = 0
  apply (amplificationRepresentation_same_kernel_iff_corner π o σ).mp
  intro b
  exact Set.ext_iff.mp (HilbertRepresentation.kernel_eq_of_unitaryEquivalent h) b

/-- For [a coefficient C*-algebra A](hyp:A), [a matrix size d](hyp:d),
[the assumption that every irreducible coefficient representation contains all compact
operators on its space in its image](hyp:hA), and [a chosen diagonal position o](hyp:o),
[the corner spectrum map sends each unitary class of irreducible matrix representations
to the unitary class of its compression to that diagonal corner](goal). -/
-- @node: amplificationCornerSpectrum
noncomputable def amplificationCornerSpectrum (hA : IsTypeI A) (o : Fin d) :
    Spectrum (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1 →
      Spectrum A :=
  Quotient.map (fun π ↦ amplificationCornerRepresentation π o)
    (fun π σ h ↦ amplificationCornerRepresentation_unitaryEquivalent π o hA σ h)

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA), then [the dimension of a matrix representation
class t equals the matrix size times the dimension of its image under corner
compression](goal). -/
-- @node: amplificationCornerSpectrum_dimension
lemma amplificationCornerSpectrum_dimension (hA : IsTypeI A) (o : Fin d)
    (t : Spectrum (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    dimensionWeight _ t = (d : ℕ∞) * dimensionWeight A (amplificationCornerSpectrum hA o t) := by
  induction t using Quotient.inductionOn with
  | h π => exact amplificationCornerRepresentation_dimension π o

/-- If [the coefficient algebra is type I and all its irreducible representations have
finite dimension](hyp:hA), then [compression to the chosen diagonal corner is one-to-one
on unitary classes of irreducible matrix representations](goal). -/
-- @node: amplificationCornerSpectrum_injective
lemma amplificationCornerSpectrum_injective (hA : IsPreliminary A) (o : Fin d) :
    Function.Injective (amplificationCornerSpectrum hA.1 o) := by
  intro t s
  induction t using Quotient.inductionOn with
  | h π =>
    induction s using Quotient.inductionOn with
    | h σ =>
      intro heq
      apply Quotient.sound
      have hM := matrixUnital_isPreliminary hA (Nat.zero_lt_of_lt o.isLt)
      apply HilbertRepresentation.unitaryEquivalent_of_kernel_eq_of_compact _ _ (hM.1 π)
      apply Set.ext
      intro b
      apply (amplificationRepresentation_same_kernel_iff_corner π o σ).mpr
      intro a
      have hk := HilbertRepresentation.kernel_eq_of_unitaryEquivalent (Quotient.exact heq)
      exact Set.ext_iff.mp hk a

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA), then [the inverse image under corner compression
of the coefficient classes where a acts nontrivially is exactly the set of matrix
classes where the corner embedding of a acts nontrivially](goal). -/
-- @node: amplificationCornerSpectrum_preimage_kernelOpen
lemma amplificationCornerSpectrum_preimage_kernelOpen (hA : IsTypeI A) (o : Fin d)
    (a : A) :
    amplificationCornerSpectrum hA o ⁻¹' kernelOpen a =
      kernelOpen (amplificationCornerEmbedding o a) := by
  ext t
  induction t using Quotient.inductionOn with
  | h π =>
    change (amplificationCornerAction π o a ≠ 0) ↔
      π.ρ (amplificationCornerEmbedding o a) ≠ 0
    exact not_congr (amplificationCornerAction_eq_zero_iff π o a)

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA), then [the corner spectrum map is continuous for
the topologies induced by primitive kernels](goal). -/
-- @node: amplificationCornerSpectrum_continuous
@[fun_prop] lemma amplificationCornerSpectrum_continuous (hA : IsTypeI A) (o : Fin d) :
    Continuous (amplificationCornerSpectrum hA o) :=
  spectrumMap_continuous_of_kernelOpen _ (amplificationCornerEmbedding o)
    (amplificationCornerSpectrum_preimage_kernelOpen hA o)

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA), then [the inverse image under corner compression
of the union of coefficient classes where some entry of b acts nontrivially is
exactly the set of matrix classes where b acts nontrivially](goal). -/
-- @node: amplificationCornerSpectrum_preimage_entry_union
lemma amplificationCornerSpectrum_preimage_entry_union (hA : IsTypeI A) (o : Fin d)
    (b : (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :
    amplificationCornerSpectrum hA o ⁻¹' (⋃ i : Fin d, ⋃ j : Fin d, kernelOpen (b i j)) =
      kernelOpen b := by
  classical
  apply Set.ext
  intro t
  induction t using Quotient.inductionOn with
  | h π =>
    change ((amplificationCornerSpectrum hA o ⟦π⟧) ∈
      ⋃ i : Fin d, ⋃ j : Fin d, kernelOpen (b i j)) ↔ π.ρ b ≠ 0
    simp only [Set.mem_iUnion]
    change (∃ i, ∃ j, amplificationCornerAction π o (b i j) ≠ 0) ↔ π.ρ b ≠ 0
    simpa only [not_forall] using
      (not_congr (amplificationRepresentation_eq_zero_iff_entries π o b)).symm

/-- If [every irreducible coefficient representation contains all compact operators
on its space in its image](hyp:hA), then [the topology on the matrix spectrum is
exactly the topology induced from the coefficient spectrum by corner compression](goal). -/
-- @node: amplificationCornerSpectrum_isInducing
lemma amplificationCornerSpectrum_isInducing (hA : IsTypeI A) (o : Fin d) :
    Topology.IsInducing (amplificationCornerSpectrum hA o) := by
  refine ⟨(amplificationCornerSpectrum_continuous hA o).le_induced.antisymm ?_⟩
  change induced (amplificationCornerSpectrum hA o) _ ≤
    induced (primitiveKernelMap (A :=
      (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1))
      (generateFrom (Set.range primitiveKernelOpen))
  rw [induced_generateFrom_eq]
  apply le_generateFrom
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  change @IsOpen _ (induced (amplificationCornerSpectrum hA o) _) (kernelOpen b)
  exact ⟨⋃ i : Fin d, ⋃ j : Fin d, kernelOpen (b i j),
    isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ spectrum_kernelOpen_isOpen (b i j),
    amplificationCornerSpectrum_preimage_entry_union hA o b⟩

/-- If [the coefficient algebra is type I with finite-dimensional irreducible
representations](hyp:hA) and its spectrum is countable, then [the spectrum of its
matrix algebra is countable](goal). -/
-- @node: matrixUnital_spectrum_countable
lemma matrixUnital_spectrum_countable (hA : IsPreliminary A) (o : Fin d)
    [Countable (Spectrum A)] :
    Countable (Spectrum (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :=
  (amplificationCornerSpectrum_injective hA o).countable

/-- If [the coefficient algebra is type I with finite-dimensional irreducible
representations](hyp:hA) and its spectrum is Hausdorff, then [the spectrum of its
matrix algebra is Hausdorff](goal). -/
-- @node: matrixUnital_spectrum_t2Space
lemma matrixUnital_spectrum_t2Space (hA : IsPreliminary A) (o : Fin d)
    [T2Space (Spectrum A)] :
    T2Space (Spectrum (matrixUnitalAlgebra (⟨A, inferInstance⟩ : BundledUnitalCStar) d).1) :=
  (show Topology.IsEmbedding (amplificationCornerSpectrum hA.1 o) from
    ⟨amplificationCornerSpectrum_isInducing hA.1 o,
      amplificationCornerSpectrum_injective hA o⟩).t2Space

end Papers.LiminaryCharacterization20261113
