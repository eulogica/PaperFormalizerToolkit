module

public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRanks
public import Papers.LiminaryCharacterization20261113.Helpers.PositiveLifts
public import Papers.LiminaryCharacterization20261113.Helpers.RankOnePatchTransport

/-! # Commutative corners in homogeneous matrix-field charts

Scalar fields supported in a single diagonal matrix entry have commuting sandwiches.
Pulling such a field back through a chart therefore gives the required global rank bound.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [an element is self-adjoint](hyp:ha) and [all products obtained by placing an
arbitrary element between two copies of it commute with one another](hyp:hc), then
[any two elements of its generated hereditary algebra commute](goal). -/
-- @node: hereditaryAlgebra_commutative_of_sandwiches
lemma hereditaryAlgebra_commutative_of_sandwiches {a : A} (ha : IsSelfAdjoint a)
    (hc : ∀ x y : A, (a * x * a) * (a * y * a) = (a * y * a) * (a * x * a)) :
    ∀ x y : hereditaryAlgebra a, x * y = y * x := by
  let S := Set.range (fun x : A ↦ a * x * a)
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hc x y
  have hstar : ∀ x ∈ S, ∀ y ∈ S, x * star y = star y * x := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simpa only [star_mul, ha.star_eq, mul_assoc] using hc x (star y)
  have hmul := NonUnitalStarAlgebra.isMulCommutative_adjoin ℂ hcomm hstar
  have hs : ∀ x y : NonUnitalStarAlgebra.adjoin ℂ S, x * y = y * x :=
    isMulCommutative_iff.mp hmul
  exact (NonUnitalStarSubalgebra.nonUnitalCommRingTopologicalClosure
    (NonUnitalStarAlgebra.adjoin ℂ S) hs).mul_comm

/-- If [an element is positive](hyp:ha), [its represented ranks form a weight](hyp:hw),
[all these ranks are finite](hyp:hf), and [its hereditary algebra is commutative](hyp:hc),
then [a nonzero represented rank at a spectrum point](hyp:ht) [equals one](goal). -/
-- @node: elementWeight_eq_one_of_commutative_hereditary
lemma elementWeight_eq_one_of_commutative_hereditary {a : A} (ha : Positive a)
    (hw : IsWeight (elementWeight a)) (hf : FiniteWeight (elementWeight a))
    (hc : ∀ x y : hereditaryAlgebra a, x * y = y * x)
    {t : Spectrum A} (ht : elementWeight a t ≠ 0) : elementWeight a t = 1 := by
  obtain ⟨σ, _, hd⟩ := hereditary_exists_representation ha hw hf ⟨t, ht⟩
  have hfin : FiniteDimensional ℂ σ.H := by
    by_contra hn
    have htop : hilbertDimension σ.H = ⊤ := by simp [hilbertDimension, hn]
    exact hf t (hd.symm.trans htop)
  rw [← hd]
  simp only [hilbertDimension, if_pos hfin,
    commutative_representation_finrank_eq_one hc σ, Nat.cast_one]

/-- If [an element is positive](hyp:ha), [its represented ranks form a weight](hyp:hw),
[all these ranks are finite](hyp:hf), and [all products obtained by placing an arbitrary
element between two copies of it commute with one another](hyp:hc), then [its represented
rank at any spectrum point is at most one](goal). -/
-- @node: elementWeight_le_one_of_commuting_sandwiches
lemma elementWeight_le_one_of_commuting_sandwiches {a : A} (ha : Positive a)
    (hw : IsWeight (elementWeight a)) (hf : FiniteWeight (elementWeight a))
    (hc : ∀ x y : A, (a * x * a) * (a * y * a) = (a * y * a) * (a * x * a))
    (t : Spectrum A) : elementWeight a t ≤ 1 := by
  by_cases ht : elementWeight a t = 0
  · rw [ht]; exact zero_le
  · have hself : IsSelfAdjoint a := by
      let := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      exact IsSelfAdjoint.of_nonneg ha
    exact (elementWeight_eq_one_of_commutative_hereditary ha hw hf
      (hereditaryAlgebra_commutative_of_sandwiches hself hc) ht).le

end Papers.LiminaryCharacterization20261113


namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped ZeroAtInfty Topology ComplexOrder

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- For [a continuous complex-valued field vanishing at infinity](hyp:g) and
[a row index](hyp:i) and [a column index](hyp:j), the [single-entry matrix field](goal)
has that scalar field in the chosen entry and zero in every other entry. -/
-- @node: finiteMatrixEntryField
noncomputable def finiteMatrixEntryField (g : C₀(X, ℂ)) (i j : Fin n) :
    C₀(X, CStarMatrix (Fin n) (Fin n) ℂ) where
  toFun x := CStarMatrix.ofMatrix (Matrix.single i j (g x))
  continuous_toFun := by
    apply CStarMatrix.ofMatrixL.continuous.comp
    apply continuous_pi; intro r
    apply continuous_pi; intro c
    change Continuous (fun x ↦ if i = r ∧ j = c then g x else 0)
    split_ifs <;> fun_prop
  zero_at_infty' := by
    have hc : Continuous (fun z : ℂ ↦
        CStarMatrix.ofMatrix (Matrix.single i j z)) := by
      apply CStarMatrix.ofMatrixL.continuous.comp
      apply continuous_pi; intro r
      apply continuous_pi; intro c
      change Continuous (fun z : ℂ ↦ if i = r ∧ j = c then z else 0)
      split_ifs <;> fun_prop
    simpa only [Function.comp_def, Matrix.single_zero, CStarMatrix.of_zero] using hc.continuousAt.tendsto.comp (zero_at_infty g)

/-- For [a continuous finite-matrix field vanishing at infinity](hyp:F),
[a row index](hyp:i), and [a column index](hyp:j), the [scalar coefficient field](goal)
records the chosen entry at every point and is continuous and vanishes at infinity. -/
-- @node: finiteMatrixCoefficient
noncomputable def finiteMatrixCoefficient
    (F : C₀(X, CStarMatrix (Fin n) (Fin n) ℂ)) (i j : Fin n) : C₀(X, ℂ) where
  toFun x := F x i j
  continuous_toFun := by
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (CStarMatrix.ofMatrixL.symm.continuous.comp F.continuous))
  zero_at_infty' := by
    have hc : Continuous (fun M : CStarMatrix (Fin n) (Fin n) ℂ ↦ M i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        CStarMatrix.ofMatrixL.symm.continuous)
    exact hc.continuousAt.tendsto.comp (zero_at_infty F)

/-- [Every continuous finite-matrix field vanishing at infinity equals the sum, over
all row and column indices, of its single-entry coefficient fields](goal). -/
-- @node: finiteMatrixField_sum_entries
lemma finiteMatrixField_sum_entries (F : C₀(X, CStarMatrix (Fin n) (Fin n) ℂ)) :
    F = ∑ i : Fin n, ∑ j : Fin n, finiteMatrixEntryField (finiteMatrixCoefficient F i j) i j := by
  ext x : 1
  let ev : C₀(X, CStarMatrix (Fin n) (Fin n) ℂ) →+
      CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := fun f ↦ f x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change F x = ev _
  simp only [map_sum]
  change (F x : Matrix (Fin n) (Fin n) ℂ) =
    ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (F x i j)
  exact Matrix.matrix_eq_sum_single _

/-- [The adjoint of a single-entry scalar field multiplied by that field is the diagonal
field at its column index whose coefficient is the squared absolute value of the
original scalar coefficient](goal). -/
-- @node: finiteMatrixEntryField_star_mul_self
lemma finiteMatrixEntryField_star_mul_self (g : C₀(X, ℂ)) (i j : Fin n) :
    star (finiteMatrixEntryField g i j) * finiteMatrixEntryField g i j =
      finiteMatrixEntryField (star g * g) j j := by
  ext x : 1
  simp only [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
  change Matrix.conjTranspose (Matrix.single i j (g x)) * Matrix.single i j (g x) =
    Matrix.single j j (star (g x) * g x)
  simp only [Matrix.conjTranspose_single, Matrix.single_mul_single_same]

/-- [Multiplying a matrix on both sides by a matrix with a single diagonal coefficient
gives a matrix supported at that same entry, with coefficient equal to the scalar
times the original diagonal entry times the scalar](goal). -/
-- @node: finiteMatrix_diagonal_sandwich
lemma finiteMatrix_diagonal_sandwich (i : Fin n) (z : ℂ)
    (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    CStarMatrix.ofMatrix (Matrix.single i i z) * M *
        CStarMatrix.ofMatrix (Matrix.single i i z) =
      CStarMatrix.ofMatrix (Matrix.single i i (z * M i i * z)) := by
  exact Matrix.single_mul_mul_single i i i i z M z

/-- [The two fields obtained by multiplying either of two arbitrary matrix fields on
both sides by the same single-entry diagonal scalar field commute with one another](goal). -/
-- @node: finiteMatrixEntryField_diagonal_sandwiches_commute
lemma finiteMatrixEntryField_diagonal_sandwiches_commute (g : C₀(X, ℂ)) (i : Fin n)
    (b c : C₀(X, CStarMatrix (Fin n) (Fin n) ℂ)) :
    (finiteMatrixEntryField g i i * b * finiteMatrixEntryField g i i) *
        (finiteMatrixEntryField g i i * c * finiteMatrixEntryField g i i) =
      (finiteMatrixEntryField g i i * c * finiteMatrixEntryField g i i) *
        (finiteMatrixEntryField g i i * b * finiteMatrixEntryField g i i) := by
  ext x : 1
  simp only [ZeroAtInftyContinuousMap.mul_apply]
  change (CStarMatrix.ofMatrix (Matrix.single i i (g x)) * b x *
      CStarMatrix.ofMatrix (Matrix.single i i (g x))) *
      (CStarMatrix.ofMatrix (Matrix.single i i (g x)) * c x *
      CStarMatrix.ofMatrix (Matrix.single i i (g x))) =
    (CStarMatrix.ofMatrix (Matrix.single i i (g x)) * c x *
      CStarMatrix.ofMatrix (Matrix.single i i (g x))) *
      (CStarMatrix.ofMatrix (Matrix.single i i (g x)) * b x *
      CStarMatrix.ofMatrix (Matrix.single i i (g x)))
  simp only [finiteMatrix_diagonal_sandwich]
  change Matrix.single i i (g x * b x i i * g x) *
      Matrix.single i i (g x * c x i i * g x) =
    Matrix.single i i (g x * c x i i * g x) *
      Matrix.single i i (g x * b x i i * g x)
  simp only [Matrix.single_mul_single_same, mul_comm]

variable {A : Type v} [NonUnitalCStarAlgebra A]

/-- [Under a star-algebra isomorphism with a finite-matrix field algebra, the inverse
image of any single-entry diagonal scalar field has commuting sandwiches: multiplying
either of two algebra elements on both sides by that inverse image gives two commuting
elements](goal). -/
-- @node: starAlgEquiv_commuting_sandwiches_of_diagonal
lemma starAlgEquiv_commuting_sandwiches_of_diagonal
    (e : A ≃⋆ₐ[ℂ] C₀(X, CStarMatrix (Fin n) (Fin n) ℂ))
    (g : C₀(X, ℂ)) (i : Fin n) (x y : A) :
    (e.symm (finiteMatrixEntryField g i i) * x * e.symm (finiteMatrixEntryField g i i)) *
        (e.symm (finiteMatrixEntryField g i i) * y * e.symm (finiteMatrixEntryField g i i)) =
      (e.symm (finiteMatrixEntryField g i i) * y * e.symm (finiteMatrixEntryField g i i)) *
        (e.symm (finiteMatrixEntryField g i i) * x * e.symm (finiteMatrixEntryField g i i)) := by
  apply e.injective
  simp only [map_mul]
  change (e (e.symm (finiteMatrixEntryField g i i)) * e x *
      e (e.symm (finiteMatrixEntryField g i i))) *
      (e (e.symm (finiteMatrixEntryField g i i)) * e y *
      e (e.symm (finiteMatrixEntryField g i i))) =
    (e (e.symm (finiteMatrixEntryField g i i)) * e y *
      e (e.symm (finiteMatrixEntryField g i i))) *
      (e (e.symm (finiteMatrixEntryField g i i)) * e x *
      e (e.symm (finiteMatrixEntryField g i i)))
  simp only [e.apply_symm_apply]
  exact finiteMatrixEntryField_diagonal_sandwiches_commute g i (e x) (e y)

/-- Suppose [the algebra is separable](hyp:hSep), [all its irreducible representation
dimensions are finite](hyp:hf), and [the Archbold–Somerset trace estimate holds](hyp:htrace).
If [a positive element has commuting sandwiches and nonzero represented rank at a chosen
spectrum point](hyp:hcorner), then [there is a positive element with represented rank
at most one everywhere and exactly one at that point](goal). -/
-- @node: positive_rank_one_patch_of_commuting_sandwiches
lemma positive_rank_one_patch_of_commuting_sandwiches
    (hSep : Separability A) (hf : FiniteWeight (dimensionWeight A))
    (htrace : ArchboldSomersetTraceEstimate.{v, v + 1}) (t : Spectrum A)
    (hcorner : ∃ b : A, Positive b ∧
      (∀ x y : A, (b * x * b) * (b * y * b) = (b * y * b) * (b * x * b)) ∧
      elementWeight b t ≠ 0) :
    ∃ b : A, Positive b ∧ (∀ s : Spectrum A, elementWeight b s ≤ 1) ∧
      elementWeight b t = 1 := by
  obtain ⟨b, hb, hc, ht⟩ := hcorner
  have hw := elementWeight_isWeight_of_separable hSep hb htrace
  have hfinite : FiniteWeight (elementWeight b) := fun s ↦
    ne_top_of_le_ne_top (hf s) (elementWeight_le_dimensionWeight b s)
  have hbound := elementWeight_le_one_of_commuting_sandwiches hb hw hfinite hc
  refine ⟨b, hb, hbound, ?_⟩
  have hself : IsSelfAdjoint b := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact IsSelfAdjoint.of_nonneg hb
  exact elementWeight_eq_one_of_commutative_hereditary hb hw hfinite
    (hereditaryAlgebra_commutative_of_sandwiches hself hc) ht

/-- [For a star-algebra isomorphism with a finite-matrix field algebra and an irreducible
Hilbert-space representation of the original algebra, some single-entry scalar field
has an inverse image that acts as a nonzero operator in that representation](goal). -/
-- @node: matrix_chart_exists_nonzero_entry
lemma matrix_chart_exists_nonzero_entry
    (e : A ≃⋆ₐ[ℂ] C₀(X, CStarMatrix (Fin n) (Fin n) ℂ))
    (π : HilbertRepresentation.{v, v} A) :
    ∃ (g : C₀(X, ℂ)) (i j : Fin n), π.ρ (e.symm (finiteMatrixEntryField g i j)) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := π.exists_nonzero_action
  by_contra h
  push Not at h
  apply ha
  have heq : a = ∑ i : Fin n, ∑ j : Fin n,
      e.symm (finiteMatrixEntryField (finiteMatrixCoefficient (e a) i j) i j) := by
    simpa only [map_sum, e.symm_apply_apply] using
      congrArg e.symm (finiteMatrixField_sum_entries (e a))
  rw [heq, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j _ ↦ h _ i j)

/-- If [the algebra is separable](hyp:hSep), [all its irreducible representation dimensions
are finite](hyp:hf), and [the Archbold–Somerset trace estimate holds](hyp:htrace), then
[a star-algebra isomorphism with a finite-matrix field algebra gives, at each spectrum
point, a positive element with represented rank at most one everywhere and exactly one
at that point](goal). -/
-- @node: positive_rank_one_patch_of_matrix_chart
lemma positive_rank_one_patch_of_matrix_chart
    (hSep : Separability A) (hf : FiniteWeight (dimensionWeight A))
    (htrace : ArchboldSomersetTraceEstimate.{v, v + 1})
    (e : A ≃⋆ₐ[ℂ] C₀(X, CStarMatrix (Fin n) (Fin n) ℂ)) (t : Spectrum A) :
    ∃ b : A, Positive b ∧ (∀ s : Spectrum A, elementWeight b s ≤ 1) ∧
      elementWeight b t = 1 := by
  let π : HilbertRepresentation.{v, v} A := Quotient.out t
  obtain ⟨g, i, j, hne⟩ := matrix_chart_exists_nonzero_entry e π
  let q := e.symm (finiteMatrixEntryField g i j)
  let b := star q * q
  have hb : Positive b := by
    let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact star_mul_self_nonneg q
  have heq : b = e.symm (finiteMatrixEntryField (star g * g) j j) := by
    dsimp only [b, q]
    rw [← map_star, ← map_mul, finiteMatrixEntryField_star_mul_self]
  apply positive_rank_one_patch_of_commuting_sandwiches hSep hf htrace t
  refine ⟨b, hb, ?_, ?_⟩
  · rw [heq]
    exact starAlgEquiv_commuting_sandwiches_of_diagonal e (star g * g) j
  · intro hzero
    have hker := (elementWeight_eq_zero_iff_mem_algebraKernel b t).mp hzero
    have hπb : π.ρ b = 0 := by
      change b ∈ π.kernel
      rw [← algebraKernel_mk π,
        show (Quotient.mk _ π : Spectrum A) = t from Quotient.out_eq t]
      exact hker
    have hπq : π.ρ q = 0 := (CStarRing.star_mul_self_eq_zero_iff (π.ρ q)).mp (by
      simpa only [b, map_mul, map_star] using hπb)
    exact hne hπq

end Papers.LiminaryCharacterization20261113

