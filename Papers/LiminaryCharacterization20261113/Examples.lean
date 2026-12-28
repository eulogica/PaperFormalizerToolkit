module

public import Papers.LiminaryCharacterization20261113.FellCondition
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixFunctions
public import Papers.LiminaryCharacterization20261113.Helpers.RealizationCore
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedComplements

/-! # Examples 6.2 and 6.3 and Remark 6.4

The algebra of continuous functions from a convergent sequence to the two-by-two matrices has
Pedersen length 1, Pedersen rank 2 and Fell rank 1, while its element diag(1, t) has length 2 and
rank ω + 1. Hence a hereditary subalgebra can have larger Pedersen rank than the algebra, and the
rank of a product of commuting positive elements can exceed the rank of a factor. The subalgebra of
functions with scalar value at the limit has Pedersen length 2, and its Pedersen rank and its Fell
rank are both ω + 1.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers Topology
open scoped CStarAlgebra ComplexOrder

/-- Let [a homeomorphism](hyp:e) from the convergent sequence onto [a preliminary weighted
space](hyp:hX) [carry the weight to the dropping weight with a value c](hyp:hw) [different from
one](hyp:hc). Then [the length is 2 and the rank is ω + 1](goal). -/
lemma length_rank_of_homeomorph_drop {Z : Type u} [TopologicalSpace Z] {w : Z → ℕ∞}
    (hX : PreliminarySpace Z w) (e : ConvergentSequence ≃ₜ Z) {c : ℕ∞} (hc : c ≠ 1)
    (hw : ∀ x, w (e x) = dropWeight c x) :
    spaceLength w = 2 ∧ spaceRank w = Ordinal.omega0 + 1 := by
  have key (x : ConvergentSequence) :
      (∀ᶠ y in 𝓝 (e x), w y = w (e x)) ↔ ∀ᶠ y in 𝓝 x, dropWeight c y = dropWeight c x := by
    rw [← e.map_nhds_eq, eventually_map]
    simp only [hw]
  refine length_rank_of_unique_drop hX (x₀ := e OnePoint.infty) (hw _) (fun z hz ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := e.surjective z
    exact (key x).mpr ((dropWeight_locally_constant hc).1 x fun h ↦ hz (h ▸ rfl))
  · rw [key]
    exact (dropWeight_locally_constant hc).2

/-- For [a preliminary algebra](hyp:hA) [that is separable](hyp:hSep), if [a positive
element](hyp:ha) [has positive finite weight everywhere](hyp:hpos,hfin), then [the spectrum with
that weight is a preliminary space](goal). -/
lemma elementWeight_preliminarySpace {A : Type u} [NonUnitalCStarAlgebra A]
    (hSep : Separability A) (hA : IsPreliminary A) {a : A} (ha : Positive a)
    (hpos : ∀ t, 0 < elementWeight a t) (hfin : ∀ t, elementWeight a t ≠ ⊤) :
    PreliminarySpace (Spectrum A) (elementWeight a) := by
  have h1 := dimensionWeight_preliminarySpace hA (dimensionWeight_isWeight_of_separable hSep)
  have h2 := elementWeight_isWeight_of_separable hSep ha
  exact ⟨h1.secondCountable, h1.locallyCompact, h1.hereditarilyBaire, h1.t0, h2.domain,
    h2.inequality, hfin, hpos⟩

/-- [The square of the absolute value of an element is positive](goal). -/
lemma positive_star_mul_self {A : Type u} [NonUnitalCStarAlgebra A] (b : A) :
    Positive (star b * b) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact star_mul_self_nonneg b

section FirstExample

/-- The [algebra of Example 6.2](goal): the continuous functions from the convergent sequence to
the two-by-two complex matrices. -/
abbrev SequenceMatrices : Type := C(ConvergentSequence, TwoMatrix)

/-- [The convergent sequence is second countable](goal). -/
instance : SecondCountableTopology ConvergentSequence :=
  convergentSequence_fellSpace.secondCountable

/-- [The algebra of Example 6.2 is separable](goal). -/
lemma sequenceMatrices_separability : Separability SequenceMatrices := matrixFunctions_separability

/-- [The spectrum of the algebra of Example 6.2 is the convergent sequence](goal). -/
noncomputable def sequenceMatricesSpectrum : ConvergentSequence ≃ₜ Spectrum SequenceMatrices :=
  matrixFibres.homeomorph sequenceMatrices_separability

/-- [Every irreducible representation of the algebra of Example 6.2 has dimension two](goal). -/
lemma dimensionWeight_sequenceMatrices (t : Spectrum SequenceMatrices) :
    dimensionWeight SequenceMatrices t = 2 := by
  obtain ⟨x, rfl⟩ := sequenceMatricesSpectrum.surjective t
  exact dimensionWeight_matrixFibres_point x

/-- For [a real function](hyp:f) on a space, the [diagonal matrix function](goal) has entries one
and that function. -/
noncomputable def diagonalFunction {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) :
    C(X, TwoMatrix) where
  toFun x := twoDiagonal 1 (f x : ℂ)
  continuous_toFun := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (map_continuous f)

/-- [If the function is nonnegative](hyp:hf), then [the diagonal matrix function is
positive](goal). -/
lemma positive_diagonalFunction {X : Type} [TopologicalSpace X] [CompactSpace X] {f : C(X, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : Positive (diagonalFunction f) := by
  let g : C(X, ℝ) := ⟨fun x ↦ Real.sqrt (f x), by fun_prop⟩
  have h1 : diagonalFunction f = star (diagonalFunction g) * diagonalFunction g := by
    ext x i j
    have h2 : ((Real.sqrt (f x) : ℝ) : ℂ) * ((Real.sqrt (f x) : ℝ) : ℂ) = (f x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
    change twoDiagonal 1 (f x : ℂ) i j =
      (star (twoDiagonal 1 (g x : ℂ)) * twoDiagonal 1 (g x : ℂ)) i j
    rw [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply, CStarMatrix.star_apply]
    fin_cases i <;> fin_cases j <;> simp [twoDiagonal, g, h2]
  rw [h1]
  exact positive_star_mul_self _

/-- The [element diag(1, t) of Example 6.2](goal), where t is the coordinate of the convergent
sequence in the real line. -/
noncomputable def sequenceDiagonal : SequenceMatrices := diagonalFunction sequenceCoordinate

/-- [The coordinate of the convergent sequence is nonnegative](goal). -/
lemma sequenceCoordinate_nonneg (x : ConvergentSequence) : 0 ≤ sequenceCoordinate x := by
  induction x using OnePoint.rec with
  | infty => exact le_rfl
  | coe n =>
    change (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)
    positivity

/-- [The element diag(1, t) has weight 1 at the limit and weight 2 at every other point](goal). -/
lemma elementWeight_sequenceDiagonal (x : ConvergentSequence) :
    elementWeight sequenceDiagonal (sequenceMatricesSpectrum x) = dropWeight 2 x := by
  refine (elementWeight_matrixFibres_point sequenceDiagonal x).trans ?_
  induction x using OnePoint.rec with
  | infty =>
    have h1 : sequenceDiagonal (OnePoint.infty : ConvergentSequence) = twoDiagonal 1 0 := by
      change twoDiagonal 1 ((0 : ℝ) : ℂ) = _
      rw [Complex.ofReal_zero]
    rw [h1, finrank_twoDiagonal_zero one_ne_zero]
    rfl
  | coe n =>
    have h1 : sequenceDiagonal (n : OnePoint ℕ) =
        twoDiagonal 1 (sequenceCoordinate (n : OnePoint ℕ) : ℂ) := rfl
    rw [h1, finrank_twoDiagonal one_ne_zero
      (Complex.ofReal_ne_zero.mpr (sequenceCoordinate_coe_ne_zero n))]
    rfl

/-- [The algebra of Example 6.2 is preliminary](goal). -/
lemma sequenceMatrices_isPreliminary : IsPreliminary SequenceMatrices :=
  (matrixFibres (X := ConvergentSequence)).isPreliminary

/-- [The algebra of continuous functions from the convergent sequence to the two-by-two matrices has
Pedersen length 1, Pedersen rank 2 and Fell rank 1](goal). -/
-- @node: ex:diagonal-element-algebra
theorem sequenceMatrices_ranks :
    pedersenLength SequenceMatrices = 1 ∧ pedersenRank SequenceMatrices = 2 ∧
      fellRank sequenceMatrices_isPreliminary.1 = 1 := by
  have hX := dimensionWeight_preliminarySpace sequenceMatrices_isPreliminary
    (dimensionWeight_isWeight_of_separable sequenceMatrices_separability)
  have : Nonempty (Spectrum SequenceMatrices) := ⟨sequenceMatricesSpectrum OnePoint.infty⟩
  obtain ⟨h1, h2⟩ := constantWeight_length_rank hX (c := 2) dimensionWeight_sequenceMatrices
  refine ⟨h1, h2.trans Nat.cast_ofNat, ?_⟩
  refine (fellCondition_iff_fellRank_eq_one (nontrivial_of_nonempty_spectrum this)
    sequenceMatrices_isPreliminary.1).mp fun t ↦ ?_
  let p : SequenceMatrices := diagonalFunction 0
  have hp : IsStarProjection p := by
    constructor
    · ext x i j
      change (twoDiagonal 1 ((0 : ℝ) : ℂ) * twoDiagonal 1 ((0 : ℝ) : ℂ)) i j =
        twoDiagonal 1 ((0 : ℝ) : ℂ) i j
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [twoDiagonal]
    · ext x i j
      change star (twoDiagonal 1 ((0 : ℝ) : ℂ)) i j = twoDiagonal 1 ((0 : ℝ) : ℂ) i j
      rw [CStarMatrix.star_apply]
      fin_cases i <;> fin_cases j <;> simp [twoDiagonal]
  refine ⟨univ, univ_mem, p, positive_diagonalFunction fun _ ↦ le_rfl, fun π _ ↦
    ⟨hp.map π.ρ, ?_⟩⟩
  refine (hilbertDimension_closedRange_eq_one_iff _).mp ?_
  change elementWeight p (Quotient.mk _ π) = 1
  obtain ⟨x, hx⟩ := sequenceMatricesSpectrum.surjective (Quotient.mk _ π)
  rw [← hx]
  refine (elementWeight_matrixFibres_point p x).trans ?_
  have h3 : p x = twoDiagonal 1 0 := by
    change twoDiagonal 1 ((0 : ℝ) : ℂ) = _
    rw [Complex.ofReal_zero]
  rw [h3, finrank_twoDiagonal_zero one_ne_zero]
  rfl

/-- [The element diag(1, t) has length 2 and rank ω + 1, and the hereditary subalgebra that it
generates has Pedersen length 2 and Pedersen rank ω + 1](goal). -/
-- @node: ex:diagonal-element
theorem sequenceDiagonal_ranks :
    elementWeightLength sequenceDiagonal = 2 ∧
      elementWeightRank sequenceDiagonal = Ordinal.omega0 + 1 ∧
      pedersenLength (hereditaryAlgebra sequenceDiagonal) = 2 ∧
      pedersenRank (hereditaryAlgebra sequenceDiagonal) = Ordinal.omega0 + 1 := by
  have h2 : (2 : ℕ∞) ≠ 1 := by norm_num
  have ha : Positive sequenceDiagonal := positive_diagonalFunction sequenceCoordinate_nonneg
  have hdrop (x : ConvergentSequence) : 0 < dropWeight 2 x ∧ dropWeight 2 x ≠ ⊤ := by
    induction x using OnePoint.rec with
    | infty => exact ⟨one_pos, ENat.one_ne_top⟩
    | coe n => exact ⟨two_pos, ENat.natCast_ne_top 2⟩
  have hw (t : Spectrum SequenceMatrices) :
      0 < elementWeight sequenceDiagonal t ∧ elementWeight sequenceDiagonal t ≠ ⊤ := by
    obtain ⟨x, rfl⟩ := sequenceMatricesSpectrum.surjective t
    rw [elementWeight_sequenceDiagonal]
    exact hdrop x
  have hX := elementWeight_preliminarySpace sequenceMatrices_separability
    sequenceMatrices_isPreliminary ha (fun t ↦ (hw t).1) fun t ↦ (hw t).2
  obtain ⟨h3, h4⟩ := length_rank_of_homeomorph_drop hX sequenceMatricesSpectrum h2
    elementWeight_sequenceDiagonal
  obtain ⟨⟨h5, h6⟩, -⟩ := elementWeight_rank_eq_hereditary sequenceMatrices_separability
    sequenceDiagonal ⟨sequenceMatrices_isPreliminary.1, ha, fun t ↦ (hw t).2⟩
  exact ⟨h3, h4, h6.symm.trans h3, h5.symm.trans h4⟩

/-- [There are commuting positive elements b and c with finite weights in a separable preliminary
algebra for which the rank of the weight of bc is larger than the smaller of the ranks of the
weights of b and c](goal). -/
-- @node: rem:product
theorem exists_rank_mul_gt_min :
    ∃ b c : SequenceMatrices, Positive b ∧ Positive c ∧ Commute b c ∧
      FiniteWeight (elementWeight b) ∧ FiniteWeight (elementWeight c) ∧
      min (elementWeightRank b) (elementWeightRank c) < elementWeightRank (b * c) := by
  have hone (t : Spectrum SequenceMatrices) : elementWeight (1 : SequenceMatrices) t = 2 := by
    obtain ⟨x, rfl⟩ := sequenceMatricesSpectrum.surjective t
    refine (elementWeight_matrixFibres_point 1 x).trans ?_
    have h1 : LinearMap.range (twoMatrixAction ((1 : SequenceMatrices) x)).toLinearMap = ⊤ := by
      rw [ContinuousMap.one_apply, map_one]
      exact LinearMap.range_id
    rw [h1, finrank_top]
    simp
  have hrank : elementWeightRank (1 : SequenceMatrices) = 2 := by
    rw [elementWeightRank, show elementWeight (1 : SequenceMatrices) =
      dimensionWeight SequenceMatrices from
      funext fun t ↦ (hone t).trans (dimensionWeight_sequenceMatrices t).symm]
    exact sequenceMatrices_ranks.2.1
  have hle (t : Spectrum SequenceMatrices) : elementWeight sequenceDiagonal t ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [dimensionWeight_sequenceMatrices]; exact ENat.natCast_ne_top 2)
      (elementWeight_le_dimensionWeight sequenceDiagonal t)
  have h1 : Positive (1 : SequenceMatrices) := by
    have h2 : star (1 : SequenceMatrices) * 1 = 1 := by
      refine ContinuousMap.ext fun x ↦ ?_
      change star (1 : TwoMatrix) * 1 = 1
      rw [star_one, one_mul]
    exact h2 ▸ positive_star_mul_self (1 : SequenceMatrices)
  have hcomm : Commute sequenceDiagonal 1 := by
    refine ContinuousMap.ext fun x ↦ ?_
    change sequenceDiagonal x * 1 = 1 * sequenceDiagonal x
    rw [mul_one, one_mul]
  have hmul : sequenceDiagonal * 1 = sequenceDiagonal := by
    refine ContinuousMap.ext fun x ↦ ?_
    change sequenceDiagonal x * 1 = sequenceDiagonal x
    rw [mul_one]
  refine ⟨sequenceDiagonal, 1, positive_diagonalFunction sequenceCoordinate_nonneg, h1,
    hcomm, hle, fun t ↦ by rw [hone t]; exact ENat.natCast_ne_top 2, ?_⟩
  rw [hmul, hrank, sequenceDiagonal_ranks.2.1]
  refine (min_le_right _ _).trans_lt ?_
  refine lt_of_lt_of_le ?_ (le_self_add (a := Ordinal.omega0))
  exact_mod_cast Ordinal.natCast_lt_omega0 2

end FirstExample

section SecondExample

/-- The [unital star subalgebras](goal) of [a unital C*-algebra](hyp:A). -/
abbrev UnitalStarSubalgebra (A : Type) [CStarAlgebra A] : Type := StarSubalgebra ℂ A

/-- [A closed](hyp:hS) [unital star subalgebra](hyp:S) of a unital C*-algebra is [a unital
C*-algebra](goal). -/
noncomputable abbrev UnitalStarSubalgebra.cstarAlgebra {A : Type} [CStarAlgebra A]
    (S : UnitalStarSubalgebra A) (hS : IsClosed (S : Set A)) : CStarAlgebra S :=
  StarSubalgebra.cstarAlgebra S (h_closed := hS)

/-- The [algebra of Example 6.3](goal) consists of the continuous functions from the convergent
sequence to the two-by-two matrices whose value at the limit is a multiple of the identity
matrix. -/
noncomputable def scalarLimitAlgebra :
    UnitalStarSubalgebra C(ConvergentSequence, TwoMatrix) where
  carrier := {F | ∃ c : ℂ, F OnePoint.infty = c • (1 : TwoMatrix)}
  mul_mem' := by
    rintro F G ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    change F OnePoint.infty * G OnePoint.infty = _
    rw [hc, hd, smul_mul_smul_comm, one_mul]
  add_mem' := by
    rintro F G ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    change F OnePoint.infty + G OnePoint.infty = _
    rw [hc, hd, add_smul]
  algebraMap_mem' c := ⟨c, Algebra.algebraMap_eq_smul_one (R := ℂ) (A := TwoMatrix) c⟩
  star_mem' := by
    rintro F ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    change star (F OnePoint.infty) = _
    rw [hc, star_smul, star_one]

/-- The [first entry of a two-by-two matrix](goal). -/
def firstEntry (M : TwoMatrix) : ℂ := M 0 0

/-- [A multiple of the identity matrix is determined by its first entry](goal). -/
lemma firstEntry_smul_one (c : ℂ) : firstEntry (c • (1 : TwoMatrix)) = c := by
  change c * (1 : TwoMatrix) 0 0 = c
  rw [CStarMatrix.one_apply_eq, mul_one]

/-- [A matrix function belongs to the algebra of Example 6.3 exactly when its value at the limit is
its first entry times the identity matrix](goal). -/
lemma mem_scalarLimitAlgebra_iff (F : C(ConvergentSequence, TwoMatrix)) :
    F ∈ scalarLimitAlgebra ↔
      F OnePoint.infty = firstEntry (F OnePoint.infty) • (1 : TwoMatrix) := by
  constructor
  · rintro ⟨c, hc⟩
    rw [hc, firstEntry_smul_one]
  · intro h
    exact ⟨_, h⟩

/-- [The algebra of Example 6.3 is closed](goal). -/
lemma scalarLimitAlgebra_isClosed :
    IsClosed (scalarLimitAlgebra : Set C(ConvergentSequence, TwoMatrix)) := by
  have h1 : (scalarLimitAlgebra : Set C(ConvergentSequence, TwoMatrix)) =
      {F | F OnePoint.infty = firstEntry (F OnePoint.infty) • (1 : TwoMatrix)} :=
    Set.ext mem_scalarLimitAlgebra_iff
  rw [h1]
  have h2 : Continuous fun F : C(ConvergentSequence, TwoMatrix) ↦ F OnePoint.infty :=
    continuous_eval_const _
  have h3 : Continuous firstEntry :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  exact isClosed_eq h2 ((h3.comp h2).smul continuous_const)

/-- The [C*-algebra of Example 6.3](goal). -/
abbrev ScalarLimit : Type := scalarLimitAlgebra

/-- [The algebra of Example 6.3 is a unital C*-algebra](goal). -/
noncomputable instance : CStarAlgebra ScalarLimit :=
  UnitalStarSubalgebra.cstarAlgebra scalarLimitAlgebra scalarLimitAlgebra_isClosed

/-- [The algebra of Example 6.3 is separable](goal). -/
lemma scalarLimit_separability : Separability ScalarLimit := by
  have h1 : SecondCountableTopology TwoMatrix :=
    (inferInstance : SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have h2 : SecondCountableTopology C(ConvergentSequence, TwoMatrix) := inferInstance
  exact (inferInstance : TopologicalSpace.SeparableSpace ScalarLimit)

/-- The [scalar value at the limit](goal) of [an element](hyp:F) of the algebra of Example 6.3. -/
noncomputable def limitValue (F : ScalarLimit) : ℂ := firstEntry (F.1 OnePoint.infty)

/-- [The value of an element at the limit is its scalar value times the identity matrix](goal). -/
lemma apply_infty_eq (F : ScalarLimit) :
    F.1 OnePoint.infty = limitValue F • (1 : TwoMatrix) := (mem_scalarLimitAlgebra_iff _).mp F.2

/-- [If the value at the limit is a multiple of the identity matrix](hyp:h), then [the scalar value
is the factor](goal). -/
lemma limitValue_eq {F : ScalarLimit} {c : ℂ} (h : F.1 OnePoint.infty = c • (1 : TwoMatrix)) :
    limitValue F = c := by
  rw [limitValue, h, firstEntry_smul_one]

/-- The [scalar character at the limit](goal) on the algebra of Example 6.3. -/
noncomputable def limitCharacter : ScalarLimit →⋆ₐ[ℂ] ℂ where
  toFun := limitValue
  map_one' := limitValue_eq (by rw [one_smul]; rfl)
  map_zero' := limitValue_eq (by rw [zero_smul]; rfl)
  map_add' F G := limitValue_eq (by rw [add_smul, ← apply_infty_eq, ← apply_infty_eq]; rfl)
  map_mul' F G := limitValue_eq (by
    rw [← one_mul (1 : TwoMatrix), ← smul_mul_smul_comm, ← apply_infty_eq, ← apply_infty_eq]
    rfl)
  commutes' c := limitValue_eq (Algebra.algebraMap_eq_smul_one (R := ℂ) (A := TwoMatrix) c)
  map_star' F := limitValue_eq (by rw [← star_one, ← star_smul, ← apply_infty_eq]; rfl)

/-- [The character at the limit takes an element to its scalar value there](goal). -/
lemma limitCharacter_apply (F : ScalarLimit) : limitCharacter F = limitValue F := rfl

/-- [The representation of a character is multiplication by the values of the character](goal). -/
lemma characterRepresentation_rho {A : Type} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) (a : A) :
    (characterRepresentation χ).ρ a = χ a • 1 := by
  obtain ⟨U, hU⟩ := Classical.choose_spec (characterRepresentation_exists χ)
  ext x
  apply U.injective
  refine (hU a x).trans ?_
  exact (U.map_smul (χ a) x).symm

/-- [The representation of a character is finite-dimensional](goal). -/
lemma characterRepresentation_finiteDimensional {A : Type} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) :
    FiniteDimensional ℂ (characterRepresentation χ).H := by
  obtain ⟨U, -⟩ := Classical.choose_spec (characterRepresentation_exists χ)
  exact Module.Finite.equiv U.toLinearEquiv.symm

/-- For [a point of the sequence](hyp:n), the [evaluation at that point](goal) on the algebra of
Example 6.3 acts on the two-dimensional Hilbert space. -/
noncomputable def sequenceEvaluation (n : ℕ) : ScalarLimit →⋆ₙₐ[ℂ] (TwoSpace →L[ℂ] TwoSpace) :=
  (matrixEvaluation (n : ConvergentSequence)).comp
    (scalarLimitAlgebra.subtype.toNonUnitalStarAlgHom)

open scoped Classical in
/-- For [a point of the sequence](hyp:n) and [a matrix](hyp:M), the [matrix function supported at
that point](goal) has that matrix as its value there and vanishes elsewhere. -/
noncomputable def pointFunction (n : ℕ) (M : TwoMatrix) : ScalarLimit :=
  ⟨⟨fun x ↦ if x = (n : OnePoint ℕ) then M else 0, by
    have h1 : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      have := OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
      rwa [image_singleton] at this
    have h2 : IsClopen {x : ConvergentSequence | x = (n : OnePoint ℕ)} :=
      ⟨isClosed_singleton, h1⟩
    exact continuous_const.if (fun x hx ↦ by
      rw [h2.frontier_eq] at hx
      exact absurd hx (notMem_empty x)) continuous_const⟩, 0, by
    change (if (OnePoint.infty : OnePoint ℕ) = (n : OnePoint ℕ) then M else 0) = _
    rw [if_neg (OnePoint.infty_ne_coe n), zero_smul]⟩

/-- [The function supported at a point has the given value there](goal). -/
lemma pointFunction_apply_self (n : ℕ) (M : TwoMatrix) :
    (pointFunction n M).1 (n : OnePoint ℕ) = M := if_pos rfl

/-- [Evaluation at a point of the sequence maps the algebra of Example 6.3 onto all operators on the
two-dimensional space](goal). -/
lemma sequenceEvaluation_surjective (n : ℕ) : Function.Surjective (sequenceEvaluation n) := by
  intro T
  refine ⟨pointFunction n (twoMatrixAction.symm T), ?_⟩
  change twoMatrixAction ((pointFunction n (twoMatrixAction.symm T)).1 (n : OnePoint ℕ)) = T
  rw [pointFunction_apply_self]
  exact twoMatrixAction.apply_symm_apply T

/-- The [irreducible representation of the algebra of Example 6.3 at a point](goal): the scalar
character at the limit and the two-dimensional evaluation at every other point. -/
noncomputable def scalarLimitFibre : ConvergentSequence → HilbertRepresentation.{0, 0} ScalarLimit
  | OnePoint.infty => characterRepresentation limitCharacter
  | OnePoint.some n => .ofSurjective (sequenceEvaluation n) (sequenceEvaluation_surjective n)

/-- [An element of the algebra of Example 6.3 vanishes in the fibre at a point exactly when its
value at the point is zero](goal). -/
lemma scalarLimitFibre_eq_zero_iff (x : ConvergentSequence) (F : ScalarLimit) :
    (scalarLimitFibre x).ρ F = 0 ↔ F.1 x = 0 := by
  induction x using OnePoint.rec with
  | infty =>
    change (characterRepresentation limitCharacter).ρ F = 0 ↔ F.1 OnePoint.infty = 0
    have := (characterRepresentation limitCharacter).nontrivial
    rw [characterRepresentation_rho, smul_eq_zero_iff_left one_ne_zero, apply_infty_eq]
    exact (smul_eq_zero_iff_left (one_ne_zero (α := TwoMatrix))).symm
  | coe n =>
    change twoMatrixAction (F.1 (n : OnePoint ℕ)) = 0 ↔ _
    exact map_eq_zero_iff twoMatrixAction twoMatrixAction.injective

/-- [The representations at the points are the fibre evaluations of the algebra of Example
6.3](goal). -/
noncomputable def scalarLimitFibres : FibreEvaluation ConvergentSequence ScalarLimit where
  central := scalarFunction.codRestrict scalarLimitAlgebra fun f ↦
    ⟨f OnePoint.infty, scalarFunction_apply f _⟩
  commute f F := Subtype.ext (scalarFunction_commute f F.1)
  fibre := scalarLimitFibre
  finite x := by
    induction x using OnePoint.rec with
    | infty => exact characterRepresentation_finiteDimensional limitCharacter
    | coe n => exact (inferInstance : FiniteDimensional ℂ TwoSpace)
  fibre_central x f := by
    induction x using OnePoint.rec with
    | infty =>
      refine (characterRepresentation_rho limitCharacter _).trans (congrArg (· • 1) ?_)
      refine (limitCharacter_apply _).trans (limitValue_eq ?_)
      exact scalarFunction_apply f OnePoint.infty
    | coe n =>
      change twoMatrixAction (scalarFunction f (n : OnePoint ℕ)) = _
      rw [scalarFunction_apply, map_smul, map_one]
      rfl
  small x F hF ε hε :=
    exists_scalarFunction_mul_norm_lt ((scalarLimitFibre_eq_zero_iff x F).mp hF) hε
  isOpen_ne_zero F := by
    have h1 : {x | (scalarLimitFibre x).ρ F ≠ 0} = {x | F.1 x ≠ 0} := by
      ext x
      exact not_congr (scalarLimitFibre_eq_zero_iff x F)
    rw [h1]
    exact isOpen_ne_fun (map_continuous F.1) continuous_const

/-- [The spectrum of the algebra of Example 6.3 is the convergent sequence](goal). -/
noncomputable def scalarLimitSpectrum : ConvergentSequence ≃ₜ Spectrum ScalarLimit :=
  scalarLimitFibres.homeomorph scalarLimit_separability

/-- [The irreducible representation at the limit has dimension 1 and those at the other points have
dimension 2](goal). -/
lemma dimensionWeight_scalarLimit (x : ConvergentSequence) :
    dimensionWeight ScalarLimit (scalarLimitSpectrum x) = dropWeight 2 x := by
  induction x using OnePoint.rec with
  | infty =>
    exact dimensionWeight_characterRepresentation limitCharacter
  | coe n =>
    change hilbertDimension TwoSpace = 2
    rw [hilbertDimension, if_pos (inferInstance : FiniteDimensional ℂ TwoSpace)]
    simp

/-- [The algebra of Example 6.3 is preliminary](goal). -/
lemma scalarLimit_isPreliminary : IsPreliminary ScalarLimit := scalarLimitFibres.isPreliminary

/-- [The algebra of Example 6.3 has Pedersen length 2 and Pedersen rank ω + 1](goal). -/
-- @node: ex:scalar-drop
theorem scalarLimit_pedersen :
    pedersenLength ScalarLimit = 2 ∧ pedersenRank ScalarLimit = Ordinal.omega0 + 1 :=
  length_rank_of_homeomorph_drop (dimensionWeight_preliminarySpace scalarLimit_isPreliminary
    (dimensionWeight_isWeight_of_separable scalarLimit_separability)) scalarLimitSpectrum
    (by norm_num) dimensionWeight_scalarLimit

/-- [The unit of a unital C*-algebra has weight equal to the dimension of the representation at
every point of the spectrum](goal). -/
lemma elementWeight_one {A : Type u} [CStarAlgebra A] (t : Spectrum A) :
    elementWeight (1 : A) t = dimensionWeight A t := by
  induction t using Quotient.inductionOn with
  | h π =>
    change hilbertDimension (LinearMap.range (π.ρ 1).toLinearMap).topologicalClosure =
      hilbertDimension π.H
    have h1 : (LinearMap.range (π.ρ 1).toLinearMap).topologicalClosure = ⊤ := by
      rw [representation_map_one]
      refine eq_top_iff.mpr (le_trans ?_ (Submodule.le_topologicalClosure _))
      exact fun x _ ↦ ⟨x, rfl⟩
    rw [h1]
    exact hilbertDimension_eq_of_equiv (Submodule.topEquiv (R := ℂ) (M := π.H))

/-- [An element of the algebra of Example 6.3 has weight at a point of the sequence equal to the
rank of its value there](goal). -/
lemma elementWeight_scalarLimit_coe (F : ScalarLimit) (n : ℕ) :
    elementWeight F (scalarLimitSpectrum (n : OnePoint ℕ)) =
      Module.finrank ℂ (LinearMap.range (twoMatrixAction (F.1 (n : OnePoint ℕ))).toLinearMap) :=
  hilbertDimension_closedRange_eq_finrank (twoMatrixAction (F.1 (n : OnePoint ℕ)))

/-- [An invertible matrix](hyp:hM) [acts with rank two](goal). -/
lemma finrank_of_isUnit {M : TwoMatrix} (hM : IsUnit M) :
    Module.finrank ℂ (LinearMap.range (twoMatrixAction M).toLinearMap) = 2 := by
  obtain ⟨N, hN⟩ := hM.exists_right_inv
  have h1 : LinearMap.range (twoMatrixAction M).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun v ↦ ⟨twoMatrixAction N v, ?_⟩
    change (twoMatrixAction M * twoMatrixAction N) v = v
    rw [← map_mul, hN, map_one]
    rfl
  rw [h1, finrank_top]
  simp

/-- If [an element of the algebra of Example 6.3 does not vanish at the limit](hyp:ha), then [its
weight is not locally constant at the limit](goal): it is one there and two at all sufficiently late
points. -/
lemma not_eventually_eq_of_ne_zero {F : ScalarLimit} (ha : F.1 OnePoint.infty ≠ 0) :
    ¬ ∀ᶠ x in 𝓝 (OnePoint.infty : ConvergentSequence),
      elementWeight F (scalarLimitSpectrum x) =
        elementWeight F (scalarLimitSpectrum OnePoint.infty) := by
  intro h
  have hc : limitValue F ≠ 0 := fun h0 ↦ ha (by rw [apply_infty_eq, h0, zero_smul])
  have hunit : IsUnit (F.1 OnePoint.infty) := by
    rw [apply_infty_eq]
    refine ⟨⟨limitValue F • 1, (limitValue F)⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_mul, one_smul]
  have h1 : ∀ᶠ x in 𝓝 (OnePoint.infty : ConvergentSequence), IsUnit (F.1 x) :=
    (map_continuous F.1).continuousAt.eventually (Units.isOpen.mem_nhds hunit)
  obtain ⟨n, hn1, hn2⟩ :=
    ((OnePoint.tendsto_coe_infty (X := ℕ)).eventually (h.and h1)).exists
  have h2 : elementWeight F (scalarLimitSpectrum (n : OnePoint ℕ)) = 2 := by
    rw [elementWeight_scalarLimit_coe, finrank_of_isUnit hn2]
    rfl
  have h3 : elementWeight F (scalarLimitSpectrum OnePoint.infty) ≤ 1 :=
    (elementWeight_le_dimensionWeight F _).trans (dimensionWeight_scalarLimit _).le
  change elementWeight F (scalarLimitSpectrum (n : OnePoint ℕ)) = _ at hn1
  rw [← hn1, h2] at h3
  exact absurd h3 (by norm_num)

/-- If [every weight is positive](hyp:hX) and [the weight is not locally constant at some
point](hyp:hx), then [the rank of the space is at least ω + 1](goal). -/
lemma omega_add_one_le_spaceRank {X : Type u} [TopologicalSpace X] {w : X → ℕ∞}
    (hX : PreliminarySpace X w) {x : X} (hx : ¬ ∀ᶠ y in 𝓝 x, w y = w x) :
    Ordinal.omega0 + 1 ≤ spaceRank w := by
  obtain ⟨β, -, hβ⟩ := exists_stratum_of_notMem_derivative w (spaceLength w) x
    (by rw [weightDerivative_spaceLength_eq_empty hX]; exact notMem_empty x)
  have h1 : x ∈ weightDerivative w 1 := by
    rw [← zero_add (1 : Ordinal.{u}), weightDerivative_succ, weightDerivative_zero]
    simp only [localConstancyLocus, Set.mem_sdiff, mem_univ, true_and, nhdsWithin_univ,
      mem_ofPred_eq]
    exact hx
  have h2 : 1 ≤ β := by
    by_contra h
    refine hβ.2 (weightDerivative_antitone w ?_ h1)
    exact Order.add_one_le_of_lt (not_le.mp h)
  rw [spaceRank_eq_iSup_of_positive w hX.positive]
  refine le_trans ?_ (Ordinal.le_iSup _ x)
  rw [pointRank, pointOrder_eq_of_mem_stratum w hβ]
  refine add_le_add ?_ ?_
  · calc Ordinal.omega0 = Ordinal.omega0 * 1 := (mul_one _).symm
      _ ≤ Ordinal.omega0 * β := mul_le_mul_right h2 _
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (ENat.toNat_pos (ne_of_gt (hX.positive x)) (hX.finite x)).ne'

/-- [The algebra of Example 6.3 has Fell rank ω + 1, while its Fell rank at every point of the
sequence other than the limit is one](goal). -/
-- @node: ex:scalar-drop-fell
theorem scalarLimit_fellRank :
    fellRank scalarLimit_isPreliminary.1 = ((Ordinal.omega0 + 1 : Ordinal.{1}) : WithTop Ordinal) ∧
      ∀ n : ℕ, pointFellRank scalarLimit_isPreliminary.1
        (scalarLimitSpectrum (n : OnePoint ℕ)) = ((1 : Ordinal.{1}) : WithTop Ordinal) := by
  have hX := dimensionWeight_preliminarySpace scalarLimit_isPreliminary
    (dimensionWeight_isWeight_of_separable scalarLimit_separability)
  refine ⟨le_antisymm (iSup_le fun t ↦ ?_) ?_, fun n ↦ le_antisymm ?_ (one_le_pointFellRank _ _)⟩
  · refine (pointFellRank_le_iff_section _ t _).mpr
      ⟨univ, 1, ⟨⟨isOpen_univ, mem_univ t⟩, ?_, fun s _ ↦ ?_⟩, ?_⟩
    · have h1 := positive_star_mul_self (1 : ScalarLimit)
      rwa [star_one, one_mul] at h1
    · rw [elementWeight_one]
      exact ⟨hX.positive s, (hX.finite s).lt_top⟩
    · have h1 : (elementWeight (1 : ScalarLimit)) = dimensionWeight ScalarLimit :=
        funext elementWeight_one
      obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable _ hX
      have h2 := (restriction_global_invariants_le (dimensionWeight ScalarLimit) univ ⟨α, hα⟩).2
      rw [sectionRank, h1]
      exact h2.trans scalarLimit_pedersen.2.le
  · refine le_trans ?_ (le_iSup _ (scalarLimitSpectrum OnePoint.infty))
    refine le_iInf fun U ↦ le_iInf fun a ↦ le_iInf fun hs ↦ WithTop.coe_le_coe.mpr ?_
    have hF := fellSpace_of_isOpen
      ⟨hX.secondCountable, hX.locallyCompact, hX.hereditarilyBaire, hX.t0⟩ hs.neighborhood.1
    have hw := isWeight_restrict
      (elementWeight_isWeight_of_separable scalarLimit_separability hs.positive) U
    have hU : PreliminarySpace U fun s : U ↦ elementWeight a s.1 :=
      ⟨hF.secondCountable, hF.locallyCompact, hF.hereditarilyBaire, hF.t0, hw.domain,
        hw.inequality, fun s ↦ (hs.finiteSupport s.1 s.2).2.ne,
        fun s ↦ (hs.finiteSupport s.1 s.2).1⟩
    refine omega_add_one_le_spaceRank hU
      (x := ⟨scalarLimitSpectrum OnePoint.infty, hs.neighborhood.2⟩) fun h ↦ ?_
    have h1 : ∀ᶠ t in 𝓝 (scalarLimitSpectrum OnePoint.infty),
        elementWeight a t = elementWeight a (scalarLimitSpectrum OnePoint.infty) := by
      have h2 := hs.neighborhood.1.isOpenEmbedding_subtypeVal.map_nhds_eq
        ⟨scalarLimitSpectrum OnePoint.infty, hs.neighborhood.2⟩
      change ∀ᶠ t in 𝓝 (scalarLimitSpectrum OnePoint.infty), _
      rw [← h2, eventually_map]
      exact h
    rw [← scalarLimitSpectrum.map_nhds_eq, eventually_map] at h1
    refine not_eventually_eq_of_ne_zero (fun h0 ↦ ?_) h1
    have h2 := (hs.finiteSupport _ hs.neighborhood.2).1
    have h3 : (scalarLimitFibre OnePoint.infty).ρ a ≠ 0 :=
      ((scalarLimitFibre OnePoint.infty).closedRangeDimension_pos_iff_nonzero a).mp h2
    exact h3 ((scalarLimitFibre_eq_zero_iff _ _).mpr h0)
  · let p : ScalarLimit := pointFunction n (twoDiagonal 1 0)
    have hp : elementWeight p (scalarLimitSpectrum (n : OnePoint ℕ)) = 1 := by
      rw [elementWeight_scalarLimit_coe, pointFunction_apply_self,
        finrank_twoDiagonal_zero one_ne_zero]
      rfl
    have hU : IsOpen ({scalarLimitSpectrum (n : OnePoint ℕ)} : Set (Spectrum ScalarLimit)) := by
      have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
      rw [image_singleton] at h1
      have h2 := scalarLimitSpectrum.isOpenMap _ h1
      rwa [image_singleton] at h2
    refine (pointFellRank_le_iff_section _ _ 1).mpr
      ⟨{scalarLimitSpectrum (n : OnePoint ℕ)}, p, ⟨⟨hU, rfl⟩, ?_, ?_⟩, ?_⟩
    · have h1 : star p * p = p := by
        refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
        change star (p.1 x) * p.1 x = p.1 x
        by_cases hx : x = (n : OnePoint ℕ)
        · rw [hx, pointFunction_apply_self]
          ext i j
          rw [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply,
            CStarMatrix.star_apply]
          fin_cases i <;> fin_cases j <;> simp [twoDiagonal]
        · have h2 : p.1 x = 0 := if_neg hx
          rw [h2, mul_zero]
      exact h1 ▸ positive_star_mul_self p
    · rintro s rfl
      rw [hp]
      exact ⟨one_pos, ENat.one_ne_top.lt_top⟩
    · refine spaceRank_le_one_of_eq_one ?_
      rintro ⟨s, rfl⟩
      exact hp

end SecondExample

end Papers.LiminaryCharacterization20261113
