module

public import Papers.LiminaryCharacterization20261113.Helpers.FellLocality
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLastStratum
public import Papers.LiminaryCharacterization20261113.Helpers.C0FellRank
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRanks
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Direct sums, recursive unitizations, and the scatteredness gate

The realization family consists of small algebras; its ordinal indices live in the next
universe, as do the ranks of their Hilbert representation spectra.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal ComplexOrder CStarAlgebra

/-- A [bundled unital complex C*-algebra](goal) consists of a space together with its
unital complex C*-algebra structure. -/
def BundledUnitalCStar := Σ A : Type, CStarAlgebra A

/-- For [a bundled unital complex C*-algebra](hyp:B), the [associated C*-algebra
structure](goal) is the structure stored in the bundle. -/
noncomputable instance bundledUnitalCStarInstance (B : BundledUnitalCStar) :
    CStarAlgebra B.1 := B.2

/-- A [pointed unital complex C*-algebra](goal) is a bundled unital complex C*-algebra
together with a character, a map to the complex numbers preserving the algebra operations,
the unit, and the adjoint. -/
def PointedUnitalCStar := Σ B : BundledUnitalCStar, B.1 →⋆ₐ[ℂ] ℂ

/-- For [a possibly nonunital complex C*-algebra](hyp:A), the [scalar quotient
character](goal) of its unitization returns the scalar part of each element. -/
noncomputable def scalarQuotientCharacter (A : Type) [NonUnitalCStarAlgebra A] :
    Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ A with map_star' := Unitization.fst_star }

/-- For [a possibly nonunital complex C*-algebra](hyp:A) and [a matrix size](hyp:d),
the [bundled matrix algebra](goal) uses [the spectral order on the coefficient algebra](step:1),
[its compatible ordered ring structure](step:2), and [square matrices of the chosen size
with their C*-matrix norm](step:3). -/
noncomputable def matrixAlgebra (A : Type) [NonUnitalCStarAlgebra A] (d : ℕ) :
    BundledCStar.{0} :=
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  ⟨CStarMatrix (Fin d) (Fin d) A, inferInstance⟩
  -- @realizes M_d(A)(d by d matrices with the C*-matrix norm)

/-- For [a bundled unital complex C*-algebra](hyp:A) and [a matrix size](hyp:d),
the [bundled unital matrix algebra](goal) uses [the spectral order on the coefficient
algebra](step:1), [its compatible ordered ring structure](step:2), and [square matrices
of the chosen size with their C*-matrix norm and unit](step:3). -/
noncomputable def matrixUnitalAlgebra (A : BundledUnitalCStar) (d : ℕ) :
    BundledUnitalCStar :=
  letI := CStarAlgebra.spectralOrder A.1
  letI := CStarAlgebra.spectralOrderedRing A.1
  ⟨CStarMatrix (Fin d) (Fin d) A.1, inferInstance⟩

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1})

-- @node: ass:cofinal-choice
/-- For [a choice of an ordinal sequence at each ordinal stage](hyp:β), the
[cofinal-choice condition](goal) requires that, at every positive countable stage,
[the sequence is nondecreasing](step:1), [every term lies below that stage](step:2),
and [the supremum of the successors of its terms equals that stage](step:3). -/
def CofinalChoice : Prop :=
  ∀ α, 0 < α → α < omegaOne →
    Monotone (β α) ∧ -- @realizes \beta_n(nondecreasing sequence)
    (∀ n, β α n < α) ∧ -- @realizes \beta_n(indices strictly below the stage)
    (⨆ n, β α n + 1) = α -- @realizes \beta_n(successor heights cofinal in the stage)

-- The sequence β α and the local matrix family D belong to the recursive stage α below.
/-- Given [ordinal sequences for the recursive stages](hyp:β) and [their monotonicity,
strict lower-stage bounds, and cofinal successor heights](hyp:hβ), the [pointed realization
family](goal) assigns to each positive countable stage the scalar unitization of the c₀ sum
of two-by-two matrix algebras over the selected earlier stages, with its scalar quotient
character. At zero and at uncountable stages it assigns the complex numbers with the
identity character. -/
noncomputable def pointedRealization (hβ : CofinalChoice β) :
    Ordinal.{1} → PointedUnitalCStar :=
  Ordinal.lt_wf.fix fun α rec ↦
    if hpos : 0 < α then
      if hcount : α < omegaOne then
        let D : ℕ → Type := fun n ↦ -- @realizes D_n(stage α component M₂(A_(β α n)))
          (matrixUnitalAlgebra (rec (β α n) ((hβ α hpos hcount).2.1 n)).1 2).1
        ⟨⟨Unitization ℂ (c0Sum D), inferInstance⟩, scalarQuotientCharacter _⟩
      else ⟨⟨ℂ, inferInstance⟩, StarAlgHom.id ℂ ℂ⟩
    else ⟨⟨ℂ, inferInstance⟩, StarAlgHom.id ℂ ℂ⟩

-- @node: def:realization-algebras
/-- Given [ordinal sequences for the recursive stages](hyp:β), [their cofinal-choice
properties](hyp:hβ), and [an ordinal stage](hyp:α), the [realization algebra](goal) is
the unital C*-algebra underlying the pointed recursive realization at that stage. -/
noncomputable def realizationAlgebra (hβ : CofinalChoice β) (α : Ordinal.{1}) :
    BundledUnitalCStar := (pointedRealization β hβ α).1
    -- @realizes A_\alpha(recursive c₀-sum of two by two matrices, scalar unitized)
    -- @realizes \C(complex scalars at the zero stage)

/-- Given [ordinal sequences for the recursive stages](hyp:β), [their cofinal-choice
properties](hyp:hβ), and [an ordinal stage](hyp:α), the [distinguished character](goal)
is the character selected by the pointed recursive realization at that stage. -/
noncomputable def distinguishedCharacter (hβ : CofinalChoice β) (α : Ordinal.{1}) :
    (realizationAlgebra β hβ α).1 →⋆ₐ[ℂ] ℂ := (pointedRealization β hβ α).2

variable {β}

-- @node: characterRepresentation_exists
/-- Every character of a unital complex C*-algebra [has an irreducible Hilbert-space
representation and a linear isometry onto the complex numbers under which the represented
action is multiplication by the character value](goal). -/
lemma characterRepresentation_exists {A : Type} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) :
    ∃ π : HilbertRepresentation.{0, 0} A, ∃ U : π.H ≃ₗᵢ[ℂ] ℂ,
      ∀ (a : A) (x : π.H), U (π.ρ a x) = χ a * U x := by
  let ρ : A →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun a ↦ χ a • (1 : ℂ →L[ℂ] ℂ)
      map_zero' := by apply ContinuousLinearMap.ext; intro x; simp
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro x
        simp [add_mul]
      map_mul' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro x
        simp [mul_assoc, mul_left_comm]
      map_smul' := by intro c a; simp [smul_smul]
      map_star' := by intro a; rw [map_star, star_smul, star_one] }
  have hρ (a : A) (x : ℂ) : ρ a x = χ a * x := rfl
  have hnondegenerate :
      (Submodule.span ℂ (Set.range fun p : A × ℂ ↦ ρ p.1 p.2)).topologicalClosure = ⊤ := by
    have hspan : Submodule.span ℂ (Set.range fun p : A × ℂ ↦ ρ p.1 p.2) = ⊤ := by
      apply top_unique
      intro x _
      apply Submodule.subset_span
      exact ⟨(1, x), by simp [hρ]⟩
    rw [hspan]
    exact top_unique (Submodule.le_topologicalClosure _)
  have hirreducible : ∀ (W : Submodule ℂ ℂ), IsClosed (W : Set ℂ) →
      (∀ (a : A) (x : ℂ), x ∈ W → ρ a x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W _ _
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      obtain ⟨x, hxW, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      apply top_unique
      intro y _
      have hy := W.smul_mem (y / x) hxW
      simpa [smul_eq_mul, div_mul_cancel₀ _ hx] using hy
  let π : HilbertRepresentation.{0, 0} A :=
    { H := ℂ
      ρ := ρ
      nontrivial := inferInstance
      nondegenerate := hnondegenerate
      irreducible := hirreducible }
  exact ⟨π, LinearIsometryEquiv.refl ℂ ℂ, hρ⟩

/-- For [a character of a unital complex C*-algebra](hyp:χ), the [associated
representation](goal) is a chosen irreducible representation isometrically equivalent
to multiplication by that character on the complex numbers. -/
noncomputable def characterRepresentation {A : Type} [CStarAlgebra A]
    (χ : A →⋆ₐ[ℂ] ℂ) : HilbertRepresentation.{0, 0} A :=
  Classical.choose (characterRepresentation_exists χ)

-- @node: dimensionWeight_characterRepresentation
/-- The irreducible representation associated with any character of a unital complex
C*-algebra [has dimension weight one](goal). -/
lemma dimensionWeight_characterRepresentation {A : Type} [CStarAlgebra A]
    (χ : A →⋆ₐ[ℂ] ℂ) :
    dimensionWeight A (Quotient.mk _ (characterRepresentation χ)) = 1 := by
  obtain ⟨U, _⟩ := Classical.choose_spec (characterRepresentation_exists χ)
  change hilbertDimension (Classical.choose (characterRepresentation_exists χ)).H = 1
  rw [hilbertDimension_eq_of_equiv U.toLinearEquiv]
  simp [hilbertDimension, show FiniteDimensional ℂ ℂ from inferInstance]

/-- Given [cofinal-choice properties for the ordinal sequences](hyp:hβ) and [an ordinal
stage](hyp:α), the [distinguished spectrum point](goal) is the unitary equivalence class
of the representation associated with that stage's distinguished character. -/
noncomputable def distinguishedPoint (hβ : CofinalChoice β) (α : Ordinal.{1}) :
    Spectrum (realizationAlgebra β hβ α).1 :=
  Quotient.mk _ (characterRepresentation (distinguishedCharacter β hβ α))
  -- @realizes \infty_\alpha(unitary class of the scalar quotient character)

/-- For [a possibly nonunital complex C*-algebra](hyp:A), [approximate finite
dimensionality](goal) means that for every finite set and every positive norm tolerance
there is a star subalgebra that [is finite-dimensional](step:1) and [contains an
approximation to each element of the set within that tolerance](step:2). -/
def IsAF (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ F : Finset A, ∀ ε : ℝ, 0 < ε →
    ∃ B : NonUnitalStarSubalgebra ℂ A, FiniteDimensional ℂ B ∧
      ∀ a ∈ F, ∃ b : B, ‖a - (b : A)‖ < ε

/-- For [a possibly nonunital complex C*-algebra](hyp:A), [having a unit](goal) means
that there is an element whose multiplication [on the left fixes every element](step:1)
and [on the right fixes every element](step:2). -/
def HasUnit (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∃ e : A, ∀ a : A, e * a = a ∧ a * e = a

/-- For [a possibly nonunital complex C*-algebra](hyp:A), [scatteredness](goal) means
that every nonzero closed star subalgebra contains an element that [is nonzero](step:1),
[is a self-adjoint projection](step:2), and [compresses every element of that subalgebra
to a scalar multiple of itself](step:3).

This is the subalgebra/minimal-projection condition of Hida–Koszmider, Theorem 2.2(iii). -/
def IsScattered (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ B : NonUnitalStarSubalgebra ℂ A, IsClosed (B : Set A) → B ≠ ⊥ →
    ∃ p ∈ B, p ≠ 0 ∧ IsStarProjection p ∧
      ∀ x ∈ B, ∃ c : ℂ, p * x * p = c • p

-- @node: lem:scattered-spectral-criterion
/-- Given [ordinal sequences for the recursive stages](hyp:β) and [their cofinal-choice
properties](hyp:hβ), the [scatteredness criterion](goal) asserts that at every countable
stage the realization algebra is scattered if and only if every self-adjoint element
has countable real spectrum.

C. S. Hida and P. Koszmider (2020), Theorem 2.2(iii), (vii),
`hida_koszmider_2020`, DOI 10.4153/S0008414X19000142.
Specialized to the recursively constructed unital family, without asserting the criterion. -/
def HidaKoszmiderScatteredCriterion (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) : Sort 0 :=
  ∀ α < omegaOne, IsScattered (realizationAlgebra β hβ α).1 ↔
    ∀ h : (realizationAlgebra β hβ α).1,
      IsSelfAdjoint h → (spectrum ℝ h).Countable

-- @node: def:fell-ordinal-forms
/-- The [allowed ordinal forms for Fell ranks](goal) are ordinals equal to omega times
a countable ordinal plus one, or to omega times a positive countable limit ordinal. -/
def fellOrdinalForms : Set Ordinal.{1} :=
  {η | ∃ α < omegaOne, η = omegaMul α + 1} ∪
    {η | ∃ lam, 0 < lam ∧ lam < omegaOne ∧ Order.IsSuccLimit lam ∧ η = omegaMul lam}

-- @node: ass:sums-family
/-- For [a family of bundled complex C*-algebras](hyp:D), the [sum-family
condition](goal) requires [a countable index set](step:1) and [each component to be
preliminary and separable](step:2). -/
def SumsFamily {ι : Type} (D : ι → BundledCStar.{0}) : Prop :=
  Countable ι ∧ ∀ i, IsPreliminary (D i).1 ∧ Separability (D i).1
  -- @realizes A_i(countable family of separable preliminary algebras)

-- @node: ass:sums-last-stratum
/-- For [a possibly nonunital complex C*-algebra](hyp:A), [an ordinal stage](hyp:α),
and [a natural-number dimension bound](hyp:m), the [last-stratum condition](goal)
requires [Pedersen length equal to the successor of that stage](step:1) and [the bound
to be the greatest representation dimension attained on that stage's weight stratum](step:2). -/
def SumsLastStratum (A : Type) [NonUnitalCStarAlgebra A] (α : Ordinal.{1}) (m : ℕ) : Prop :=
  pedersenLength A = α + 1 ∧
    IsGreatest (dimensionWeight A '' weightStratum (dimensionWeight A) α) (m : ℕ∞)
    -- @realizes m(maximum representation dimension on the last stratum)

-- @node: ass:sums-matrix-size
/-- For [a natural-number matrix size](hyp:d), the [admissible-size condition](goal)
requires that the size be at least one. -/
def SumsMatrixSize (d : ℕ) : Prop := 1 ≤ d

-- @node: ass:unitization-spectrum-domain
/-- For [a sequence of bundled unital complex C*-algebras](hyp:D), the
[unitization-spectrum domain condition](goal) requires every component to be
[nontrivial](step:1) and [preliminary](step:2), with [compact](step:3) and
[Hausdorff](step:4) representation spectrum. -/
def UnitizationSpectrumDomain (D : ℕ → BundledUnitalCStar) : Prop :=
  ∀ n, Nontrivial (D n).1 ∧ IsPreliminary (D n).1 ∧
    CompactSpace (Spectrum (D n).1) ∧ T2Space (Spectrum (D n).1)
    -- @realizes X_n(compact Hausdorff spectrum of the nth component algebra)

-- @node: c0SumCoordinate
/-- For [a sequence of bundled unital complex C*-algebras](hyp:D) and [a coordinate
index](hyp:n), the [coordinate evaluation map](goal) takes a c₀ section to its value
in that component, preserving addition, multiplication, complex scaling, and adjoints. -/
noncomputable def c0SumCoordinate (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    c0Sum (fun n ↦ (D n).1) →⋆ₙₐ[ℂ] (D n).1 where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

-- @node: c0Sum_single_mem
/-- An element placed in one component of a sequence of unital complex C*-algebras,
with zero in every other component, [belongs to the c₀ sum](goal). -/
lemma c0Sum_single_mem (D : ℕ → BundledUnitalCStar) (n : ℕ) (a : (D n).1) :
    lp.single ∞ n a ∈ c0Sum (fun n ↦ (D n).1) := by
  change Tendsto (fun i ↦ ‖(lp.single ∞ n a : lp (fun n ↦ (D n).1) ∞) i‖)
    cofinite (𝓝 0)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_cofinite_ne n] with i hi
  rw [lp.single_apply_ne (E := fun n ↦ (D n).1) ∞ n a hi]
  simp only [norm_zero]

-- @node: c0SumCoordinate_surjective
/-- For every sequence of unital complex C*-algebras and every coordinate,
[evaluation from the c₀ sum onto that component is surjective](goal). -/
lemma c0SumCoordinate_surjective (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Function.Surjective (c0SumCoordinate D n) := by
  intro a
  refine ⟨⟨lp.single ∞ n a, c0Sum_single_mem D n a⟩, ?_⟩
  exact lp.single_apply_self (E := fun n ↦ (D n).1) ∞ n a

-- @node: unitizationCoordinate
/-- For [a sequence of bundled unital complex C*-algebras](hyp:D) and [a coordinate
index](hyp:n), the [unitized coordinate evaluation](goal) sends an element to its
scalar part times the component's unit plus its c₀ part at that coordinate. -/
noncomputable def unitizationCoordinate (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Unitization ℂ (c0Sum (fun n ↦ (D n).1)) →⋆ₐ[ℂ] (D n).1 :=
  Unitization.starLift (c0SumCoordinate D n)

-- @node: unitizationCoordinate_apply
/-- Evaluating an element of the scalar unitization at a coordinate [equals its scalar
part embedded in that component plus the corresponding coordinate of its c₀ part](goal). -/
lemma unitizationCoordinate_apply (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :
    unitizationCoordinate D n z = algebraMap ℂ (D n).1 z.fst + z.snd.1 n := rfl

-- @node: unitizationCoordinate_surjective
/-- For every sequence of unital complex C*-algebras and every coordinate,
[evaluation from the scalar unitization of the c₀ sum onto that component is surjective](goal). -/
lemma unitizationCoordinate_surjective (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    Function.Surjective (unitizationCoordinate D n) := by
  intro a
  obtain ⟨x, hx⟩ := c0SumCoordinate_surjective D n a
  refine ⟨Unitization.inr x, ?_⟩
  change x.1 n = a at hx
  simpa [unitizationCoordinate_apply] using hx

-- @node: unitizationCoordinate_eventually_isUnit
/-- If [each component algebra is nontrivial](hyp:hD) and [a unitized c₀ element has
nonzero scalar part](hyp:hz), then [its coordinate evaluations are invertible at all
but finitely many indices](goal). -/
lemma unitizationCoordinate_eventually_isUnit (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) (hz : z.fst ≠ 0) :
    ∀ᶠ n in cofinite, IsUnit (unitizationCoordinate D n z) := by
  have hx : Tendsto (fun n ↦ ‖z.snd.1 n‖) cofinite (𝓝 0) := z.snd.2
  have hsmall := (tendsto_order.mp hx).2 ‖z.fst‖ (norm_pos_iff.mpr hz)
  filter_upwards [hsmall] with n hn
  have : Nontrivial (D n).1 := hD n
  have hres : z.fst ∈ resolventSet ℂ (-z.snd.1 n) :=
    spectrum.mem_resolventSet_of_norm_lt (by simpa only [norm_neg] using hn)
  simpa only [spectrum.mem_resolventSet_iff, sub_neg_eq_add,
    unitizationCoordinate_apply] using hres

-- @node: unitizationCoordinate_finite_nonunits
/-- If [each component algebra is nontrivial](hyp:hD) and [a unitized c₀ element has
nonzero scalar part](hyp:hz), then [the set of indices where its coordinate evaluation
is not invertible is finite](goal). -/
lemma unitizationCoordinate_finite_nonunits (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Nontrivial (D n).1)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) (hz : z.fst ≠ 0) :
    {n | ¬ IsUnit (unitizationCoordinate D n z)}.Finite := by
  exact Filter.eventually_cofinite.mp (unitizationCoordinate_eventually_isUnit D hD z hz)

-- @node: onePoint_sigma_eventually_whole_components
/-- If [a set is a neighborhood of infinity in the one-point compactification of a
countable disjoint union of topological spaces](hyp:hV), then [it contains every point
of each component outside a finite set of component indices](goal). -/
lemma onePoint_sigma_eventually_whole_components
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    {V : Set (OnePoint (Σ n, Y n))} (hV : V ∈ 𝓝 OnePoint.infty) :
    ∀ᶠ n in cofinite, ∀ y : Y n, (↑(⟨n, y⟩ : Σ n, Y n) : OnePoint (Σ n, Y n)) ∈ V := by
  obtain ⟨K, ⟨_, hK⟩, hKV⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hV
  have hfst : Continuous (Sigma.fst : (Σ n, Y n) → ℕ) :=
    continuous_sigma fun _ ↦ continuous_const
  have hfinite : (Sigma.fst '' K).Finite :=
    isCompact_iff_finite.mp (hK.image hfst)
  filter_upwards [hfinite.compl_mem_cofinite] with n hn
  intro y
  apply hKV
  apply Or.inl
  refine ⟨⟨n, y⟩, ?_, rfl⟩
  intro hmem
  exact hn ⟨⟨n, y⟩, hmem, rfl⟩

-- @node: c0SumSingle
/-- For [a sequence of bundled unital complex C*-algebras](hyp:D), [a coordinate
index](hyp:n), and [an element of that component](hyp:a), the [single-coordinate
section](goal) places that element at the chosen coordinate and zero everywhere else. -/
noncomputable def c0SumSingle (D : ℕ → BundledUnitalCStar) (n : ℕ) (a : (D n).1) :
    c0Sum (fun n ↦ (D n).1) := ⟨lp.single ∞ n a, c0Sum_single_mem D n a⟩

-- @node: c0SumSingle_zero
/-- Placing zero at any single coordinate of a c₀ sum [gives the zero section](goal). -/
@[simp] lemma c0SumSingle_zero (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    c0SumSingle D n 0 = 0 := by
  apply Subtype.ext
  exact lp.single_zero ∞ n

-- @node: c0SumSingle_apply_self
/-- Evaluating a single-coordinate section at the coordinate where its element was
placed [returns that element](goal). -/
lemma c0SumSingle_apply_self (D : ℕ → BundledUnitalCStar) (n : ℕ) (a : (D n).1) :
    (c0SumSingle D n a).1 n = a := lp.single_apply_self (E := fun n ↦ (D n).1) ∞ n a

-- @node: c0SumSingle_apply_ne
/-- If [an evaluation coordinate differs from the coordinate where an element was
placed](hyp:hm), then [the single-coordinate section evaluates to zero there](goal). -/
lemma c0SumSingle_apply_ne (D : ℕ → BundledUnitalCStar) (n : ℕ) (a : (D n).1)
    {m : ℕ} (hm : m ≠ n) : (c0SumSingle D n a).1 m = 0 :=
  lp.single_apply_ne (E := fun n ↦ (D n).1) ∞ n a hm

-- @node: c0Sum_mul_single_one
/-- Multiplying a c₀ section on the right by a section containing the unit at one
coordinate and zero elsewhere [gives the single-coordinate section containing the
original section's value at that coordinate](goal). -/
lemma c0Sum_mul_single_one (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (x : c0Sum (fun n ↦ (D n).1)) :
    x * c0SumSingle D n 1 = c0SumSingle D n (x.1 n) := by
  apply Subtype.ext
  apply lp.ext
  funext m
  by_cases hm : m = n
  · subst m
    simp [c0SumSingle, lp.infty_coeFn_mul]
  · simp [c0SumSingle, lp.infty_coeFn_mul, Pi.single_eq_of_ne hm]

-- @node: c0Sum_single_one_mul
/-- Multiplying a c₀ section on the left by a section containing the unit at one
coordinate and zero elsewhere [gives the single-coordinate section containing the
original section's value at that coordinate](goal). -/
lemma c0Sum_single_one_mul (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (x : c0Sum (fun n ↦ (D n).1)) :
    c0SumSingle D n 1 * x = c0SumSingle D n (x.1 n) := by
  apply Subtype.ext
  apply lp.ext
  funext m
  by_cases hm : m = n
  · subst m
    simp [c0SumSingle, lp.infty_coeFn_mul]
  · simp [c0SumSingle, lp.infty_coeFn_mul, Pi.single_eq_of_ne hm]

-- @node: representation_central_idempotent_zero_or_one
/-- If [an element is idempotent](hyp:hp) and [commutes with every element of the
algebra](hyp:hc), then [its operator in an irreducible Hilbert-space representation
is either zero or the identity](goal). -/
lemma representation_central_idempotent_zero_or_one
    {A : Type*} [NonUnitalCStarAlgebra A] (π : HilbertRepresentation A)
    {p : A} (hp : p * p = p) (hc : ∀ a : A, a * p = p * a) :
    π.ρ p = 0 ∨ π.ρ p = 1 := by
  let T := π.ρ p
  let W := (T - 1).ker
  have hW (x : π.H) : x ∈ W ↔ T x = x := by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hInv (a : A) (x : π.H) (hx : x ∈ W) : π.ρ a x ∈ W := by
    apply (hW _).mpr
    have hcomm : T * π.ρ a = π.ρ a * T := by
      change π.ρ p * π.ρ a = π.ρ a * π.ρ p
      rw [← map_mul, ← map_mul, hc]
    calc
      T (π.ρ a x) = π.ρ a (T x) := congrArg (fun f : π.H →L[ℂ] π.H ↦ f x) hcomm
      _ = π.ρ a x := by rw [(hW x).mp hx]
  rcases π.irreducible W (T - 1).isClosed_ker hInv with hbot | htop
  · left
    ext x
    have hx : T x ∈ W := by
      apply (hW _).mpr
      change (π.ρ p * π.ρ p) x = π.ρ p x
      rw [← map_mul, hp]
    simpa [hbot] using hx
  · right
    ext x
    exact (hW x).mp (htop ▸ Submodule.mem_top)

-- @node: unitization_summand_unit_mul
/-- Multiplying an element of the scalar unitization of a c₀ sum on the right by the
embedded unit of one summand [gives the embedded single-coordinate section containing
the element's unitized evaluation at that coordinate](goal). -/
lemma unitization_summand_unit_mul (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :
    z * Unitization.inr (c0SumSingle D n 1) =
      Unitization.inr (c0SumSingle D n (unitizationCoordinate D n z)) := by
  apply Unitization.ext
  · simp
  · change z.fst • c0SumSingle D n 1 + (0 : ℂ) • z.snd +
        z.snd * c0SumSingle D n 1 = c0SumSingle D n (unitizationCoordinate D n z)
    rw [zero_smul, add_zero, c0Sum_mul_single_one]
    apply Subtype.ext
    change z.fst • lp.single ∞ n 1 + lp.single ∞ n (z.snd.1 n) =
      lp.single (E := fun n ↦ (D n).1) ∞ n (unitizationCoordinate D n z)
    rw [unitizationCoordinate_apply, Algebra.algebraMap_eq_smul_one,
      lp.single_add, lp.single_smul]

-- @node: unitization_summand_unit_commute
/-- In the scalar unitization of a c₀ sum, [the embedded unit of any one component
commutes with every element](goal). -/
lemma unitization_summand_unit_commute (D : ℕ → BundledUnitalCStar) (n : ℕ)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :
    z * Unitization.inr (c0SumSingle D n 1) =
      Unitization.inr (c0SumSingle D n 1) * z := by
  apply Unitization.ext
  · simp [mul_comm]
  · simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr,
      zero_smul, add_zero, zero_add, c0Sum_mul_single_one, c0Sum_single_one_mul]

-- @node: unitization_summand_unit_idempotent
/-- In the scalar unitization of a c₀ sum, [multiplying the embedded unit of one
component by itself gives that same embedded unit](goal). -/
lemma unitization_summand_unit_idempotent (D : ℕ → BundledUnitalCStar) (n : ℕ) :
    (Unitization.inr (c0SumSingle D n 1) :
      Unitization ℂ (c0Sum (fun n ↦ (D n).1))) * Unitization.inr (c0SumSingle D n 1) =
        Unitization.inr (c0SumSingle D n 1) := by
  rw [← Unitization.inr_mul ℂ, c0Sum_mul_single_one, c0SumSingle_apply_self]

-- @node: unitization_summand_unit_zero_or_one
/-- In any irreducible Hilbert-space representation of the scalar unitization of a
c₀ sum, [the embedded unit of each component acts either as the zero operator or as
the identity operator](goal). -/
lemma unitization_summand_unit_zero_or_one (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ) :
    π.ρ (Unitization.inr (c0SumSingle D n 1)) = 0 ∨
      π.ρ (Unitization.inr (c0SumSingle D n 1)) = 1 :=
  representation_central_idempotent_zero_or_one π
    (unitization_summand_unit_idempotent D n) (unitization_summand_unit_commute D n)

-- @node: unitization_representation_factors_coordinate
/-- If [the embedded unit of a chosen component acts nontrivially in an irreducible
Hilbert-space representation](hyp:hn), then [every element of the unitized c₀ sum
acts by the same operator as its coordinate evaluation placed in that component
and embedded back into the unitization](goal). -/
lemma unitization_representation_factors_coordinate (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) (n : ℕ)
    (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0)
    (z : Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :
    π.ρ z = π.ρ (Unitization.inr (c0SumSingle D n (unitizationCoordinate D n z))) := by
  have hp := (unitization_summand_unit_zero_or_one D π n).resolve_left hn
  have hmap := congrArg π.ρ (unitization_summand_unit_mul D n z)
  simpa only [map_mul, hp, mul_one] using hmap

-- @node: c0Sum_finite_single_approximation
/-- For [any positive error tolerance](hyp:hε), [every c₀ section has a finite set of
coordinates such that retaining its values there and setting all other coordinates
to zero gives a uniform-norm error smaller than that tolerance](goal). -/
lemma c0Sum_finite_single_approximation (D : ℕ → BundledUnitalCStar)
    (x : c0Sum (fun n ↦ (D n).1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, ‖x - ∑ n ∈ s, c0SumSingle D n (x.1 n)‖ < ε := by
  classical
  have hsmall : ∀ᶠ n in cofinite, ‖x.1 n‖ < ε / 2 :=
    (tendsto_order.mp x.2).2 _ (half_pos hε)
  have hfin : {n | ¬ ‖x.1 n‖ < ε / 2}.Finite := eventually_cofinite.mp hsmall
  let s := hfin.toFinset
  refine ⟨s, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change ‖x.1 - (∑ n ∈ s, c0SumSingle D n (x.1 n)).1‖ ≤ ε / 2
  have hcoe : (∑ n ∈ s, c0SumSingle D n (x.1 n)).1 =
      ∑ n ∈ s, lp.single ∞ n (x.1 n) := by
    exact map_sum (c0Sum (fun n ↦ (D n).1)).subtype _ _
  rw [hcoe]
  apply lp.norm_le_of_forall_le (half_pos hε).le
  intro i
  change ‖x.1 i - (∑ n ∈ s, lp.single ∞ n (x.1 n)) i‖ ≤ ε / 2
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]
  by_cases hi : i ∈ s
  · simp [hi, (half_pos hε).le]
  · have hn : ‖x.1 i‖ < ε / 2 := by
      by_contra hnot
      exact hi (by simpa [s] using hnot)
    simpa [hi] using hn.le

-- @node: unitization_representation_kills_ideal_of_kills_summand_units
/-- If [an irreducible Hilbert-space representation sends the embedded unit of every
component to zero](hyp:hπ), then [it sends every element of the embedded c₀ ideal to
the zero operator](goal). -/
lemma unitization_representation_kills_ideal_of_kills_summand_units
    (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))
    (hπ : ∀ n, π.ρ (Unitization.inr (c0SumSingle D n 1)) = 0)
    (x : c0Sum (fun n ↦ (D n).1)) : π.ρ (Unitization.inr x) = 0 := by
  have hs (n : ℕ) (a : (D n).1) :
      π.ρ (Unitization.inr (c0SumSingle D n a)) = 0 := by
    have hprod : c0SumSingle D n a * c0SumSingle D n 1 = c0SumSingle D n a := by
      rw [c0Sum_mul_single_one, c0SumSingle_apply_self]
    have heq := congrArg (fun y : c0Sum (fun n ↦ (D n).1) ↦
      π.ρ (Unitization.inr y)) hprod
    simpa only [Unitization.inr_mul, map_mul, hπ n, mul_zero] using heq.symm
  let f : c0Sum (fun n ↦ (D n).1) →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
    π.ρ.comp (Unitization.inrNonUnitalStarAlgHom ℂ _)
  have hcont : Continuous f := map_continuous f
  have hclosed : IsClosed {y | f y = 0} := isClosed_singleton.preimage hcont
  have hx : x ∈ closure {y | f y = 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hsε⟩ := c0Sum_finite_single_approximation D x hε
    refine ⟨∑ n ∈ s, c0SumSingle D n (x.1 n), ?_, ?_⟩
    · change f (∑ n ∈ s, c0SumSingle D n (x.1 n)) = 0
      simp only [map_sum, show ∀ n, f (c0SumSingle D n (x.1 n)) = 0 from
        fun n ↦ hs n (x.1 n), Finset.sum_const_zero]
    · simpa only [dist_eq_norm, norm_sub_rev] using hsε
  rw [hclosed.closure_eq] at hx
  exact hx

-- @node: unitization_representation_unique_summand
/-- If [the embedded unit of a first component acts nontrivially](hyp:hn) and
[the embedded unit of a second component also acts nontrivially](hyp:hm) in an
irreducible Hilbert-space representation of the unitized c₀ sum, then [the two
component indices are equal](goal). -/
lemma unitization_representation_unique_summand (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation (Unitization ℂ (c0Sum (fun n ↦ (D n).1))))
    {n m : ℕ} (hn : π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0)
    (hm : π.ρ (Unitization.inr (c0SumSingle D m 1)) ≠ 0) : n = m := by
  by_contra hnm
  apply hm
  have hcoord : unitizationCoordinate D n (Unitization.inr (c0SumSingle D m 1)) = 0 := by
    simpa only [unitizationCoordinate_apply, Unitization.fst_inr, Unitization.snd_inr,
      map_zero, zero_add] using c0SumSingle_apply_ne D m 1 hnm
  rw [unitization_representation_factors_coordinate D π n hn, hcoord]
  simp only [c0SumSingle_zero, Unitization.inr_zero, map_zero]

-- @node: unitization_representation_ideal_or_unique_summand
/-- Every irreducible Hilbert-space representation of the unitized c₀ sum [either
sends every element of the embedded c₀ ideal to zero or has exactly one component
whose embedded unit acts nontrivially](goal). -/
lemma unitization_representation_ideal_or_unique_summand (D : ℕ → BundledUnitalCStar)
    (π : HilbertRepresentation (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) :
    (∀ x : c0Sum (fun n ↦ (D n).1), π.ρ (Unitization.inr x) = 0) ∨
      ∃! n, π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0 := by
  classical
  by_cases h : ∃ n, π.ρ (Unitization.inr (c0SumSingle D n 1)) ≠ 0
  · obtain ⟨n, hn⟩ := h
    exact Or.inr ⟨n, hn, fun m hm ↦ unitization_representation_unique_summand D π hm hn⟩
  · left
    apply unitization_representation_kills_ideal_of_kills_summand_units D π
    simpa only [not_exists, not_not] using h

end Papers.LiminaryCharacterization20261113

