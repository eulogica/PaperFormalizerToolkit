module

public import Papers.LiminaryCharacterization20261113.Helpers.ScalarC0Representations
public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCellAlgebras
public import Papers.LiminaryCharacterization20261113.Helpers.RankOneCornerVectorwiseScratch

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set
open scoped CStarAlgebra ComplexStarModule ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[scalar-corner essential space](goal) is the closed linear span of the ranges of all
represented scalar functions embedded in the zeroth diagonal matrix entry. -/
noncomputable def scalarCornerEssentialSpace
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) : Submodule ℂ π.H :=
  Helpers.hereditaryEssentialSpace (scalarCornerEmbedding (X := X)) π

/-- [The scalar-corner essential space is closed](goal) in the representation's Hilbert space. -/
lemma scalarCornerEssentialSpace_closed [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    IsClosed (scalarCornerEssentialSpace π : Set π.H) :=
  Submodule.isClosed_topologicalClosure _

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), its scalar-corner essential
space has [a complete metric](goal): every Cauchy sequence in this space converges in it. -/
noncomputable instance scalarCornerEssentialSpace_completeSpace [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    CompleteSpace (scalarCornerEssentialSpace π) :=
  (scalarCornerEssentialSpace_closed π).completeSpace_coe

/-- [Every vector in the range of the represented scalar function embedded in the zeroth
diagonal entry belongs to the scalar-corner essential space](goal). -/
lemma scalarCorner_action_range_le_essentialSpace [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) :
    LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap ≤
      scalarCornerEssentialSpace π := by
  intro z hz
  rcases hz with ⟨y, rfl⟩
  change π.ρ (scalarCornerEmbedding f) y ∈
    (⨆ g : ScalarFunctions X,
      LinearMap.range (π.ρ (scalarCornerEmbedding g)).toLinearMap).topologicalClosure
  apply Submodule.le_topologicalClosure _
  have hiSup : LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap ≤
      ⨆ g : ScalarFunctions X,
        LinearMap.range (π.ρ (scalarCornerEmbedding g)).toLinearMap :=
    le_iSup_of_le f le_rfl
  exact hiSup ⟨y, rfl⟩

/-- [The scalar-corner essential space contains a nonzero vector](goal). -/
lemma scalarCornerEssentialSpace_ne_bot [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    scalarCornerEssentialSpace π ≠ ⊥ := by
  intro hE
  have hzero : ∀ f : ScalarFunctions X,
      π.ρ (scalarCornerEmbedding f) = 0 := by
    intro f
    have hrange :
        LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap ≤ ⊥ :=
      (scalarCorner_action_range_le_essentialSpace π f).trans (le_of_eq hE)
    ext y
    have hy : π.ρ (scalarCornerEmbedding f) y ∈
        LinearMap.range (π.ρ (scalarCornerEmbedding f)).toLinearMap :=
      ⟨y, rfl⟩
    have hy0 : π.ρ (scalarCornerEmbedding f) y ∈ (⊥ : Submodule ℂ π.H) :=
      hrange hy
    simpa using hy0
  have hrange : Set.range (scalarCornerEmbedding (X := X)) ⊆ π.kernelIdeal := by
    rintro _ ⟨f, rfl⟩
    rw [π.coe_kernelIdeal]
    change π.ρ (scalarCornerEmbedding f) = 0
    exact hzero f
  have hJclosed : IsClosed (π.kernelIdeal : Set (CompactOperatorFields X)) := by
    rw [π.coe_kernelIdeal]
    exact π.kernel_isClosed
  have htop : π.kernelIdeal = ⊤ :=
    scalarCornerEmbedding_full (X := X) π.kernelIdeal hJclosed hrange
  obtain ⟨a, ha⟩ := π.exists_nonzero_action
  have haKer : a ∈ π.kernel := by
    rw [← π.coe_kernelIdeal, htop]
    exact Set.mem_univ a
  change π.ρ a = 0 at haKer
  exact ha haKer

/-- [Applying two represented scalar-corner functions successively to any vector gives a
vector in the scalar-corner essential space](goal). -/
lemma scalarCorner_generator_action_mem [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f g : ScalarFunctions X) (v : π.H) :
    π.ρ (scalarCornerEmbedding f) (π.ρ (scalarCornerEmbedding g) v) ∈
      scalarCornerEssentialSpace π := by
  have hmul : π.ρ (scalarCornerEmbedding f) (π.ρ (scalarCornerEmbedding g) v) =
      π.ρ (scalarCornerEmbedding (f * g)) v := by
    simp only [map_mul, mul_apply_eq_comp]
  rw [hmul]
  exact scalarCorner_action_range_le_essentialSpace π (f * g) ⟨v, rfl⟩

/-- [The represented scalar-corner function sends the linear span of all scalar-corner
action ranges into the scalar-corner essential space](goal). -/
lemma scalarCorner_iSup_action_mem [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) :
    (⨆ g : ScalarFunctions X,
      LinearMap.range (π.ρ (scalarCornerEmbedding g)).toLinearMap) ≤
        (scalarCornerEssentialSpace π).comap
          (π.ρ (scalarCornerEmbedding f)).toLinearMap := by
  apply iSup_le
  intro g
  rintro z ⟨v, rfl⟩
  exact scalarCorner_generator_action_mem π f g v

/-- If [a vector belongs to the scalar-corner essential space](hyp:hy), then
[applying the represented scalar-corner function keeps it in that space](goal). -/
lemma scalarCornerEssentialSpace_action_mem [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) (y : π.H)
    (hy : y ∈ scalarCornerEssentialSpace π) :
    π.ρ (scalarCornerEmbedding f) y ∈ scalarCornerEssentialSpace π := by
  let R : Submodule ℂ π.H := ⨆ g : ScalarFunctions X,
    LinearMap.range (π.ρ (scalarCornerEmbedding g)).toLinearMap
  let T : π.H →L[ℂ] π.H := π.ρ (scalarCornerEmbedding f)
  have hspan : R ≤ (scalarCornerEssentialSpace π).comap T.toLinearMap :=
    scalarCorner_iSup_action_mem π f
  have hclosed : IsClosed ((scalarCornerEssentialSpace π).comap T.toLinearMap : Set π.H) :=
    (scalarCornerEssentialSpace_closed π).preimage T.continuous
  have hclosure := Submodule.topologicalClosure_minimal R hspan hclosed
  exact hclosure hy

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[restricted scalar-corner operator assignment](goal) sends each scalar function to its
represented zeroth diagonal entry acting on the scalar-corner essential space. -/
noncomputable def scalarCornerRestrictedOperator [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ScalarFunctions X → (scalarCornerEssentialSpace π →L[ℂ] scalarCornerEssentialSpace π) :=
  fun f ↦ (π.ρ (scalarCornerEmbedding f)).restrict
    (fun y hy ↦ scalarCornerEssentialSpace_action_mem π f y hy)

/-- [The restricted scalar-corner operator of the zero function is the zero operator](goal). -/
lemma scalarCornerRestrictedOperator_map_zero [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    scalarCornerRestrictedOperator π 0 = 0 := by
  ext y
  change π.ρ (scalarCornerEmbedding 0) y.1 = 0
  simp

/-- [The restricted operator of a sum of scalar functions is the sum of their restricted
operators](goal). -/
lemma scalarCornerRestrictedOperator_map_add [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f g : ScalarFunctions X) :
    scalarCornerRestrictedOperator π (f + g) =
      scalarCornerRestrictedOperator π f + scalarCornerRestrictedOperator π g := by
  ext y
  change π.ρ (scalarCornerEmbedding (f + g)) y.1 =
    π.ρ (scalarCornerEmbedding f) y.1 + π.ρ (scalarCornerEmbedding g) y.1
  simp

/-- [The restricted operator of a product of scalar functions is the composition of their
restricted operators, with the second acting first](goal). -/
lemma scalarCornerRestrictedOperator_map_mul [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f g : ScalarFunctions X) :
    scalarCornerRestrictedOperator π (f * g) =
      scalarCornerRestrictedOperator π f * scalarCornerRestrictedOperator π g := by
  ext y
  change π.ρ (scalarCornerEmbedding (f * g)) y.1 =
    π.ρ (scalarCornerEmbedding f) (π.ρ (scalarCornerEmbedding g) y.1)
  simp only [map_mul, mul_apply_eq_comp]

/-- [Multiplying a scalar function by a complex number multiplies its restricted operator
by the same number](goal). -/
lemma scalarCornerRestrictedOperator_map_smul [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (c : ℂ) (f : ScalarFunctions X) :
    scalarCornerRestrictedOperator π (c • f) =
      c • scalarCornerRestrictedOperator π f := by
  ext y
  change π.ρ (scalarCornerEmbedding (c • f)) y.1 =
    c • π.ρ (scalarCornerEmbedding f) y.1
  simp

set_option maxHeartbeats 1000000 in
/-- [The restricted operator of the complex conjugate of a scalar function is the adjoint
of that function's restricted operator](goal). -/
lemma scalarCornerRestrictedOperator_map_star [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (f : ScalarFunctions X) :
    scalarCornerRestrictedOperator π (star f) =
      star (scalarCornerRestrictedOperator π f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro y z
  change inner ℂ (π.ρ (scalarCornerEmbedding (star f)) y.1) z.1 =
    inner ℂ y.1 (π.ρ (scalarCornerEmbedding f) z.1)
  have hρ₁ : π.ρ (scalarCornerEmbedding (star f)) =
      π.ρ (star (scalarCornerEmbedding f)) :=
    congrArg π.ρ (map_star (scalarCornerEmbedding) f)
  have hρ₂ : π.ρ (star (scalarCornerEmbedding f)) =
      star (π.ρ (scalarCornerEmbedding f)) := map_star (π.ρ) _
  have h₁ : inner ℂ (π.ρ (scalarCornerEmbedding (star f)) y.1) z.1 =
      inner ℂ (π.ρ (star (scalarCornerEmbedding f)) y.1) z.1 :=
    congrArg (fun T : π.H →L[ℂ] π.H ↦ inner ℂ (T y.1) z.1) hρ₁
  have h₂ : inner ℂ (π.ρ (star (scalarCornerEmbedding f)) y.1) z.1 =
      inner ℂ (star (π.ρ (scalarCornerEmbedding f)) y.1) z.1 :=
    congrArg (fun T : π.H →L[ℂ] π.H ↦ inner ℂ (T y.1) z.1) hρ₂
  have h₃ : inner ℂ (star (π.ρ (scalarCornerEmbedding f)) y.1) z.1 =
      inner ℂ y.1 (π.ρ (scalarCornerEmbedding f) z.1) := by
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  exact h₁.trans (h₂.trans h₃)

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[restricted scalar-corner action](goal) uses [the restricted operators](step:1), preserving
[zero](step:2), [addition](step:3), [multiplication](step:4),
[complex scalar multiplication](step:5), and [adjoints](step:6). -/
noncomputable def scalarCornerRestrictedAction [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ScalarFunctions X →⋆ₙₐ[ℂ]
      (scalarCornerEssentialSpace π →L[ℂ] scalarCornerEssentialSpace π) where
  toFun := scalarCornerRestrictedOperator π
  map_zero' := scalarCornerRestrictedOperator_map_zero π
  map_add' := scalarCornerRestrictedOperator_map_add π
  map_mul' := scalarCornerRestrictedOperator_map_mul π
  map_smul' := scalarCornerRestrictedOperator_map_smul π
  map_star' := scalarCornerRestrictedOperator_map_star π

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[restricted representation span](goal) is the complex linear span of all vectors obtained
by applying restricted scalar-corner operators to vectors of the essential space. -/
noncomputable def scalarCornerRestrictedRepresentationSpan [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    Submodule ℂ (scalarCornerEssentialSpace π) :=
  Submodule.span ℂ (Set.range fun p : ScalarFunctions X ×
    scalarCornerEssentialSpace π ↦ scalarCornerRestrictedAction π p.1 p.2)

/-- [The span of all vectors produced by the restricted scalar-corner action is dense in
the scalar-corner essential space](goal). -/
lemma scalarCornerRestrictedAction_nondegenerate [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    (scalarCornerRestrictedRepresentationSpan π).topologicalClosure = ⊤ := by
  apply top_unique
  intro y _
  change y ∈ closure (scalarCornerRestrictedRepresentationSpan π :
    Set (scalarCornerEssentialSpace π))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hyclosure :
      y.1 ∈ closure (scalarCornerFixedCutoffsSubmodule π : Set π.H) :=
    scalarCornerEssentialSpace_le_closure_fixedCutoffs π y.2
  obtain ⟨z, hzfixed, hclose⟩ := Metric.mem_closure_iff.mp hyclosure ε hε
  rcases hzfixed with ⟨χ, hχ, hχnorm, hfix⟩
  have hzE : z ∈ scalarCornerEssentialSpace π := by
    rw [← hfix]
    exact scalarCorner_action_range_le_essentialSpace π χ ⟨z, rfl⟩
  let ze : scalarCornerEssentialSpace π := ⟨z, hzE⟩
  have hfixE : scalarCornerRestrictedAction π χ ze = ze := by
    apply Subtype.ext
    change π.ρ (scalarCornerEmbedding χ) z = z
    simpa only [scalarCornerHilbertAction_apply] using hfix
  have hmem : ze ∈ scalarCornerRestrictedRepresentationSpan π := by
    rw [← hfixE]
    exact Submodule.subset_span ⟨(χ, ze), rfl⟩
  refine ⟨ze, hmem, ?_⟩
  simpa [dist_eq_norm] using hclose

set_option maxHeartbeats 1000000 in
/-- If [a linear subspace of the scalar-corner essential space is closed](hyp:hW) and
[is preserved by every restricted scalar-corner operator](hyp:hWinv), then
[it is either the zero subspace or the entire essential space](goal). -/
lemma scalarCornerRestrictedAction_irreducible [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (W : Submodule ℂ (scalarCornerEssentialSpace π))
    (hW : IsClosed (W : Set (scalarCornerEssentialSpace π)))
    (hWinv : ∀ f : ScalarFunctions X, ∀ y ∈ W,
      scalarCornerRestrictedAction π f y ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let E := scalarCornerEssentialSpace π
  let W' : Submodule ℂ π.H := W.map E.subtype
  have hW'closed : IsClosed (W' : Set π.H) :=
    (E.isClosedEmbedding_subtype (scalarCornerEssentialSpace_closed π)).isClosedMap _ hW
  have hW'le : W' ≤ E := by
    rintro z ⟨y, hy, rfl⟩
    exact y.2
  have hW'inv : ∀ f : ScalarFunctions X, ∀ z ∈ W',
      π.ρ (scalarCornerEmbedding f) z ∈ W' := by
    intro f z hz
    rcases hz with ⟨y, hy, rfl⟩
    refine ⟨scalarCornerRestrictedAction π f y, hWinv f y hy, ?_⟩
    rfl
  rcases scalarCornerEssentialSpace_invariant_irreducible_from_c0_cutoffs
      π W' hW'closed hW'le hW'inv with hbot | htop
  · have hWbot : W = ⊥ := by
      apply bot_unique
      intro y hy
      have hmem : y.1 ∈ W' := ⟨y, hy, rfl⟩
      rw [hbot] at hmem
      apply Subtype.ext
      simpa using hmem
    exact Or.inl hWbot
  · right
    apply top_unique
    intro y _
    have hmem : E.subtype y ∈ W' := by
      rw [htop]
      exact y.2
    rcases hmem with ⟨z, hz, hzy⟩
    have hzy' : z = y := Subtype.ext hzy
    exact hzy' ▸ hz

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), its
[scalar-corner Hilbert representation](goal) has [the essential space as its Hilbert
space](step:1), [the restricted scalar-corner action](step:2), [a nonzero underlying
space](step:3), [a dense action span](step:4), and [no proper nonzero closed invariant
subspace](step:5). -/
noncomputable def scalarCornerRestrictedHilbertRepresentation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    Helpers.HilbertRepresentation (ScalarFunctions X) where
  H := scalarCornerEssentialSpace π
  ρ := scalarCornerRestrictedAction π
  nontrivial := (Submodule.nontrivial_iff_ne_bot).2
    (scalarCornerEssentialSpace_ne_bot π)
  nondegenerate := scalarCornerRestrictedAction_nondegenerate π
  irreducible := scalarCornerRestrictedAction_irreducible π

/-- [There is a base point at which every scalar function acts on the scalar-corner
essential space by multiplication by its value at that point](goal). -/
theorem scalarCornerRestrictedRepresentation_evaluation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ∃ x : X, ∀ f : ScalarFunctions X,
      ∀ y : (scalarCornerRestrictedHilbertRepresentation π).H,
        (scalarCornerRestrictedHilbertRepresentation π).ρ f y = f x • y := by
  exact scalarC0_irreducible_representation_evaluation
    (scalarCornerRestrictedHilbertRepresentation π)

set_option maxHeartbeats 1000000 in
/-- [The scalar-corner essential space has a nonzero vector whose complex linear span is
the entire space](goal). -/
theorem scalarCornerEssentialSpace_one_dimensional [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ∃ ξ : scalarCornerEssentialSpace π, ξ ≠ 0 ∧
      (Submodule.span ℂ ({ξ} : Set (scalarCornerEssentialSpace π)) = ⊤) := by
  obtain ⟨x, hEval⟩ := scalarCornerRestrictedRepresentation_evaluation π
  let E := scalarCornerEssentialSpace π
  letI : Nontrivial E :=
    (Submodule.nontrivial_iff_ne_bot).2 (scalarCornerEssentialSpace_ne_bot π)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  let W : Submodule ℂ E := Submodule.span ℂ ({ξ} : Set E)
  have hWclosed : IsClosed (W : Set E) := by
    exact W.closed_of_finiteDimensional
  have hEvalAction : ∀ f : ScalarFunctions X, ∀ y : E,
      scalarCornerRestrictedAction π f y = f x • y := by
    intro f y
    exact hEval f y
  have hWinv : ∀ f : ScalarFunctions X, ∀ y ∈ W,
      scalarCornerRestrictedAction π f y ∈ W := by
    intro f y hy
    rw [hEvalAction f y]
    exact W.smul_mem (f x) hy
  rcases (scalarCornerRestrictedHilbertRepresentation π).irreducible
      W hWclosed hWinv with hbot | htop
  · have hξW : ξ ∈ W := by
      exact Submodule.subset_span (by simp)
    have hξbot : ξ ∈ (⊥ : Submodule ℂ E) := by
      exact hbot ▸ hξW
    change ξ = 0 at hξbot
    exact (hξ hξbot).elim
  · exact ⟨ξ, hξ, htop⟩


set_option maxHeartbeats 1000000 in
/-- [Applying the represented second field and then the represented first field to a
vector equals applying the represented product of the two fields](goal). -/
lemma compactOperatorFieldRepresentation_mul_apply {X : Type} [TopologicalSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (a b : CompactOperatorFields X) (ξ : π.H) :
    π.ρ a (π.ρ b ξ) = π.ρ (a * b) ξ := by
  calc
    π.ρ a (π.ρ b ξ) = (π.ρ a * π.ρ b) ξ := by
      rw [← mul_apply_eq_comp]
    _ = π.ρ (a * b) ξ := by rw [← map_mul]

set_option maxHeartbeats 1000000 in
/-- Suppose [every scalar-corner function acts on the essential space by its value at the
base point](hyp:hEval) and [the initial vector lies in that space](hyp:hy).
[Applying the field with function f in row k, column l to the vector generated with χ in
row j, column zero gives f's value at the base point times the row-k generated vector
when l equals j, and gives zero otherwise](goal). -/
theorem matrixEntryField_action_on_corner_vector [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ f : ScalarFunctions X)
    (k l j : ℕ) (y : π.H) (hy : y ∈ scalarCornerEssentialSpace π) :
    π.ρ (matrixEntryField f k l)
        (π.ρ (matrixEntryField χ j 0) y) =
      if l = j then f x • π.ρ (matrixEntryField χ k 0) y else 0 := by
  by_cases hlj : l = j
  · subst j
    simp only [if_pos rfl]
    have hprod : matrixEntryField f k l * matrixEntryField χ l 0 =
        matrixEntryField (f * χ) k 0 := by
      rw [matrixEntryField_mul]
      simp
    have hfac : matrixEntryField χ k 0 * matrixEntryField f 0 0 =
        matrixEntryField (f * χ) k 0 := by
      rw [matrixEntryField_mul]
      simpa [mul_comm]
    calc
      π.ρ (matrixEntryField f k l)
          (π.ρ (matrixEntryField χ l 0) y) =
        π.ρ (matrixEntryField f k l * matrixEntryField χ l 0) y :=
          compactOperatorFieldRepresentation_mul_apply π _ _ _
      _ = π.ρ (matrixEntryField (f * χ) k 0) y :=
        congrArg (fun a : CompactOperatorFields X => π.ρ a y) hprod
      _ = π.ρ (matrixEntryField χ k 0 * matrixEntryField f 0 0) y :=
        congrArg (fun a : CompactOperatorFields X => π.ρ a y) hfac.symm
      _ = π.ρ (matrixEntryField χ k 0)
          (π.ρ (matrixEntryField f 0 0) y) :=
            (compactOperatorFieldRepresentation_mul_apply π _ _ _).symm
      _ = π.ρ (matrixEntryField χ k 0) (f x • y) :=
        congrArg (π.ρ (matrixEntryField χ k 0)) (hEval f y hy)
      _ = f x • π.ρ (matrixEntryField χ k 0) y := by
        exact map_smul (π.ρ (matrixEntryField χ k 0)) (f x) y
  · have hprod : matrixEntryField f k l * matrixEntryField χ j 0 = 0 := by
      rw [matrixEntryField_mul]
      simp [hlj]
    simp only [if_neg hlj]
    calc
      π.ρ (matrixEntryField f k l)
          (π.ρ (matrixEntryField χ j 0) y) =
        π.ρ (matrixEntryField f k l * matrixEntryField χ j 0) y :=
          compactOperatorFieldRepresentation_mul_apply π _ _ _
      _ = 0 := by
        calc
          π.ρ (matrixEntryField f k l * matrixEntryField χ j 0) y =
              π.ρ (0 : CompactOperatorFields X) y :=
            congrArg (fun a : CompactOperatorFields X => π.ρ a y) hprod
          _ = 0 := by simp

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[scalar-corner generated vectors](goal) are all vectors obtained from an essential-space
vector by applying a represented field with a scalar function in some row of column zero. -/
def scalarCornerGeneratedVectors [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) : Set π.H :=
  {v | ∃ (i : ℕ) (χ : ScalarFunctions X)
      (z : scalarCornerEssentialSpace π),
      v = π.ρ (matrixEntryField χ i 0) z.1}

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), the
[scalar-corner generated subspace](goal) is the closed complex linear span of the vectors
obtained by applying represented column-zero matrix-entry fields to essential-space vectors. -/
noncomputable def scalarCornerGeneratedSubmodule [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) : Submodule ℂ π.H :=
  (Submodule.span ℂ (scalarCornerGeneratedVectors π)).topologicalClosure

/-- [Applying a represented column-zero matrix-entry field to an essential-space vector
gives a vector in the scalar-corner generated subspace](goal). -/
lemma scalarCornerGeneratedVector_mem [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (χ : ScalarFunctions X) (i : ℕ)
    (z : scalarCornerEssentialSpace π) :
    π.ρ (matrixEntryField χ i 0) z.1 ∈ scalarCornerGeneratedSubmodule π := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨i, χ, z, rfl⟩

set_option maxHeartbeats 1000000 in
/-- If [scalar-corner functions act on the essential space by their values at the base
point](hyp:hEval), then [applying any represented single-entry field to a vector generated
from an essential-space vector by a column-zero field gives a vector in the scalar-corner
generated subspace](goal). -/
lemma matrixEntryField_action_mem_scalarCornerGeneratedSubmodule
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (f χ : ScalarFunctions X) (k l i : ℕ)
    (z : scalarCornerEssentialSpace π) :
    π.ρ (matrixEntryField f k l)
        (π.ρ (matrixEntryField χ i 0) z.1) ∈
      scalarCornerGeneratedSubmodule π := by
  have hact := matrixEntryField_action_on_corner_vector π x hEval χ f k l i z.1 z.2
  have hgen : π.ρ (matrixEntryField χ k 0) z.1 ∈
      scalarCornerGeneratedSubmodule π :=
    scalarCornerGeneratedVector_mem π χ k z
  by_cases hli : l = i
  · rw [hact, if_pos hli]
    exact (scalarCornerGeneratedSubmodule π).smul_mem (f x) hgen
  · rw [hact, if_neg hli]
    exact (scalarCornerGeneratedSubmodule π).zero_mem

set_option maxHeartbeats 1000000 in
/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval) and [a field is a finite complex linear combination of single-entry
fields](hyp:ha). Then [its represented action on any vector generated from an
essential-space vector by a column-zero field lies in the scalar-corner generated
subspace](goal). -/
lemma matrixEntryFieldSpan_action_mem_scalarCornerGeneratedSubmodule
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (a : CompactOperatorFields X)
    (ha : a ∈ matrixEntryFieldSpan (X := X))
    (χ : ScalarFunctions X) (i : ℕ)
    (z : scalarCornerEssentialSpace π) :
    π.ρ a (π.ρ (matrixEntryField χ i 0) z.1) ∈
      scalarCornerGeneratedSubmodule π := by
  change a ∈ Submodule.span ℂ
    (Set.range fun q : ScalarFunctions X × (ℕ × ℕ) ↦
      matrixEntryField q.1 q.2.1 q.2.2) at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
      rcases hb with ⟨q, rfl⟩
      rcases q with ⟨g, ⟨k, l⟩⟩
      exact matrixEntryField_action_mem_scalarCornerGeneratedSubmodule
        π x hEval g χ k l i z
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ ih₁ ih₂ =>
      change π.ρ (b₁ + b₂) (π.ρ (matrixEntryField χ i 0) z.1) ∈ _
      rw [map_add, ContinuousLinearMap.add_apply]
      exact (scalarCornerGeneratedSubmodule π).add_mem ih₁ ih₂
  | smul c b hb ih =>
      change π.ρ (c • b) (π.ρ (matrixEntryField χ i 0) z.1) ∈ _
      rw [map_smul, ContinuousLinearMap.smul_apply]
      exact (scalarCornerGeneratedSubmodule π).smul_mem c ih

set_option maxHeartbeats 1000000 in
/-- If [scalar-corner functions act on the essential space by their values at the base
point](hyp:hEval), then [any represented compact-operator field sends a vector generated
from an essential-space vector by a column-zero field into the scalar-corner generated
subspace](goal). -/
lemma compactOperatorField_action_mem_scalarCornerGeneratedSubmodule
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (a : CompactOperatorFields X)
    (χ : ScalarFunctions X) (i : ℕ)
    (z : scalarCornerEssentialSpace π) :
    π.ρ a (π.ρ (matrixEntryField χ i 0) z.1) ∈
      scalarCornerGeneratedSubmodule π := by
  let v := π.ρ (matrixEntryField χ i 0) z.1
  have hclosed : IsClosed (scalarCornerGeneratedSubmodule π : Set π.H) :=
    Submodule.isClosed_topologicalClosure _
  have hLipschitz :
      LipschitzWith ‖v‖₊ (fun c : CompactOperatorFields X ↦ π.ρ c v) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    have hnorm : ‖π.ρ c v - π.ρ d v‖ ≤ ‖c - d‖ * ‖v‖ := by
      calc
        ‖π.ρ c v - π.ρ d v‖ = ‖(π.ρ c - π.ρ d) v‖ := by
          rw [ContinuousLinearMap.sub_apply]
        _ = ‖π.ρ (c - d) v‖ := by rw [← map_sub π.ρ c d]
        _ ≤ ‖π.ρ (c - d)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖c - d‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (NonUnitalStarAlgHom.norm_apply_le π.ρ _) (norm_nonneg _)
    simpa only [dist_eq_norm, coe_nnnorm, mul_comm] using hnorm
  have hlimit : Filter.Tendsto
      (fun n ↦ π.ρ (finiteCompressionField n a) v) Filter.atTop (nhds (π.ρ a v)) :=
    hLipschitz.continuous.tendsto a |>.comp (finiteCompressionField_tendsto a)
  have hseq : ∀ n, π.ρ (finiteCompressionField n a) v ∈
      scalarCornerGeneratedSubmodule π := by
    intro n
    exact matrixEntryFieldSpan_action_mem_scalarCornerGeneratedSubmodule
      π x hEval _ (finiteCompressionField_mem_matrixEntryFieldSpan n a) χ i z
  exact hclosed.mem_of_tendsto hlimit (Filter.Eventually.of_forall hseq)

set_option maxHeartbeats 1000000 in
/-- [The scalar-corner essential space is contained in the scalar-corner generated
subspace](goal). -/
lemma scalarCornerEssentialSpace_le_scalarCornerGeneratedSubmodule
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    scalarCornerEssentialSpace π ≤ scalarCornerGeneratedSubmodule π := by
  intro y hy
  have hclosed : IsClosed (scalarCornerGeneratedSubmodule π : Set π.H) :=
    Submodule.isClosed_topologicalClosure _
  change y ∈ (scalarCornerGeneratedSubmodule π : Set π.H)
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨χ, hχ, hχnorm, hχclose⟩ :=
    scalarCornerEssentialSpace_cutoff_approximation π y hy ε hε
  have hmem : π.ρ (scalarCornerEmbedding χ) y ∈
      scalarCornerGeneratedSubmodule π := by
    have hgen := scalarCornerGeneratedVector_mem π χ 0 ⟨y, hy⟩
    change π.ρ (scalarCornerEmbedding χ) y ∈ scalarCornerGeneratedSubmodule π at hgen
    exact hgen
  refine ⟨π.ρ (scalarCornerEmbedding χ) y, hmem, ?_⟩
  have hnorm : ‖π.ρ (scalarCornerEmbedding χ) y - y‖ < ε := by
    simpa only [scalarCornerHilbertAction_apply] using hχclose
  simpa only [dist_eq_norm, norm_sub_rev] using hnorm

set_option maxHeartbeats 1000000 in
/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval) and [a vector lies in the scalar-corner generated subspace](hyp:hy).
Then [applying any represented compact-operator field keeps the vector in that
subspace](goal). -/
lemma scalarCornerGeneratedSubmodule_invariant
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (a : CompactOperatorFields X) (y : π.H)
    (hy : y ∈ scalarCornerGeneratedSubmodule π) :
    π.ρ a y ∈ scalarCornerGeneratedSubmodule π := by
  let S : Submodule ℂ π.H := Submodule.span ℂ (scalarCornerGeneratedVectors π)
  let V := scalarCornerGeneratedSubmodule π
  have hclosed : IsClosed (V : Set π.H) := Submodule.isClosed_topologicalClosure S
  have hspan : S ≤ V.comap (π.ρ a).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, χ, z, rfl⟩
    exact compactOperatorField_action_mem_scalarCornerGeneratedSubmodule
      π x hEval a χ i z
  have hclosedPre :
      IsClosed ((V.comap (π.ρ a).toLinearMap : Submodule ℂ π.H) : Set π.H) :=
    hclosed.preimage (π.ρ a).continuous
  have hclosure : S.topologicalClosure ≤ V.comap (π.ρ a).toLinearMap :=
    Submodule.topologicalClosure_minimal S hspan hclosedPre
  change V ≤ V.comap (π.ρ a).toLinearMap at hclosure
  exact hclosure hy

set_option maxHeartbeats 1000000 in
/-- If [scalar-corner functions act on the essential space by their values at the base
point](hyp:hEval), then [the scalar-corner generated subspace is the entire representation
space](goal). -/
lemma scalarCornerGeneratedSubmodule_eq_top
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y) :
    scalarCornerGeneratedSubmodule π = ⊤ := by
  let V := scalarCornerGeneratedSubmodule π
  have hclosed : IsClosed (V : Set π.H) := Submodule.isClosed_topologicalClosure _
  have hInv : ∀ a : CompactOperatorFields X, ∀ y : π.H, y ∈ V → π.ρ a y ∈ V :=
    fun a y hy ↦ scalarCornerGeneratedSubmodule_invariant π x hEval a y hy
  rcases π.irreducible V hclosed hInv with hbot | htop
  · have hEb : scalarCornerEssentialSpace π ≤ ⊥ :=
      (scalarCornerEssentialSpace_le_scalarCornerGeneratedSubmodule π).trans
        (le_of_eq hbot)
    exact False.elim ((scalarCornerEssentialSpace_ne_bot π) (bot_unique hEb))
  · exact htop

/-- [The scalar-corner essential space contains a vector of norm one](goal). -/
lemma scalarCornerEssentialSpace_exists_unit
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ∃ ξ : π.H, ξ ∈ scalarCornerEssentialSpace π ∧ ‖ξ‖ = 1 := by
  obtain ⟨ξ, hξE, hξ0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (scalarCornerEssentialSpace_ne_bot π)
  let η : π.H := ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ
  refine ⟨η, (scalarCornerEssentialSpace π).smul_mem _ hξE, ?_⟩
  change ‖((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ))]
  have hnorm : ‖ξ‖ ≠ 0 := by
    intro h
    exact hξ0 (norm_eq_zero.mp h)
  exact inv_mul_cancel₀ hnorm

/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), [a scalar function χ](hyp:χ),
[a vector ξ in the representation space](hyp:ξ), and [a row index i](hyp:i), the
[matrix-unit vector](goal) is obtained by applying the represented field with χ in row i,
column zero to ξ. -/
noncomputable def scalarCornerMatrixUnitVector
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (χ : ScalarFunctions X) (ξ : π.H) (i : ℕ) : π.H :=
  π.ρ (matrixEntryField χ i 0) ξ

/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval), [ξ belongs to that space](hyp:hξE), and
[χ equals one at the base point](hyp:hχx). Then [the zeroth matrix-unit vector generated
from ξ using χ equals ξ itself](goal). -/
lemma scalarCornerMatrixUnitVector_zero
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ : ScalarFunctions X) (ξ : π.H)
    (hξE : ξ ∈ scalarCornerEssentialSpace π) (hχx : χ x = 1) :
    scalarCornerMatrixUnitVector π χ ξ 0 = ξ := by
  change π.ρ (matrixEntryField χ 0 0) ξ = ξ
  rw [hEval χ ξ hξE, hχx]
  simp

/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval) and [ξ belongs to that space](hyp:hξE). Then [the field with f in
row k, column l sends the jth matrix-unit vector generated from ξ using χ to f's value
at the base point times the kth such vector when l equals j, and to zero otherwise](goal). -/
lemma scalarCornerMatrixUnitVector_action
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ f : ScalarFunctions X) (ξ : π.H)
    (hξE : ξ ∈ scalarCornerEssentialSpace π) (k l j : ℕ) :
    π.ρ (matrixEntryField f k l) (scalarCornerMatrixUnitVector π χ ξ j) =
      if l = j then f x • scalarCornerMatrixUnitVector π χ ξ k else 0 := by
  exact matrixEntryField_action_on_corner_vector π x hEval χ f k l j ξ hξE

set_option maxHeartbeats 1000000 in
/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval), [ξ belongs to that space](hyp:hξE), [ξ has norm one](hyp:hξnorm),
and [χ equals one at the base point](hyp:hχx). Then [the inner product of the ith and jth
matrix-unit vectors generated from ξ using χ is one when i equals j and zero
otherwise](goal). -/
lemma scalarCornerMatrixUnitVector_inner
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ : ScalarFunctions X) (ξ : π.H)
    (hξE : ξ ∈ scalarCornerEssentialSpace π) (hξnorm : ‖ξ‖ = 1)
    (hχx : χ x = 1) (i j : ℕ) :
    inner ℂ (scalarCornerMatrixUnitVector π χ ξ i)
        (scalarCornerMatrixUnitVector π χ ξ j) =
      if i = j then 1 else 0 := by
  let a := matrixEntryField χ i 0
  let b := matrixEntryField χ j 0
  have hstar (c : CompactOperatorFields X) :
      (π.ρ c).adjoint = π.ρ (star c) := by
    calc
      (π.ρ c).adjoint = star (π.ρ c) :=
        (ContinuousLinearMap.star_eq_adjoint (π.ρ c)).symm
      _ = π.ρ (star c) := (map_star π.ρ c).symm
  have hrep :
      inner ℂ (scalarCornerMatrixUnitVector π χ ξ i)
          (scalarCornerMatrixUnitVector π χ ξ j) =
        inner ℂ ξ (π.ρ (star a * b) ξ) := by
    change inner ℂ (π.ρ a ξ) (π.ρ b ξ) = _
    calc
      inner ℂ (π.ρ a ξ) (π.ρ b ξ) =
          inner ℂ ξ ((π.ρ a).adjoint (π.ρ b ξ)) :=
        (ContinuousLinearMap.adjoint_inner_right (π.ρ a) ξ (π.ρ b ξ)).symm
      _ = inner ℂ ξ (π.ρ (star a) (π.ρ b ξ)) := by rw [hstar a]
      _ = inner ℂ ξ (π.ρ (star a * b) ξ) :=
        congrArg (fun y : π.H ↦ inner ℂ ξ y)
          (compactOperatorFieldRepresentation_mul_apply π (star a) b ξ)
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    have hprod : star a * b = matrixEntryField (star χ * χ) 0 0 := by
      calc
        star a * b = matrixEntryField (star χ) 0 i * matrixEntryField χ i 0 := by
          simp [a, b, matrixEntryField_star]
        _ = matrixEntryField (star χ * χ) 0 0 := by
          simpa using (matrixEntryField_mul (star χ) χ 0 i i 0)
    have hxx : (star χ * χ) x = 1 := by simp [hχx]
    calc
      inner ℂ (scalarCornerMatrixUnitVector π χ ξ i)
          (scalarCornerMatrixUnitVector π χ ξ i) =
        inner ℂ ξ (π.ρ (star a * b) ξ) := hrep
      _ = inner ℂ ξ (π.ρ (matrixEntryField (star χ * χ) 0 0) ξ) := by
        exact congrArg (fun c : CompactOperatorFields X ↦ inner ℂ ξ (π.ρ c ξ)) hprod
      _ = inner ℂ ξ ((star χ * χ) x • ξ) :=
        congrArg (fun y : π.H ↦ inner ℂ ξ y) (hEval (star χ * χ) ξ hξE)
      _ = 1 := by
        rw [hxx, one_smul, inner_self_eq_norm_sq_to_K, hξnorm]
        norm_num
  · simp only [if_neg hij]
    have hprod : star a * b = 0 := by
      calc
        star a * b = matrixEntryField (star χ) 0 i * matrixEntryField χ j 0 := by
          simp [a, b, matrixEntryField_star]
        _ = if i = j then matrixEntryField (star χ * χ) 0 0 else 0 :=
          matrixEntryField_mul (star χ) χ 0 i j 0
        _ = 0 := by simp [hij]
    calc
      inner ℂ (scalarCornerMatrixUnitVector π χ ξ i)
          (scalarCornerMatrixUnitVector π χ ξ j) =
        inner ℂ ξ (π.ρ (star a * b) ξ) := hrep
      _ = inner ℂ ξ (π.ρ 0 ξ) :=
        congrArg (fun c : CompactOperatorFields X ↦ inner ℂ ξ (π.ρ c ξ)) hprod
      _ = 0 := by simp

set_option maxHeartbeats 1000000 in
/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval), [ξE spans that essential space](hyp:hξspan), and
[χ equals one at the base point](hyp:hχx). Then [the matrix-unit vectors generated from
ξE using χ have dense complex linear span in the entire representation space](goal). -/
lemma scalarCornerMatrixUnitVector_span_dense [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X))
    (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (ξE : scalarCornerEssentialSpace π)
    (hξspan : Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) = ⊤)
    (χ : ScalarFunctions X) (hχx : χ x = 1) :
    (Submodule.span ℂ
      (Set.range (fun i : ℕ => scalarCornerMatrixUnitVector π χ ξE.1 i))).topologicalClosure = ⊤ := by
  let ξ := ξE.1
  let v : ℕ → π.H := fun i => scalarCornerMatrixUnitVector π χ ξ i
  let W : Submodule ℂ π.H :=
    (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hG : scalarCornerGeneratedVectors π ⊆ W := by
    rintro y ⟨i, g, z, rfl⟩
    have hzspan : z ∈ Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) := by
      rw [hξspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzspan
    have hz : z.1 = c • ξ := by
      have hz' := (congrArg (fun u : scalarCornerEssentialSpace π => (u : π.H)) hc).symm
      change z.1 = c • ξ at hz'
      exact hz'
    have hzero : π.ρ (matrixEntryField χ 0 0) ξ = ξ := by
      rw [hEval χ ξ ξE.2, hχx]
      simp
    have hact : π.ρ (matrixEntryField g i 0) ξ =
        g x • scalarCornerMatrixUnitVector π χ ξ i := by
      have hh := matrixEntryField_action_on_corner_vector π x hEval χ g i 0 0 ξ ξE.2
      rw [hzero] at hh
      simpa [scalarCornerMatrixUnitVector] using hh
    change π.ρ (matrixEntryField g i 0) z.1 ∈ W
    rw [hz, map_smul, hact]
    have hvi : scalarCornerMatrixUnitVector π χ ξ i ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    exact W.smul_mem c (W.smul_mem (g x) hvi)
  have hspan : Submodule.span ℂ (scalarCornerGeneratedVectors π) ≤ W :=
    Submodule.span_le.mpr hG
  have hclosure : scalarCornerGeneratedSubmodule π ≤ W := by
    change (Submodule.span ℂ (scalarCornerGeneratedVectors π)).topologicalClosure ≤ W
    exact Submodule.topologicalClosure_minimal _ hspan
      (Submodule.isClosed_topologicalClosure _)
  have htop := scalarCornerGeneratedSubmodule_eq_top π x hEval
  rw [htop] at hclosure
  change W = ⊤
  exact top_unique hclosure

set_option maxHeartbeats 1000000 in
/-- Over [a locally compact Hausdorff base space](hyp:X), for
[a representation of compact-operator fields](hyp:π), [a base point x](hyp:x)
[at which evaluation gives the scalar-corner action on the essential space](hyp:hEval),
[an essential-space vector ξE](hyp:ξE) [spanning that space](hyp:hξspan) and
[having norm one](hyp:hξnorm), and [a scalar function χ](hyp:χ)
[equal to one at x](hyp:hχx), the [ambient Hilbert basis](goal) is constructed by
[viewing ξE in the ambient space](step:1), [forming its sequence of matrix-unit vectors
using χ](step:2), [verifying their orthonormality](step:3), and
[verifying that their complex linear span is dense](step:4). -/
noncomputable def scalarCornerAmbientHilbertBasisOfEvaluationData [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (ξE : scalarCornerEssentialSpace π)
    (hξspan : Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) = ⊤)
    (hξnorm : ‖(ξE : π.H)‖ = 1)
    (χ : ScalarFunctions X) (hχx : χ x = 1) :
    HilbertBasis ℕ ℂ π.H := by
  let ξ : π.H := ξE.1
  let v : ℕ → π.H := fun i => scalarCornerMatrixUnitVector π χ ξ i
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact scalarCornerMatrixUnitVector_inner π x hEval χ ξ ξE.2 hξnorm hχx i j
  have hdense : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    exact scalarCornerMatrixUnitVector_span_dense π x hEval ξE hξspan χ hχx
  exact HilbertBasis.mk hv (by rw [hdense])

/-- Suppose [scalar-corner functions act on the essential space by their values at the
base point](hyp:hEval), [ξE spans that space](hyp:hξspan), [ξE has norm one](hyp:hξnorm),
and [χ equals one at the base point](hyp:hχx). Then [the inverse coordinate map of the
constructed Hilbert basis sends the ith standard coordinate vector to the ith matrix-unit
vector generated from ξE using χ](goal). -/
@[simp]
lemma scalarCornerAmbientHilbertBasisOfEvaluationData_repr_symm_single
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (ξE : scalarCornerEssentialSpace π)
    (hξspan : Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) = ⊤)
    (hξnorm : ‖(ξE : π.H)‖ = 1)
    (χ : ScalarFunctions X) (hχx : χ x = 1) (i : ℕ) :
    (scalarCornerAmbientHilbertBasisOfEvaluationData π x hEval ξE hξspan
      hξnorm χ hχx).repr.symm (standardBasisVector i) =
        scalarCornerMatrixUnitVector π χ ξE.1 i := by
  rw [standardBasisVector, HilbertBasis.repr_symm_single]
  simp [scalarCornerAmbientHilbertBasisOfEvaluationData,
    scalarCornerMatrixUnitVector]

set_option maxHeartbeats 1000000 in
/-- For [a locally compact Hausdorff space](hyp:X), [a representation of its
compact-operator fields](hyp:π), and [a point x](hyp:x), assume
[scalar-corner functions act on the essential space by multiplication by their values
at x](hyp:hEval). An [orthonormal basis of the entire representation space, indexed by
the natural numbers](goal), is obtained by [choosing a nonzero vector spanning the
scalar-corner essential space](step:1), [taking the reciprocal of its norm as a complex
scalar](step:2), [normalizing the chosen vector](step:3), [choosing a compactly supported
scalar function equal to one at x](step:4), and [regarding that function as a continuous
function vanishing at infinity](step:5), then applying the matrix units to the normalized
vector. -/
noncomputable def scalarCornerAmbientHilbertBasisOfEvaluation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y) :
    HilbertBasis ℕ ℂ π.H := by
  classical
  let ξ0 : scalarCornerEssentialSpace π :=
    Classical.choose (scalarCornerEssentialSpace_one_dimensional π)
  have hξ0Data := Classical.choose_spec (scalarCornerEssentialSpace_one_dimensional π)
  have hξ0ne : ξ0 ≠ 0 := hξ0Data.1
  have hξ0span : Submodule.span ℂ ({ξ0} : Set (scalarCornerEssentialSpace π)) = ⊤ :=
    hξ0Data.2
  have hξ0norm : ‖(ξ0 : π.H)‖ ≠ 0 := by
    intro hzero
    apply hξ0ne
    exact Subtype.ext (norm_eq_zero.mp hzero)
  let c : ℂ := ((‖(ξ0 : π.H)‖⁻¹ : ℝ) : ℂ)
  let ξE : scalarCornerEssentialSpace π := c • ξ0
  have hcne : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (inv_ne_zero hξ0norm)
  have hξnorm : ‖(ξE : π.H)‖ = 1 := by
    change ‖((‖(ξ0 : π.H)‖⁻¹ : ℝ) : ℂ) • (ξ0 : π.H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ hξ0norm
  have hcinv : c⁻¹ • ξE = ξ0 := by
    change c⁻¹ • (c • ξ0) = ξ0
    simp only [smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hξspan : Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) = ⊤ := by
    apply (Submodule.span_singleton_eq_top_iff (R := ℂ) ξE).mpr
    intro z
    have hz0 : z ∈ Submodule.span ℂ ({ξ0} : Set (scalarCornerEssentialSpace π)) := by
      rw [hξ0span]
      exact Submodule.mem_top
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz0
    refine ⟨d * c⁻¹, ?_⟩
    calc
      (d * c⁻¹) • ξE = d • (c⁻¹ • ξE) := by rw [mul_smul]
      _ = d • ξ0 := by rw [hcinv]
      _ = z := hd
  let χData := Classical.choose
    (scalarC0_compact_cutoff_one_on (X := X) ({x} : Set X) isCompact_singleton)
  have hχData := Classical.choose_spec
    (scalarC0_compact_cutoff_one_on (X := X) ({x} : Set X) isCompact_singleton)
  let χ : ScalarFunctions X := χData
  have hχx : χ x = 1 := hχData.2.2 x (Set.mem_singleton x)
  exact scalarCornerAmbientHilbertBasisOfEvaluationData π x hEval ξE hξspan
    hξnorm χ hχx

set_option maxHeartbeats 1000000 in
/-- For [a locally compact Hausdorff space](hyp:X) and [a representation of its
compact-operator fields](hyp:π), an [orthonormal basis of the entire representation
space, indexed by the natural numbers](goal), is obtained by [choosing a point where
evaluation describes the restricted scalar-corner representation](step:1) and using
the associated matrix-unit construction. -/
noncomputable def scalarCornerAmbientHilbertBasis [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    HilbertBasis ℕ ℂ π.H := by
  classical
  let x : X := Classical.choose (scalarCornerRestrictedRepresentation_evaluation π)
  have hEvalRestricted := Classical.choose_spec
    (scalarCornerRestrictedRepresentation_evaluation π)
  have hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y := by
    intro f y hy
    have hh := hEvalRestricted f ⟨y, hy⟩
    have hhval := congrArg (fun z : scalarCornerEssentialSpace π => (z : π.H)) hh
    change π.ρ (scalarCornerEmbedding f) y = f x • y at hhval
    change π.ρ (matrixEntryField f 0 0) y = f x • y
    exact hhval
  exact scalarCornerAmbientHilbertBasisOfEvaluation π x hEval

/-- If [a linear isometry from square-summable sequences onto the representation space
sends each standard coordinate vector to the corresponding vector of a given
sequence](hyp:hcoord), then [transporting the action of the matrix entry with scalar
function g in row k and column l, evaluated at x, on coordinate vector j gives
g evaluated at x times vector k when l equals j, and zero otherwise](goal). -/
lemma scalarCornerBasis_pointEvaluation_action
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (U : StandardHilbert ≃ₗᵢ[ℂ] π.H) (v : ℕ → π.H)
    (hcoord : ∀ i, U (standardBasisVector i) = v i)
    (g : ScalarFunctions X) (k l j : ℕ) :
    U ((matrixEntryField g k l x).1 (standardBasisVector j)) =
      if l = j then g x • v k else 0 := by
  rw [matrixEntryField_apply_basis]
  by_cases hlj : l = j
  · simp only [if_pos hlj]
    calc
      U (g x • standardBasisVector k) = g x • U (standardBasisVector k) :=
        U.map_smul (g x) _
      _ = g x • v k := by rw [hcoord k]
  · simp only [if_neg hlj]
    exact U.map_zero

/-- Suppose [scalar-corner functions act on the essential space by their values at
x](hyp:hEval), [ξ belongs to that essential space](hyp:hξE), and [the basis coordinate
map sends each standard coordinate vector back to the corresponding matrix-unit vector
generated from ξ using χ](hyp:hcoords). Then [the represented matrix entry with scalar
function g in row i and column j acts on the nth basis vector exactly as its value at x
acts on the nth standard coordinate vector, transported back to the representation
space](goal). -/
lemma scalarCornerAmbientHilbertBasisOfEvaluationData_intertwines_matrixEntry
    [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ : ScalarFunctions X) (ξ : π.H) (hξE : ξ ∈ scalarCornerEssentialSpace π)
    (b : HilbertBasis ℕ ℂ π.H)
    (hcoords : ∀ n : ℕ,
      b.repr.symm (standardBasisVector n) = scalarCornerMatrixUnitVector π χ ξ n)
    (g : ScalarFunctions X) (i j n : ℕ) :
    π.ρ (matrixEntryField g i j) (b.repr.symm (standardBasisVector n)) =
      b.repr.symm ((matrixEntryField g i j x).1 (standardBasisVector n)) := by
  let U : StandardHilbert ≃ₗᵢ[ℂ] π.H := b.repr.symm
  have hleft :
      π.ρ (matrixEntryField g i j) (U (standardBasisVector n)) =
        if j = n then g x • scalarCornerMatrixUnitVector π χ ξ i else 0 := by
    change π.ρ (matrixEntryField g i j)
      (b.repr.symm (standardBasisVector n)) = _
    rw [hcoords n]
    exact scalarCornerMatrixUnitVector_action π x hEval χ g ξ hξE i j n
  have hright := scalarCornerBasis_pointEvaluation_action
    (X := X) (π := π) x U
      (fun k => scalarCornerMatrixUnitVector π χ ξ k) hcoords g i j n
  change π.ρ (matrixEntryField g i j) (U (standardBasisVector n)) =
    U ((matrixEntryField g i j x).1 (standardBasisVector n))
  exact hleft.trans hright.symm

/-- On [a Hausdorff base space](hyp:X), [evaluation at a fixed point x](goal) is the
complex linear map sending each compact-operator field to its bounded operator at
[the point x](hyp:x). -/
noncomputable def compactOperatorField_evalLinearMap [T2Space X] (x : X) :
    CompactOperatorFields X →ₗ[ℂ] (StandardHilbert →L[ℂ] StandardHilbert) where
  toFun a := (a x).1
  map_add' a b := by
    ext v
    rfl
  map_smul' c a := by
    ext v
    rfl

/-- [The operator norm of a compact-operator field evaluated at any point is at most
the supremum norm of the field](goal). -/
lemma compactOperatorField_evalLinearMap_norm_le [T2Space X] (x : X)
    (a : CompactOperatorFields X) :
    ‖compactOperatorField_evalLinearMap (X := X) x a‖ ≤ ‖a‖ := by
  calc
    ‖compactOperatorField_evalLinearMap (X := X) x a‖ = ‖(a x).1‖ := rfl
    _ = ‖a x‖ := rfl
    _ = ‖a.toBCF x‖ := rfl
    _ ≤ ‖a.toBCF‖ := a.toBCF.norm_coe_le_norm x
    _ = ‖a‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

/-- On [a Hausdorff base space](hyp:X), [evaluation as a continuous complex linear
map](goal) sends each compact-operator field to its bounded operator at
[a fixed point x](hyp:x); its continuity follows because the field's supremum norm
bounds its operator norm at every point. -/
noncomputable def compactOperatorField_evalCLM [T2Space X] (x : X) :
    CompactOperatorFields X →L[ℂ] (StandardHilbert →L[ℂ] StandardHilbert) :=
  (compactOperatorField_evalLinearMap (X := X) x).mkContinuous 1 (by
    intro a
    simpa using compactOperatorField_evalLinearMap_norm_le (X := X) x a)

/-- For [a topological base space](hyp:X) and [a representation of its compact-operator
fields](hyp:π), the [underlying complex linear map](goal) sends each field to the bounded
operator by which it acts on the representation space. -/
noncomputable def hilbertRepresentation_linearMap
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    CompactOperatorFields X →ₗ[ℂ] (π.H →L[ℂ] π.H) where
  toFun a := π.ρ a
  map_add' a b := map_add π.ρ a b
  map_smul' c a := map_smul π.ρ c a

/-- For [a topological base space](hyp:X) and [a representation of its compact-operator
fields](hyp:π), the [underlying continuous complex linear map](goal) sends each field
to its operator on the representation space, with operator norm bounded by the field's
supremum norm. -/
noncomputable def hilbertRepresentationCLM
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    CompactOperatorFields X →L[ℂ] (π.H →L[ℂ] π.H) :=
  (hilbertRepresentation_linearMap π).mkContinuous 1 (by
    intro a
    change ‖π.ρ a‖ ≤ 1 * ‖a‖
    simpa using NonUnitalStarAlgHom.norm_apply_le π.ρ a)

/-- For [a fixed continuous linear map g from F to G](hyp:g),
[composition on the left by g](goal) is a continuous linear map taking each continuous
linear map from E to F to the map that first applies it and then applies g. -/
noncomputable def fixedCompLeftCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (g : F →L[𝕜] G) :
    (E →L[𝕜] F) →L[𝕜] (E →L[𝕜] G) :=
  ContinuousLinearMap.compL 𝕜 E F G g

/-- For [a fixed continuous linear map f from E to F](hyp:f),
[composition on the right by f](goal) is a continuous linear map taking each continuous
linear map from F to G to the map that first applies f and then applies that map. -/
noncomputable def fixedCompRightCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : E →L[𝕜] F) :
    (F →L[𝕜] G) →L[𝕜] (E →L[𝕜] G) :=
  (ContinuousLinearMap.compL 𝕜 E F G).flip f

/-- For [a Hausdorff base space](hyp:X), [a representation of compact-operator
fields](hyp:π), [a designated base point x](hyp:x), and [a linear isometry U from
square-summable sequences onto the representation space](hyp:U), the
[representation transported to square-summable sequences](goal) is the continuous
linear map obtained by [viewing U as a continuous linear map](step:1) and [viewing its
inverse as a continuous linear map](step:2), then sending each field to its represented
operator composed with U on the right and its inverse on the left. -/
noncomputable def compactFieldConjugatedRepresentationCLM [T2Space X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (U : StandardHilbert ≃ₗᵢ[ℂ] π.H) :
    CompactOperatorFields X →L[ℂ] (StandardHilbert →L[ℂ] StandardHilbert) := by
  let u : StandardHilbert →L[ℂ] π.H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let uInv : π.H →L[ℂ] StandardHilbert :=
    U.toContinuousLinearEquiv.symm.toContinuousLinearMap
  exact
    (fixedCompLeftCLM (𝕜 := ℂ) (E := StandardHilbert) (F := π.H)
      (G := StandardHilbert) uInv).comp
      ((fixedCompRightCLM (𝕜 := ℂ) (E := StandardHilbert) (F := π.H)
        (G := π.H) u).comp (hilbertRepresentationCLM π))

/-- Suppose [scalar-corner functions act on the essential space by their values at
x](hyp:hEval), [ξ lies in that essential space](hyp:hξE), and [the basis coordinate map
sends each standard coordinate vector back to the corresponding matrix-unit vector
generated from ξ using χ](hyp:hcoords). Then [transporting the represented matrix entry
with scalar function g in row i and column j into basis coordinates gives exactly that
matrix entry evaluated at x](goal). -/
lemma compactFieldConjugatedRepresentationCLM_matrixEntry [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ : ScalarFunctions X) (ξ : π.H) (hξE : ξ ∈ scalarCornerEssentialSpace π)
    (b : HilbertBasis ℕ ℂ π.H)
    (hcoords : ∀ n : ℕ,
      b.repr.symm (standardBasisVector n) = scalarCornerMatrixUnitVector π χ ξ n)
    (g : ScalarFunctions X) (i j : ℕ) :
    compactFieldConjugatedRepresentationCLM π x b.repr.symm (matrixEntryField g i j) =
      compactOperatorField_evalCLM x (matrixEntryField g i j) := by
  apply standardBasisVector_ext
  intro n
  have h := scalarCornerAmbientHilbertBasisOfEvaluationData_intertwines_matrixEntry
    π x hEval χ ξ hξE b hcoords g i j n
  unfold compactFieldConjugatedRepresentationCLM fixedCompLeftCLM fixedCompRightCLM
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    hilbertRepresentationCLM, hilbertRepresentation_linearMap]
  change b.repr ((π.ρ (matrixEntryField g i j))
    (b.repr.symm (standardBasisVector n))) =
      ((matrixEntryField g i j x).1) (standardBasisVector n)
  simpa using congrArg b.repr h

/-- For [a Hausdorff base space](hyp:X), [a representation of compact-operator
fields](hyp:π), [a point x](hyp:x), and [a linear isometry U from square-summable
sequences onto the representation space](hyp:U), the [continuous linear difference
map](goal) sends each field to its represented operator transported through U minus
the field's value at x. -/
noncomputable def compactFieldIntertwiningDifferenceCLM [T2Space X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (U : StandardHilbert ≃ₗᵢ[ℂ] π.H) :
    CompactOperatorFields X →L[ℂ] (StandardHilbert →L[ℂ] StandardHilbert) :=
  compactFieldConjugatedRepresentationCLM π x U - compactOperatorField_evalCLM x

/-- Suppose [scalar-corner functions act on the essential space by their values at
x](hyp:hEval), [ξ belongs to that essential space](hyp:hξE), and [the basis coordinate
map sends each standard coordinate vector back to the corresponding matrix-unit vector
generated from ξ using χ](hyp:hcoords). Then [every compact-operator field a acts in
these basis coordinates exactly as the operator obtained by evaluating a at x](goal). -/
lemma scalarCornerAmbientRepresentation_eq_evaluation [T2Space X] [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) (x : X)
    (hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y)
    (χ : ScalarFunctions X) (ξ : π.H) (hξE : ξ ∈ scalarCornerEssentialSpace π)
    (b : HilbertBasis ℕ ℂ π.H)
    (hcoords : ∀ n : ℕ,
      b.repr.symm (standardBasisVector n) = scalarCornerMatrixUnitVector π χ ξ n)
    (a : CompactOperatorFields X) :
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((π.ρ a).comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      (a x).1 := by
  let D := compactFieldIntertwiningDifferenceCLM π x b.repr.symm
  have hspan : matrixEntryFieldSpan (X := X) ≤ D.toLinearMap.ker := by
    change Submodule.span ℂ (Set.range fun q : ScalarFunctions X × (ℕ × ℕ) ↦
      matrixEntryField q.1 q.2.1 q.2.2) ≤ D.toLinearMap.ker
    apply Submodule.span_le.2
    rintro _ ⟨⟨g, i, j⟩, rfl⟩
    change D (matrixEntryField g i j) = 0
    change compactFieldConjugatedRepresentationCLM π x b.repr.symm
        (matrixEntryField g i j) -
      compactOperatorField_evalCLM x (matrixEntryField g i j) = 0
    rw [compactFieldConjugatedRepresentationCLM_matrixEntry π x hEval χ ξ hξE
      b hcoords g i j]
    exact sub_self _
  have ha : a ∈ D.toLinearMap.ker := by
    apply closure_minimal (fun z hz => hspan hz) D.isClosed_ker
    exact matrixEntryFieldSpan_dense a
  have hz : D a = 0 := LinearMap.mem_ker.mp ha
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 1000000 in
/-- [Every irreducible nondegenerate representation of compact-operator fields admits
a base point and an orthonormal basis indexed by the natural numbers such that every
field acts in these basis coordinates exactly as its value at that point](goal). -/
theorem compactOperatorField_representation_evaluation [T2Space X]
    [LocallyCompactSpace X]
    (π : Helpers.HilbertRepresentation (CompactOperatorFields X)) :
    ∃ x : X, ∃ b : HilbertBasis ℕ ℂ π.H,
      ∀ a : CompactOperatorFields X,
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((π.ρ a).comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
          (a x).1 := by
  let x : X := Classical.choose (scalarCornerRestrictedRepresentation_evaluation π)
  have hEvalRestricted := Classical.choose_spec
    (scalarCornerRestrictedRepresentation_evaluation π)
  have hEval : ∀ f : ScalarFunctions X,
      ∀ y : π.H, y ∈ scalarCornerEssentialSpace π →
        π.ρ (matrixEntryField f 0 0) y = f x • y := by
    intro f y hy
    have h := hEvalRestricted f ⟨y, hy⟩
    have hval := congrArg (fun z : scalarCornerEssentialSpace π => (z : π.H)) h
    change π.ρ (matrixEntryField f 0 0) y = f x • y at hval
    exact hval
  let ξE : scalarCornerEssentialSpace π :=
    Classical.choose (scalarCornerEssentialSpace_one_dimensional π)
  have hξData := Classical.choose_spec (scalarCornerEssentialSpace_one_dimensional π)
  have hξspan : Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) = ⊤ :=
    hξData.2
  have hξnorm : ‖(ξE : π.H)‖ ≠ 0 := by
    intro hzero
    have hξzero : ξE = 0 := Subtype.ext (norm_eq_zero.mp hzero)
    exact hξData.1 hξzero
  let c : ℂ := ((‖(ξE : π.H)‖⁻¹ : ℝ) : ℂ)
  let ξE' : scalarCornerEssentialSpace π := c • ξE
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (inv_ne_zero hξnorm)
  have hξE'norm : ‖(ξE' : π.H)‖ = 1 := by
    change ‖((‖(ξE : π.H)‖⁻¹ : ℝ) : ℂ) • (ξE : π.H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ hξnorm
  have hξE'span : Submodule.span ℂ ({ξE'} : Set (scalarCornerEssentialSpace π)) = ⊤ := by
    apply (Submodule.span_singleton_eq_top_iff (R := ℂ) ξE').mpr
    intro z
    have hz : z ∈ Submodule.span ℂ ({ξE} : Set (scalarCornerEssentialSpace π)) := by
      rw [hξspan]
      exact Submodule.mem_top
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨d * c⁻¹, ?_⟩
    calc
      (d * c⁻¹) • ξE' = d • (c⁻¹ • ξE') := by rw [mul_smul]
      _ = d • ξE := by
        change d • (c⁻¹ • (c • ξE)) = d • ξE
        simp only [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = z := hd
  let χData := Classical.choose
    (scalarC0_compact_cutoff_one_on (X := X) ({x} : Set X) isCompact_singleton)
  have hχData := Classical.choose_spec
    (scalarC0_compact_cutoff_one_on (X := X) ({x} : Set X) isCompact_singleton)
  let χ : ScalarFunctions X := χData
  have hχx : χ x = 1 := hχData.2.2 x (Set.mem_singleton x)
  let b : HilbertBasis ℕ ℂ π.H :=
    scalarCornerAmbientHilbertBasisOfEvaluationData π x hEval ξE' hξE'span
      hξE'norm χ hχx
  have hcoords (n : ℕ) :
      b.repr.symm (standardBasisVector n) =
        scalarCornerMatrixUnitVector π χ (ξE' : π.H) n :=
    scalarCornerAmbientHilbertBasisOfEvaluationData_repr_symm_single
      π x hEval ξE' hξE'span hξE'norm χ hχx n
  refine ⟨x, b, ?_⟩
  intro a
  exact scalarCornerAmbientRepresentation_eq_evaluation π x hEval χ
    (ξE' : π.H) ξE'.2 b hcoords a

end Papers.LiminaryCharacterization20261113

#print axioms Papers.LiminaryCharacterization20261113.scalarCornerEssentialSpace_ne_bot
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerEssentialSpace_action_mem
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerRestrictedAction
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerRestrictedAction_nondegenerate
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerRestrictedAction_irreducible
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerRestrictedHilbertRepresentation
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerRestrictedRepresentation_evaluation
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerEssentialSpace_one_dimensional
#print axioms Papers.LiminaryCharacterization20261113.matrixEntryField_star
#print axioms Papers.LiminaryCharacterization20261113.matrixEntryField_action_on_corner_vector
#print axioms Papers.LiminaryCharacterization20261113.matrixEntryField_action_mem_scalarCornerGeneratedSubmodule
#print axioms Papers.LiminaryCharacterization20261113.matrixEntryFieldSpan_action_mem_scalarCornerGeneratedSubmodule
#print axioms Papers.LiminaryCharacterization20261113.compactOperatorField_action_mem_scalarCornerGeneratedSubmodule
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerEssentialSpace_le_scalarCornerGeneratedSubmodule
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerGeneratedSubmodule_invariant
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerGeneratedSubmodule_eq_top
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerEssentialSpace_exists_unit
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerMatrixUnitVector_zero
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerMatrixUnitVector_action
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerMatrixUnitVector_inner
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerMatrixUnitVector_span_dense
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientHilbertBasisOfEvaluationData
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientHilbertBasisOfEvaluationData_repr_symm_single
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientHilbertBasisOfEvaluation
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientHilbertBasis
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientHilbertBasisOfEvaluationData_intertwines_matrixEntry
#print axioms Papers.LiminaryCharacterization20261113.compactOperatorField_evalLinearMap
#print axioms Papers.LiminaryCharacterization20261113.compactOperatorField_evalLinearMap_norm_le
#print axioms Papers.LiminaryCharacterization20261113.compactOperatorField_evalCLM
#print axioms Papers.LiminaryCharacterization20261113.hilbertRepresentation_linearMap
#print axioms Papers.LiminaryCharacterization20261113.hilbertRepresentationCLM
#print axioms Papers.LiminaryCharacterization20261113.fixedCompLeftCLM
#print axioms Papers.LiminaryCharacterization20261113.fixedCompRightCLM
#print axioms Papers.LiminaryCharacterization20261113.compactFieldConjugatedRepresentationCLM
#print axioms Papers.LiminaryCharacterization20261113.compactFieldConjugatedRepresentationCLM_matrixEntry
#print axioms Papers.LiminaryCharacterization20261113.compactFieldIntertwiningDifferenceCLM
#print axioms Papers.LiminaryCharacterization20261113.scalarCornerAmbientRepresentation_eq_evaluation
#check Papers.LiminaryCharacterization20261113.scalarCornerRestrictedRepresentation_evaluation
