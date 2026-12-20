module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixFieldApproximation

/-! # Finite-dimensional matrix algebras on compact-open cells

Disjoint compact-open cells carry independent finite matrix blocks. Their linear span is
a finite-dimensional star subalgebra, contained in the hereditary diagonal algebra when
each cell lies in its prescribed rank locus.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set
open scoped ZeroAtInfty
open scoped Classical
open Helpers.ContinuousField

variable {X : Type} [TopologicalSpace X]

/-- [The adjoint of a standard compact matrix unit is the matrix unit with its row
and column indices exchanged](goal). -/
-- @node: standardMatrixUnit_star
lemma standardMatrixUnit_star (i j : ℕ) :
    star (standardMatrixUnit i j) = standardMatrixUnit j i := by
  apply Subtype.ext
  change star (InnerProductSpace.rankOne ℂ _ _) = InnerProductSpace.rankOne ℂ _ _
  rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

/-- [The adjoint of a single-entry matrix field is obtained by conjugating its
scalar function and exchanging its row and column indices](goal). -/
-- @node: matrixEntryField_star
lemma matrixEntryField_star (g : C₀(X, ℂ)) (i j : ℕ) :
    star (matrixEntryField g i j) = matrixEntryField (star g) j i := by
  ext x : 1
  apply Subtype.ext
  change star (g x • (standardMatrixUnit i j).1) =
    star (g x) • (standardMatrixUnit j i).1
  rw [star_smul]
  exact congrArg (fun T : K ↦ star (g x) • T.1) (standardMatrixUnit_star i j)

/-- If [a set is compact](hyp:hV) and [both open and closed](hyp:hcl), then
[its complex-valued indicator function is fixed by complex conjugation](goal). -/
-- @node: compactOpenIndicatorComplex_star
lemma compactOpenIndicatorComplex_star (V : Set X) (hV : IsCompact V)
    (hcl : IsClopen V) :
    star (compactOpenIndicatorComplex V hV hcl) = compactOpenIndicatorComplex V hV hcl := by
  classical
  ext x
  change star (compactOpenIndicatorComplex V hV hcl x) = _
  rw [compactOpenIndicatorComplex_apply]
  split_ifs <;> simp

variable {ι : Type}
variable (V : ι → Set X) (hV : ∀ l, IsCompact (V l)) (hcl : ∀ l, IsClopen (V l))

/-- For a family of compact, open and closed cells that are
[pairwise disjoint](hyp:hdis), [the product of two indicator-supported matrix units
is the matrix unit with the first row and second column when their cells and inner
indices agree, and is zero otherwise](goal). -/
-- @node: compactOpen_matrixEntry_mul
lemma compactOpen_matrixEntry_mul (hdis : Pairwise (Function.onFun Disjoint V))
    (l m : ι) (i j k r : ℕ) :
    matrixEntryField (compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j *
        matrixEntryField (compactOpenIndicatorComplex (V m) (hV m) (hcl m)) k r =
      if l = m ∧ j = k then
        matrixEntryField (compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i r else 0 := by
  classical
  ext x : 1
  apply Subtype.ext
  by_cases hl : x ∈ V l <;> by_cases hm : x ∈ V m
  · have heq : l = m := by
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) hl hm
    subst m
    change (compactOpenIndicatorComplex (V l) (hV l) (hcl l) x •
        (standardMatrixUnit i j).1) *
        (compactOpenIndicatorComplex (V l) (hV l) (hcl l) x •
        (standardMatrixUnit k r).1) = _
    simp only [compactOpenIndicatorComplex_apply, if_pos hl, one_smul]
    have hu := congrArg Subtype.val (standardMatrixUnit_mul i j k r)
    by_cases hj : j = k <;> simpa [hj, matrixEntryField,
      compactOpenIndicatorComplex_apply, hl] using hu
  · have hne : l ≠ m := fun h ↦ hm (h ▸ hl)
    simp [matrixEntryField, compactOpenIndicatorComplex_apply, hl, hm, hne]
  · have hne : l ≠ m := fun h ↦ hl (h.symm ▸ hm)
    simp [matrixEntryField, compactOpenIndicatorComplex_apply, hl, hm, hne]
  · split_ifs <;> simp [matrixEntryField, compactOpenIndicatorComplex_apply, hl, hm]

/-- On [a topological space](hyp:X), for [a family of cells](hyp:V) indexed by
[an index type](hyp:ι) that are [compact](hyp:hV) and
[open and closed](hyp:hcl), with [a natural-number block size assigned to each
cell](hyp:n), the [matrix-block span](goal) is the complex linear span of the
indicator-supported matrix units whose row and column indices are below that cell's
block size. -/
-- @node: compactOpenMatrixSpan
noncomputable def compactOpenMatrixSpan (n : ι → ℕ) :
    Submodule ℂ (CompactOperatorFields X) :=
  Submodule.span ℂ (Set.range (fun p : Σ l, Fin (n l) × Fin (n l) ↦
    matrixEntryField (compactOpenIndicatorComplex (V p.1) (hV p.1) (hcl p.1))
      p.2.1 p.2.2))

set_option maxHeartbeats 1000000 in
/-- For compact, open and closed, [pairwise disjoint
cells](hyp:hdis), if [one field belongs to their matrix-block span](hyp:hb) and
[another field belongs to the same span](hyp:hc), then [their product also belongs
to that span](goal). -/
-- @node: compactOpenMatrixSpan_mul_mem
lemma compactOpenMatrixSpan_mul_mem (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V))
    {b c : CompactOperatorFields X}
    (hb : b ∈ compactOpenMatrixSpan V hV hcl n)
    (hc : c ∈ compactOpenMatrixSpan V hV hcl n) :
    b * c ∈ compactOpenMatrixSpan V hV hcl n := by
  classical
  induction hb using Submodule.span_induction generalizing c with
  | mem b hb =>
    obtain ⟨⟨l, i, j⟩, rfl⟩ := hb
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨m, k, r⟩, rfl⟩ := hc
      rw [compactOpen_matrixEntry_mul V hV hcl hdis]
      split_ifs with h
      · obtain ⟨rfl, _⟩ := h
        exact Submodule.subset_span ⟨⟨l, i, r⟩, rfl⟩
      · exact Submodule.zero_mem _
    | zero => simpa only [mul_zero] using (compactOpenMatrixSpan V hV hcl n).zero_mem
    | add c d hc hd ihc ihd =>
      rw [mul_add]
      exact (compactOpenMatrixSpan V hV hcl n).add_mem ihc ihd
    | smul z c hc ih =>
      rw [mul_smul_comm]
      exact (compactOpenMatrixSpan V hV hcl n).smul_mem z ih
  | zero => simpa only [zero_mul] using (compactOpenMatrixSpan V hV hcl n).zero_mem
  | add b d hb hd ihb ihd =>
    rw [add_mul]
    exact (compactOpenMatrixSpan V hV hcl n).add_mem (ihb hc) (ihd hc)
  | smul z b hb ih =>
    rw [smul_mul_assoc]
    exact (compactOpenMatrixSpan V hV hcl n).smul_mem z (ih hc)

set_option maxHeartbeats 1000000 in
/-- For compact, open and closed cells, if [a field belongs
to their matrix-block span](hyp:hb), then [its adjoint also belongs to that span](goal). -/
-- @node: compactOpenMatrixSpan_star_mem
lemma compactOpenMatrixSpan_star_mem (n : ι → ℕ) {b : CompactOperatorFields X}
    (hb : b ∈ compactOpenMatrixSpan V hV hcl n) :
    star b ∈ compactOpenMatrixSpan V hV hcl n := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨l, i, j⟩, rfl⟩ := hb
    rw [matrixEntryField_star, compactOpenIndicatorComplex_star]
    exact Submodule.subset_span ⟨⟨l, j, i⟩, rfl⟩
  | zero => simpa only [star_zero] using (compactOpenMatrixSpan V hV hcl n).zero_mem
  | add b c hb hc ihb ihc =>
    rw [star_add]
    exact (compactOpenMatrixSpan V hV hcl n).add_mem ihb ihc
  | smul z b hb ih =>
    rw [star_smul]
    exact (compactOpenMatrixSpan V hV hcl n).smul_mem (star z) ih

/-- On [a topological space](hyp:X), given [a family of cells](hyp:V) indexed by
[an index type](hyp:ι) that are [compact](hyp:hV),
[open and closed](hyp:hcl), and [pairwise disjoint](hyp:hdis), and [a block size
for each cell](hyp:n), the [matrix-block star subalgebra](goal) consists of the
complex linear span of the indicator-supported matrix units of those sizes, with
the inherited addition, multiplication, scalar multiplication, and adjoint. -/
-- @node: compactOpenMatrixAlgebra
noncomputable def compactOpenMatrixAlgebra (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) :
    NonUnitalStarSubalgebra ℂ (CompactOperatorFields X) where
  carrier := compactOpenMatrixSpan V hV hcl n
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := fun z _ hx ↦ (compactOpenMatrixSpan V hV hcl n).smul_mem z hx
  mul_mem' := compactOpenMatrixSpan_mul_mem V hV hcl n hdis
  star_mem' := compactOpenMatrixSpan_star_mem V hV hcl n

/-- For a finite family of compact, open and closed,
[pairwise disjoint cells](hyp:hdis), [the matrix-block algebra with any prescribed
finite block sizes is finite dimensional over the complex numbers](goal). -/
-- @node: compactOpenMatrixAlgebra_finiteDimensional
lemma compactOpenMatrixAlgebra_finiteDimensional [Fintype ι] (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) :
    FiniteDimensional ℂ (compactOpenMatrixAlgebra V hV hcl n hdis) := by
  change FiniteDimensional ℂ (compactOpenMatrixSpan V hV hcl n)
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- For compact, open and closed, [pairwise disjoint
cells](hyp:hdis), [every scalar multiple of a cell indicator in a matrix entry
whose indices lie within that cell's block belongs to the matrix-block algebra](goal). -/
-- @node: compactOpenMatrixAlgebra_entry_mem
lemma compactOpenMatrixAlgebra_entry_mem (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) (l : ι)
    (i j : Fin (n l)) (z : ℂ) :
    matrixEntryField (z • compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j ∈
      compactOpenMatrixAlgebra V hV hcl n hdis := by
  have heq : matrixEntryField
      (z • compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j =
      z • matrixEntryField (compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j := by
    ext x : 1
    apply Subtype.ext
    change (z * compactOpenIndicatorComplex (V l) (hV l) (hcl l) x) •
      (standardMatrixUnit i j).1 =
      z • (compactOpenIndicatorComplex (V l) (hV l) (hcl l) x •
      (standardMatrixUnit i j).1)
    exact mul_smul _ _ _
  rw [heq]
  exact Submodule.smul_mem (compactOpenMatrixSpan V hV hcl n) z
    (Submodule.subset_span ⟨⟨l, i, j⟩, rfl⟩)

/-- For a finite family of compact, open and closed,
[pairwise disjoint cells](hyp:hdis), [the associated matrix-block algebra is closed
in the uniform operator norm](goal). -/
-- @node: compactOpenMatrixAlgebra_isClosed
lemma compactOpenMatrixAlgebra_isClosed [Fintype ι] (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) :
    IsClosed (compactOpenMatrixAlgebra V hV hcl n hdis : Set (CompactOperatorFields X)) := by
  have := compactOpenMatrixAlgebra_finiteDimensional V hV hcl n hdis
  exact (compactOpenMatrixAlgebra V hV hcl n hdis).toSubmodule.closed_of_finiteDimensional

/-- For compact, open and closed, [pairwise disjoint
cells](hyp:hdis), suppose [the operator field is diagonal with the prescribed rank
function](hyp:ha) and [each cell's block size is at most the rank at every point
of that cell](hyp:hVN). Then [the entire matrix-block algebra is contained in the
hereditary algebra generated by the field](goal). -/
-- @node: compactOpenMatrixAlgebra_le_hereditary
lemma compactOpenMatrixAlgebra_le_hereditary (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (hVN : ∀ l, V l ⊆ {x | n l ≤ w x}) :
    compactOpenMatrixAlgebra V hV hcl n hdis ≤ hereditaryAlgebra a := by
  change compactOpenMatrixSpan V hV hcl n ≤ (hereditaryAlgebra a).toSubmodule
  apply Submodule.span_le.mpr
  rintro b ⟨⟨l, i, j⟩, rfl⟩
  change matrixEntryField _ _ _ ∈ hereditaryAlgebra a
  have hmem := compactOpen_matrixEntry_mem_hereditary w ha (V l) (hV l) (hcl l)
    1 i j (fun x hx ↦ by
      have := hVN l hx
      have := i.isLt
      have := j.isLt
      dsimp at *
      omega)
  simpa only [one_smul] using hmem

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- For finitely many compact, open and closed,
[pairwise disjoint cells](hyp:hdis), suppose [the operator field is diagonal with
the prescribed rank function](hyp:ha) and [each cell's block size does not exceed
the rank anywhere on that cell](hyp:hVN). Then [there exists a finite-dimensional
complex star subalgebra of the field's hereditary algebra containing every scalar
multiple of every cell-supported matrix unit within those block sizes](goal). -/
-- @node: fellOne_finite_cell_subalgebra
lemma fellOne_finite_cell_subalgebra [Fintype ι] (n : ι → ℕ)
    (hdis : Pairwise (Function.onFun Disjoint V)) (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (hVN : ∀ l, V l ⊆ {x | n l ≤ w x}) :
    ∃ B : NonUnitalStarSubalgebra ℂ (hereditaryAlgebra a), FiniteDimensional ℂ B ∧
      ∀ (l : ι) (i j : Fin (n l)) (z : ℂ), ∃ b : B,
        ((b : hereditaryAlgebra a) : CompactOperatorFields X) =
          matrixEntryField (z • compactOpenIndicatorComplex (V l) (hV l) (hcl l)) i j := by
  let D := compactOpenMatrixAlgebra V hV hcl n hdis
  have hD : D ≤ hereditaryAlgebra a :=
    compactOpenMatrixAlgebra_le_hereditary V hV hcl n hdis w ha hVN
  let B := NonUnitalStarSubalgebra.comap
    (NonUnitalStarSubalgebraClass.subtype (hereditaryAlgebra a)) D
  let f : B →ₗ[ℂ] D :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ D :=
    compactOpenMatrixAlgebra_finiteDimensional V hV hcl n hdis
  refine ⟨B, FiniteDimensional.of_injective (K := ℂ) (V := B) (V₂ := D) f ?_, ?_⟩
  · intro b c hbc
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun d : D ↦ (d : CompactOperatorFields X)) hbc
  · intro l i j z
    have hentry := compactOpenMatrixAlgebra_entry_mem V hV hcl n hdis l i j z
    exact ⟨⟨⟨_, hD hentry⟩, hentry⟩, rfl⟩

end Papers.LiminaryCharacterization20261113
