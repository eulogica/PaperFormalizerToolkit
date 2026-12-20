module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSpace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.DualSeparability
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Exact James source interfaces and local basis/dual bridges

The three needed1951 source interfaces are proposition definitions, not asserted results.
All conversions, canonical closedness and dual-separability transport are proved locally.
The optional1950 shrinking-basis route is not assumed or needed by these proofs.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Set TopologicalSpace
open scoped Topology

noncomputable section

open TopologicalSpace

/-- A countable Schauder basis gives separability over the actual separable scalar field ℝ.
This is a local bridge, not an external James-space assertion. -/
theorem separableSpace_of_schauderBasis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : SchauderBasis ℝ X) : SeparableSpace X := by
  let S : Submodule ℝ X := Submodule.span ℝ (Set.range b)
  have hs : IsSeparable (S : Set X) := (Set.countable_range b).isSeparable.span
  have hd : closure (S : Set X) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    apply mem_closure_of_tendsto (b.tendsto_proj x)
    apply Filter.Eventually.of_forall
    intro n
    change b.proj n x ∈ S
    rw [SchauderBasis.proj_apply]
    exact S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hc := hs.closure
  rw [hd] at hc
  exact isSeparable_univ_iff.mp hc

/-- A weaker existential corollary of the printed coordinate-basis assertion.
PNAS37(1951), Example, printedp176. This definition asserts no result. -/
def JamesBasisStatement : Prop := Nonempty (SchauderBasis ℝ JamesSpace)

/-- The source's actual coordinate-basis assertion, with its positive integer indexing
reindexed by n ↦ n+1. No existence claim is asserted by this definition. -/
def JamesCoordinateBasisStatement : Prop :=
  ∃ b : SchauderBasis ℝ JamesSpace, ∀ (n : ℕ) (k : ℕ+),
    sequence (b n) k = if (k : ℕ) = n + 1 then 1 else 0

theorem basis_of_coordinate_basis (h : JamesCoordinateBasisStatement) : JamesBasisStatement :=
  ⟨h.choose⟩

/-- Literal coordinate-basis content of James1951 p176, using finite partial sums and
positive-index real sequence coordinates. This definition asserts no source theorem. -/
def JamesCanonicalBasisStatement : Prop :=
  ∃ e : ℕ → JamesSpace,
    (∀ (n : ℕ) (k : ℕ+), sequence (e n) k = if (k : ℕ) = n + 1 then 1 else 0) ∧
    ∀ x : JamesSpace, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        sequence x (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) • e n) Filter.atTop (𝓝 x)

set_option backward.isDefEq.respectTransparency false in
/-- The actual continuous coordinate evaluations turn the literal source assertion into
the library's Schauder-basis structure. All topology/biorthogonality bridges are local. -/
theorem coordinate_basis_of_canonical_basis (h : JamesCanonicalBasisStatement) :
    JamesCoordinateBasisStatement := by
  classical
  rcases h with ⟨e, he, hsum⟩
  let b : SchauderBasis ℝ JamesSpace := {
    basis := e
    coord := fun n ↦ coordinateFunctional (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)
    ortho := by
      intro i j
      change sequence (e j) (⟨i + 1, Nat.succ_pos i⟩ : ℕ+) = _
      rw [he j]
      simp [Pi.single_apply]
    expansion := by
      intro x
      change Filter.Tendsto _ (SummationFilter.conditional ℕ).filter (𝓝 x)
      rw [SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
      exact hsum x
  }
  exact ⟨b, he⟩

/-- A weaker existential corollary of the coordinate dual-basis assertion; it is not needed
for the preferred local dual-separability route and remains unregistered.
James1951 Theorem1, pp174–175, applied to the example's verified tail condition on p176.
No basis existence is asserted by this definition. -/
def JamesDualBasisStatement : Prop := Nonempty (SchauderBasis ℝ (StrongDual ℝ JamesSpace))

/-- Candidate input: an abstract linear isometry with the ACTUAL second strong dual.
James1951 Example, pp175–177. It is not the canonical evaluation map. -/
def JamesBidualIsometryStatement : Prop :=
  Nonempty (JamesSpace ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ JamesSpace))

/-- Candidate input: the canonical evaluation image is a maximal proper linear subspace.
James1951 Example statement, p175. This is distinct from the abstract isometry above. -/
def JamesCanonicalMaximalStatement : Prop :=
  IsCoatom (LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap)

/-- Maximal proper linear subspace means the algebraic quotient is one-dimensional.
The actual James source assertion remains an explicit hypothesis here. -/
theorem canonical_defect_finrank_of_maximal (h : JamesCanonicalMaximalStatement) :
    Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace) ⧸
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace).toLinearMap) = 1 :=
  isSimpleModule_iff_finrank_eq_one.mp (isSimpleModule_iff_isCoatom.mpr h)

set_option pp.explicit true in
#print JamesBasisStatement
set_option pp.explicit true in
#print JamesCoordinateBasisStatement
set_option pp.explicit true in
#print JamesCanonicalBasisStatement
set_option pp.explicit true in
#print JamesDualBasisStatement
set_option pp.explicit true in
#print JamesBidualIsometryStatement
set_option pp.explicit true in
#print JamesCanonicalMaximalStatement
#print axioms separableSpace_of_schauderBasis
#print axioms basis_of_coordinate_basis
#print axioms coordinate_basis_of_canonical_basis
#print axioms canonical_defect_finrank_of_maximal

/-- Actual strong-dual transport is contravariant precomposition with an actual continuous
linear equivalence; no Hilbert-space Riesz identification is used. -/
def strongDualCongr {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    StrongDual ℝ E ≃L[ℝ] StrongDual ℝ F :=
  e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual first through fourth duals are separable from the two stated James inputs.
Both literature inputs remain explicit hypotheses in this development lemma. -/
theorem james_duals_separable_of_coordinate_basis_and_bidual
    (hb : JamesCoordinateBasisStatement) (he : JamesBidualIsometryStatement) :
    SeparableSpace JamesSpace ∧ SeparableSpace (StrongDual ℝ JamesSpace) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ JamesSpace)) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace))) ∧
      SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) := by
  rcases hb with ⟨b, _⟩
  have : SeparableSpace JamesSpace := separableSpace_of_schauderBasis b
  rcases he with ⟨e⟩
  have : SeparableSpace (StrongDual ℝ (StrongDual ℝ JamesSpace)) :=
    e.surjective.denseRange.separableSpace e.continuous
  have : SeparableSpace (StrongDual ℝ JamesSpace) :=
    separableSpace_of_separable_strongDual
  let e1 := strongDualCongr (E := JamesSpace)
    (F := StrongDual ℝ (StrongDual ℝ JamesSpace)) e.toContinuousLinearEquiv
  have : SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace))) :=
    e1.surjective.denseRange.separableSpace e1.continuous
  let e2 := strongDualCongr (E := StrongDual ℝ JamesSpace)
    (F := StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace))) e1
  have : SeparableSpace
      (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ JamesSpace)))) :=
    e2.surjective.denseRange.separableSpace e2.continuous
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

set_option maxSynthPendingDepth 8 in
set_option backward.isDefEq.respectTransparency false in
/-- Closedness of the actual canonical image follows locally from completeness/isometry.
Only maximal properness, not closedness, needs the published James input. -/
theorem james_canonical_range_closed :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDual ℝ JamesSpace)) := by
  have hi : Isometry (NormedSpace.inclusionInDoubleDual ℝ JamesSpace) :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := JamesSpace)).isometry
  exact hi.isClosedEmbedding.isClosed_range

#check james_duals_separable_of_coordinate_basis_and_bidual
#print axioms strongDualCongr
#print axioms james_duals_separable_of_coordinate_basis_and_bidual
#print axioms james_canonical_range_closed

end

end Papers.ComplexityPolishSubgroups20261115.James
