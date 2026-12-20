module

public import Toolkit.Foundations.Operator.HilbertWordDecomposition
public import Toolkit.Foundations.Operator.L2ProductIndex
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Strong limit of the word creation range projections

The creation ranges are orthogonal and exhaust the nonempty coordinates.
Their finite sums converge on every vector, and subtracting their limit
from the identity gives vacuum compression.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open Filter
open scoped Topology

variable {I H : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L2" => HilbertSumL2
local notation "W" => WordHilbertSum I H
local notation "E₀" => wordEmptyEmbedding (I := I) (H := H)
local notation "E₁" => wordNonemptyEmbedding (I := I) (H := H)

theorem hasSum_wordCreation_rangeProjections (v : W) :
    HasSum (fun i : I => wordCreation i ((wordCreation i).adjoint v))
      (E₁ ((E₁).adjoint v)) := by
  let F : L2 I (L2 (List I) H) ≃ₗᵢ[ℂ] L2 (I × List I) H := l2ProductIndexEquiv
  let u : L2 I (L2 (List I) H) := F.symm ((E₁).adjoint v)
  let T : L2 I (L2 (List I) H) →L[ℂ] W :=
    (E₁).comp F.toLinearIsometry.toContinuousLinearMap
  have hsum := T.hasSum (lp.hasSum_single (p := 2) (by norm_num) u)
  have hlim : T u = E₁ ((E₁).adjoint v) := by
    change E₁ (F (F.symm ((E₁).adjoint v))) = E₁ ((E₁).adjoint v)
    rw [F.apply_symm_apply]
  have hterm :
      (fun i : I => T (lp.single (E := fun _ : I => L2 (List I) H) 2 i (u i))) =
        (fun i : I => wordCreation i ((wordCreation i).adjoint v)) := by
    funext i
    apply lp.ext
    funext w
    change E₁ (F (lp.single (E := fun _ : I => L2 (List I) H) 2 i (u i))) w =
      wordCreation i ((wordCreation i).adjoint v) w
    cases w with
    | nil =>
      rw [wordNonemptyEmbedding_apply_nil]
      symm
      exact l2Extend_apply_outside (wordPrefix i) _ (by
        rintro ⟨z, hz⟩
        exact List.cons_ne_nil i z hz)
    | cons j w =>
      rw [wordNonemptyEmbedding_apply_cons]
      change (lp.single (E := fun _ : I => L2 (List I) H) 2 i (u i)) j w =
        wordCreation i ((wordCreation i).adjoint v) (j :: w)
      by_cases h : j = i
      · subst j
        rw [lp.single_apply_self, wordCreation_apply_prefix, wordCreation_adjoint_apply]
        exact (l2ProductIndexEquiv_symm_apply ((E₁).adjoint v) i w).trans
          (wordNonemptyEmbedding_adjoint_apply v (i, w))
      · simp only [lp.single_apply_ne (E := fun _ : I => L2 (List I) H) 2 i (u i) h,
          lp.coeFn_zero, Pi.zero_apply, wordCreation_apply_other_prefix (Ne.symm h)]
  rw [hterm, hlim] at hsum
  exact hsum

theorem tendsto_wordVacuum_projection (v : WordHilbertSum ℕ H) :
    Tendsto (fun n : ℕ => v - ∑ i ∈ Finset.range n,
      wordCreation i ((wordCreation i).adjoint v)) atTop
      (𝓝 (wordEmptyEmbedding ((wordEmptyEmbedding (I := ℕ) (H := H)).adjoint v))) := by
  have hconst : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have h := hconst.sub (hasSum_wordCreation_rangeProjections v).tendsto_sum_nat
  have hdecomp := word_vacuum_nonempty_decomposition v
  have hsub : v - wordNonemptyEmbedding ((wordNonemptyEmbedding (I := ℕ) (H := H)).adjoint v) =
      wordEmptyEmbedding ((wordEmptyEmbedding (I := ℕ) (H := H)).adjoint v) :=
    (eq_sub_of_add_eq hdecomp).symm
  simpa only [hsub] using h

#print axioms tendsto_wordVacuum_projection

end Toolkit.Foundations.Operator

