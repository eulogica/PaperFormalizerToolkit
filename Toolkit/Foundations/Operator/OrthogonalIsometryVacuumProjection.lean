module

public import Toolkit.Foundations.Operator.OrthogonalIsometryWordVacuum
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The vacuum projection for a countable orthogonal isometry family

The one-letter images form an orthogonal Hilbert sum. The coordinates
of the adjoint of its isometry are the original adjoints. This gives
the strong limit of the range projections and the vacuum complement.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open Filter
open scoped BigOperators ENNReal Topology

variable {I H : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : I → H →L[ℂ] H)
  (hself : ∀ i, (S i).adjoint * S i = 1)
  (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)

local notation "V" => orthogonalIsometryVacuum S
local notation "L2" => HilbertSumL2 I H

def orthogonalIsometryLetter (i : I) : H →ₗᵢ[ℂ] H :=
  orthogonalIsometryWordLinearIsometry S hself [i]

@[simp]
theorem orthogonalIsometryLetter_apply (i : I) (x : H) :
    orthogonalIsometryLetter S hself i x = S i x := by
  change orthogonalIsometryWord S [i] x = S i x
  rw [orthogonalIsometryWord_cons_apply, orthogonalIsometryWord_nil_apply]

include horth in
theorem orthogonalIsometry_letter_orthogonalFamily :
    OrthogonalFamily ℂ (fun _ : I => H) (orthogonalIsometryLetter S hself) := by
  intro i j hij x y
  simp only [orthogonalIsometryLetter_apply, ← ContinuousLinearMap.adjoint_inner_right]
  rw [orthogonalIsometry_adjoint_apply_other S horth hij, inner_zero_right]

/-- The ordered Hilbert sum of the one-letter images inside the ambient space. -/
def orthogonalIsometryLetterSum : L2 →ₗᵢ[ℂ] H :=
  (orthogonalIsometry_letter_orthogonalFamily S hself horth).linearIsometry

theorem orthogonalIsometryLetterSum_adjoint_apply (v : H) (i : I) :
    (orthogonalIsometryLetterSum S hself horth).toContinuousLinearMap.adjoint v i =
      (S i).adjoint v := by
  let F := orthogonalIsometryLetterSum S hself horth
  let T := F.toContinuousLinearMap
  apply ext_inner_left ℂ
  intro x
  calc
    inner ℂ x (T.adjoint v i) =
        inner ℂ (lp.single (E := fun _ : I => H) (2 : ℝ≥0∞) i x) (T.adjoint v) :=
      (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : I => H) i x (T.adjoint v)).symm
    _ = inner ℂ (F (lp.single (E := fun _ : I => H) (2 : ℝ≥0∞) i x)) v :=
      T.adjoint_inner_right _ _
    _ = inner ℂ (S i x) v := by
      change inner ℂ ((orthogonalIsometry_letter_orthogonalFamily S hself horth).linearIsometry
        (lp.single (E := fun _ : I => H) (2 : ℝ≥0∞) i x)) v = _
      rw [OrthogonalFamily.linearIsometry_apply_single, orthogonalIsometryLetter_apply]
    _ = inner ℂ x ((S i).adjoint v) := ((S i).adjoint_inner_right x v).symm

include hself horth in
theorem hasSum_orthogonalIsometryRangeProjection (v : H) :
    HasSum (fun i => S i ((S i).adjoint v)) (v - (V).starProjection v) := by
  let F := orthogonalIsometryLetterSum S hself horth
  let T := F.toContinuousLinearMap
  have hleft (u : L2) : T.adjoint (T u) = u := by
    apply ext_inner_left ℂ
    intro z
    rw [T.adjoint_inner_right]
    exact F.inner_map_map z u
  have hAdj (x : H) (i : I) : T.adjoint x i = (S i).adjoint x :=
    orthogonalIsometryLetterSum_adjoint_apply S hself horth x i
  have hx : v - T (T.adjoint v) ∈ V := by
    apply (mem_orthogonalIsometryVacuum S _).2
    intro i
    rw [map_sub, ← hAdj v i, ← hAdj (T (T.adjoint v)) i, hleft, sub_self]
  have hq : T (T.adjoint v) ∈ (V)ᗮ := by
    intro x hx
    have hx' : T.adjoint x = 0 := by
      apply lp.ext
      funext i
      simp only [hAdj, (mem_orthogonalIsometryVacuum S x).1 hx i, lp.coeFn_zero, Pi.zero_apply]
    rw [← T.adjoint_inner_left, hx', inner_zero_left]
  have hp : (V).starProjection v = v - T (T.adjoint v) :=
    (V).eq_starProjection_of_mem_orthogonal' hx hq (sub_add_cancel _ _).symm
  rw [hp, sub_sub_cancel]
  have h := (orthogonalIsometry_letter_orthogonalFamily S hself horth).hasSum_linearIsometry
    (T.adjoint v)
  have hSumTarget : T (T.adjoint v) =
      (orthogonalIsometry_letter_orthogonalFamily S hself horth).linearIsometry (T.adjoint v) := rfl
  rw [hSumTarget]
  simpa only [orthogonalIsometryLetter_apply, hAdj] using h

theorem tendsto_orthogonalIsometryVacuumProjection
    (S : ℕ → H →L[ℂ] H) (hself : ∀ i, (S i).adjoint * S i = 1)
    (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0) (v : H) :
    Tendsto (fun n : ℕ => v - ∑ i ∈ Finset.range n, S i ((S i).adjoint v)) atTop
      (𝓝 ((orthogonalIsometryVacuum S).starProjection v)) := by
  have hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  simpa only [sub_sub_cancel] using hc.sub
    (hasSum_orthogonalIsometryRangeProjection S hself horth v).tendsto_sum_nat

#print axioms tendsto_orthogonalIsometryVacuumProjection

end Toolkit.Foundations.Operator

