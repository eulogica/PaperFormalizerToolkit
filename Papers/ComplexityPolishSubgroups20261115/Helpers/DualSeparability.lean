module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

/-!
# Separability from a separable actual strong dual

This is a local Hahn–Banach argument. No James result or external mathematical axiom is used.
It can transfer separability of the actual bidual to separability of the actual first dual.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Set TopologicalSpace
open scoped Topology

noncomputable section

theorem separableSpace_of_separable_strongDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)] :
    SeparableSpace X := by
  classical
  let d : ℕ → StrongDual ℝ X := denseSeq (StrongDual ℝ X)
  have hd : DenseRange d := denseRange_denseSeq _
  have hex (n : ℕ) : ∃ x : X, d n = 0 ∨ ‖d n‖ / 2 * ‖x‖ < ‖d n x‖ := by
    by_cases hz : d n = 0
    · exact ⟨0, Or.inl hz⟩
    · have hp : 0 < ‖d n‖ := norm_pos_iff.mpr hz
      obtain ⟨x, hx⟩ := (d n).exists_mul_lt_of_lt_opNorm
        (by positivity : 0 ≤ ‖d n‖ / 2) (half_lt_self hp)
      exact ⟨x, Or.inr hx⟩
  choose x hx using hex
  let T : Submodule ℝ X := Submodule.span ℝ (Set.range x)
  let S : Submodule ℝ X := T.topologicalClosure
  have hxn (n : ℕ) : x n ∈ S :=
    T.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))
  have hclosure : closure (T : Set X) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    by_contra hz
    have hnot : z ∉ (S : Set X) := hz
    obtain ⟨f, u, hfu, huz⟩ := geometric_hahn_banach_closed_point
      S.convex T.isClosed_topologicalClosure hnot
    have hfzero (n : ℕ) : f (x n) = 0 := by
      by_contra hn
      have hbound := hfu (((u + 1) / f (x n)) • x n)
        (S.smul_mem _ (hxn n))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hbound
      linarith
    have hf : f = 0 := by
      by_contra hne
      have hp : 0 < ‖f‖ := norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := hd.exists_dist_lt f (by positivity : 0 < ‖f‖ / 4)
      rw [dist_eq_norm, norm_sub_rev] at hn
      have hreverse := norm_sub_norm_le f (d n)
      rw [norm_sub_rev] at hreverse
      have hdn : d n ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖d n‖)
      have hnorming := (hx n).resolve_left hdn
      have hxpos : 0 < ‖x n‖ := by
        apply norm_pos_iff.mpr
        intro hzero
        simp only [hzero, norm_zero, mul_zero, map_zero, lt_self_iff_false] at hnorming
      have hgap : ‖d n - f‖ < ‖d n‖ / 2 := by linarith
      have hmul := mul_lt_mul_of_pos_right hgap hxpos
      have hupper := (d n - f).le_opNorm (x n)
      simp only [sub_apply, hfzero n, sub_zero] at hupper
      linarith
    have hu := hfu 0 S.zero_mem
    simp only [hf, zero_apply] at hu huz
    linarith
  have hsep : IsSeparable (T : Set X) := (Set.countable_range x).isSeparable.span
  have hc := hsep.closure
  rw [hclosure] at hc
  exact isSeparable_univ_iff.mp hc

set_option pp.explicit true in
#check separableSpace_of_separable_strongDual
#print axioms separableSpace_of_separable_strongDual

end

end Papers.ComplexityPolishSubgroups20261115.James
