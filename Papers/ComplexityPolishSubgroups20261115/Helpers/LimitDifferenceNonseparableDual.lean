module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceClosedL1

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set TopologicalSpace

noncomputable section

private def boolCoordinate (b : ℕ → Bool) (n : ℕ) : StrongDual ℝ ℝ :=
  if b n then ContinuousLinearMap.id ℝ ℝ else 0

private theorem norm_boolCoordinate_le (b : ℕ → Bool) (n : ℕ) :
    ‖boolCoordinate b n‖ ≤ 1 := by
  unfold boolCoordinate
  split
  · exact ContinuousLinearMap.norm_id_le
  · simp

private def scalarBooleanFunctional (b : ℕ → Bool) : StrongDual ℝ ScalarL1 :=
  limitHyperplaneSeriesFunctional (boolCoordinate b) (norm_boolCoordinate_le b)

private theorem scalarBooleanFunctional_eval (b : ℕ → Bool) (n : ℕ) :
    scalarBooleanFunctional b (lp.single 1 n 1) = if b n then 1 else 0 := by
  rw [scalarBooleanFunctional, limitHyperplaneSeriesFunctional_single]
  simp only [boolCoordinate]
  split <;> rfl

private theorem scalarBooleanFunctional_separated {b c : ℕ → Bool} (h : b ≠ c) :
    1 ≤ dist (scalarBooleanFunctional b) (scalarBooleanFunctional c) := by
  obtain ⟨n, hn⟩ : ∃ n, b n ≠ c n := by
    by_contra! hAll
    exact h (funext hAll)
  let x : ScalarL1 := lp.single 1 n 1
  have hx : ‖x‖ = 1 := by
    rw [show x = lp.single 1 n 1 from rfl, lp.norm_single (by norm_num), norm_one]
  have hVal : ‖(scalarBooleanFunctional b - scalarBooleanFunctional c) x‖ = 1 := by
    change ‖scalarBooleanFunctional b (lp.single 1 n 1) -
      scalarBooleanFunctional c (lp.single 1 n 1)‖ = 1
    rw [scalarBooleanFunctional_eval, scalarBooleanFunctional_eval]
    cases hb : b n <;> cases hc : c n <;> simp_all
  have hBound := (scalarBooleanFunctional b - scalarBooleanFunctional c).le_opNorm x
  rw [hVal, hx, mul_one] at hBound
  rwa [dist_eq_norm]

private theorem not_countable_booleanSequences : ¬ Countable (ℕ → Bool) := by
  intro h
  let : Countable (ℕ → Bool) := h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun i ↦ !(g i i))
  have hContra := congrFun hn n
  cases hv : g n n <;> simp [hv] at hContra

/-- An uncountable family of uniformly separated binary-coordinate functionals
proves that the norm dual of real ℓ₁ is nonseparable. -/
theorem not_separableSpace_scalarL1_dual : ¬ SeparableSpace (StrongDual ℝ ScalarL1) := by
  intro h
  let : SeparableSpace (StrongDual ℝ ScalarL1) := h
  let R := range scalarBooleanFunctional
  let : DiscreteTopology R := DiscreteTopology.of_forall_le_dist (r := 1) zero_lt_one (by
    intro x y hxy
    obtain ⟨b, hb⟩ := x.property
    obtain ⟨c, hc⟩ := y.property
    have hbc : b ≠ c := by
      intro he
      exact hxy (Subtype.ext (hb.symm.trans ((congrArg scalarBooleanFunctional he).trans hc)))
    change 1 ≤ dist x.val y.val
    rw [← hb, ← hc]
    exact scalarBooleanFunctional_separated hbc)
  let : Countable R := separableSpace_iff_countable.mp inferInstance
  apply not_countable_booleanSequences
  let e (b : ℕ → Bool) : R := ⟨scalarBooleanFunctional b, mem_range_self b⟩
  suffices hE : Function.Injective e from hE.countable
  intro b c he
  by_contra hbc
  have hEq : scalarBooleanFunctional b = scalarBooleanFunctional c := congrArg Subtype.val he
  have hDist := scalarBooleanFunctional_separated hbc
  rw [hEq, dist_self] at hDist
  norm_num at hDist

/-- A continuous copy of scalar ℓ₁ on a subspace forces ambient dual nonseparability
by Hahn–Banach and the continuous restriction map. -/
theorem not_separableSpace_dual_of_scalarL1_copy {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (L : Submodule ℝ X) (e : ScalarL1 ≃L[ℝ] L) :
    ¬ SeparableSpace (StrongDual ℝ X) := by
  intro h
  let : SeparableSpace (StrongDual ℝ X) := h
  let i := L.subtypeL.comp e.toContinuousLinearMap
  let R : StrongDual ℝ X →L[ℝ] StrongDual ℝ ScalarL1 :=
    (ContinuousLinearMap.compL ℝ ScalarL1 X ℝ).flip i
  have hR : Function.Surjective R := by
    intro f
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq L (f.comp e.symm.toContinuousLinearMap)
    refine ⟨g, ?_⟩
    ext x
    change g (e x).val = f x
    rw [hg]
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  exact not_separableSpace_scalarL1_dual (hR.denseRange.separableSpace R.continuous)

/-- A countable dense sequence in a real norm dual detects a countable dense
linear span in the predual. -/
theorem separableSpace_of_separable_realDual (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeparableSpace (StrongDual ℝ Y)] : SeparableSpace Y := by
  classical
  have hWitness (f : StrongDual ℝ Y) : ∃ y : Y, ‖y‖ ≤ 1 ∧ ‖f‖ / 2 ≤ ‖f y‖ := by
    by_cases hf : ‖f‖ = 0
    · exact ⟨0, by norm_num, by simp [hf]⟩
    by_contra! h
    have hNorm := ContinuousLinearMap.opNorm_le_of_unit_norm (f := f) (C := ‖f‖ / 2)
      (by positivity) (fun y hy ↦ (h y hy.le).le)
    exact (not_le_of_gt (half_lt_self ((norm_nonneg _).lt_of_ne' hf))) hNorm
  let d := denseSeq (StrongDual ℝ Y)
  choose x hx hLower using fun n : ℕ ↦ hWitness (d n)
  let L := Submodule.span ℝ (range x)
  let V := L.topologicalClosure
  have hV : V = ⊤ := by
    by_contra hTop
    have hExists : ∃ y, y ∉ V := by
      by_contra! h
      exact hTop (eq_top_iff.mpr fun y _ ↦ h y)
    obtain ⟨y, hy⟩ := hExists
    let : IsClosed (V : Set Y) := L.isClosed_topologicalClosure
    have hq : V.mkQL y ≠ 0 := by
      intro h
      exact hy ((Submodule.Quotient.mk_eq_zero V).mp h)
    obtain ⟨g₀, _, hg₀⟩ := exists_dual_vector ℝ (V.mkQL y) (norm_ne_zero_iff.mpr hq)
    let g := g₀.comp V.mkQL
    have hg : g ≠ 0 := by
      intro he
      have hz : g y = 0 := by rw [he]; rfl
      change g₀ (V.mkQL y) = 0 at hz
      rw [hg₀] at hz
      exact (norm_ne_zero_iff.mpr hq) hz
    have hG : 0 < ‖g‖ := norm_pos_iff.mpr hg
    obtain ⟨_, ⟨n, rfl⟩, hDist⟩ :=
      Metric.mem_closure_iff.mp (denseRange_denseSeq (StrongDual ℝ Y) g) (‖g‖ / 4) (by positivity)
    have hApprox : ‖g - d n‖ < ‖g‖ / 4 := by
      simpa only [dist_eq_norm] using hDist
    have hxV : x n ∈ V := L.le_topologicalClosure (Submodule.subset_span (mem_range_self n))
    have hgZero : g (x n) = 0 := by
      change g₀ (V.mkQL (x n)) = 0
      rw [show V.mkQL (x n) = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hxV, map_zero]
    have hEval : ‖d n (x n)‖ ≤ ‖g - d n‖ := calc
      ‖d n (x n)‖ = ‖(d n - g) (x n)‖ := by
        rw [sub_apply, hgZero, sub_zero]
      _ ≤ ‖d n - g‖ * ‖x n‖ := (d n - g).le_opNorm _
      _ ≤ ‖g - d n‖ := by
        rw [norm_sub_rev g (d n)]
        exact mul_le_of_le_one_right (norm_nonneg _) (hx n)
    have hTri : ‖g‖ ≤ ‖g - d n‖ + ‖d n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (g - d n) (d n)
    linarith [hLower n]
  have hSep : IsSeparable (V : Set Y) := (countable_range x).isSeparable.span.closure
  rw [hV] at hSep
  exact isSeparable_univ_iff.mp hSep

namespace CofinalAssembly

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)
  (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)

include hu in
/-- The norm dual and bidual of the actual cofinal norming hyperplane are nonseparable. -/
theorem normingHyperplane_nonseparable_dual_and_bidual (H : A.NormingHyperplane u) :
    let X := (limitHyperplaneSeriesFunctional H.coordinate H.coordinateBound).ker
    (¬ SeparableSpace (StrongDual ℝ X)) ∧
      (¬ SeparableSpace (StrongDual ℝ (StrongDual ℝ X))) := by
  let X := (limitHyperplaneSeriesFunctional H.coordinate H.coordinateBound).ker
  obtain ⟨L, _, ⟨e⟩⟩ := A.normingHyperplane_contains_closedL1 u hu H
  have hD : ¬ SeparableSpace (StrongDual ℝ X) := not_separableSpace_dual_of_scalarL1_copy L e
  refine ⟨hD, fun hDD ↦ ?_⟩
  let : SeparableSpace (StrongDual ℝ (StrongDual ℝ X)) := hDD
  exact hD (separableSpace_of_separable_realDual (StrongDual ℝ X))

/-- The actual chosen assembly hyperplane has a closed ℓ₁ copy and both of its
first two norm duals are nonseparable. -/
theorem assemblyHyperplane_closedL1_nonseparable_duals
    (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1) :
    let H := A.assemblyHyperplane u hu
    let X := (limitHyperplaneSeriesFunctional H.coordinate H.coordinateBound).ker
    (∃ L : Submodule ℝ X, IsClosed (L : Set X) ∧ Nonempty (ScalarL1 ≃L[ℝ] L)) ∧
      (¬ SeparableSpace (StrongDual ℝ X)) ∧
      (¬ SeparableSpace (StrongDual ℝ (StrongDual ℝ X))) :=
  ⟨A.normingHyperplane_contains_closedL1 u hu (A.assemblyHyperplane u hu),
    A.normingHyperplane_nonseparable_dual_and_bidual u hu (A.assemblyHyperplane u hu)⟩

end CofinalAssembly

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
