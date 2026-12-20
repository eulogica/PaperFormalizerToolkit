module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.James

open Function Set BidualImages
open scoped BigOperators

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

private noncomputable abbrev canonicalRange (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (StrongBidual X) :=
  LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap

private abbrev canonicalQuotient (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  StrongBidual X ⧸ canonicalRange X

private noncomputable def canonicalQuotientMap {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X →L[ℝ] Y) : canonicalQuotient X →ₗ[ℝ] canonicalQuotient Y :=
  (canonicalRange X).liftQ ((canonicalRange Y).mkQ.comp (strongBidualAdjoint f).toLinearMap) (by
    intro z hz
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
    change (canonicalRange Y).mkQ
      (strongBidualAdjoint f (NormedSpace.inclusionInDoubleDual ℝ X x)) = 0
    apply (Submodule.Quotient.mk_eq_zero (canonicalRange Y)).mpr
    refine LinearMap.mem_range.mpr ⟨f x, ?_⟩
    apply DFunLike.ext
    intro φ
    rfl)

private noncomputable def jamesSumInclude (n : ℕ+) : JamesSpace →L[ℝ] jamesDirectSum :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ+ ↦ JamesSpace) 2 n

private noncomputable def jamesSumProject (n : ℕ+) : jamesDirectSum →L[ℝ] JamesSpace :=
  lp.evalCLM ℝ (fun _ : ℕ+ ↦ JamesSpace) 2 n

private theorem jamesSumProject_include (n m : ℕ+) (x : JamesSpace) :
    jamesSumProject n (jamesSumInclude m x) = if n = m then x else 0 := by
  change lp.single (E := fun _ : ℕ+ ↦ JamesSpace) 2 m x n = _
  rw [lp.coeFn_single]
  split
  · rename_i h
    subst m
    exact Pi.single_eq_same _ _
  · rename_i h
    exact Pi.single_eq_of_ne h _

private theorem jamesSumProject_bidual_include (n m : ℕ+) (w : StrongBidual JamesSpace) :
    strongBidualAdjoint (jamesSumProject n) (strongBidualAdjoint (jamesSumInclude m) w) =
      if n = m then w else 0 := by
  by_cases h : n = m
  · subst m
    rw [if_pos rfl]
    apply DFunLike.ext
    intro φ
    have hφ : (φ.comp (jamesSumProject n)).comp (jamesSumInclude n) = φ := by
      ext x
      change φ (jamesSumProject n (jamesSumInclude n x)) = φ x
      rw [jamesSumProject_include, if_pos rfl]
    rw [strongBidualAdjoint_apply, strongBidualAdjoint_apply, hφ]
  · rw [if_neg h]
    apply DFunLike.ext
    intro φ
    have hφ : (φ.comp (jamesSumProject n)).comp (jamesSumInclude m) = 0 := by
      ext x
      change φ (jamesSumProject n (jamesSumInclude m x)) = 0
      rw [jamesSumProject_include, if_neg h, map_zero]
    rw [strongBidualAdjoint_apply, strongBidualAdjoint_apply, hφ, map_zero]
    rfl

private noncomputable def coordinateDefect (w : StrongBidual JamesSpace) (n : ℕ+) :
    canonicalQuotient jamesDirectSum :=
  (canonicalRange jamesDirectSum).mkQ (strongBidualAdjoint (jamesSumInclude n) w)

private theorem project_coordinateDefect (w : StrongBidual JamesSpace) (n m : ℕ+) :
    canonicalQuotientMap (jamesSumProject n) (coordinateDefect w m) =
      if n = m then (canonicalRange JamesSpace).mkQ w else 0 := by
  change (canonicalRange JamesSpace).mkQ
    (strongBidualAdjoint (jamesSumProject n) (strongBidualAdjoint (jamesSumInclude m) w)) = _
  rw [jamesSumProject_bidual_include]
  split
  · rfl
  · exact map_zero _

private theorem coordinateDefects_linearIndependent (w : StrongBidual JamesSpace)
    (hw : w ∉ canonicalRange JamesSpace) : LinearIndependent ℝ (coordinateDefect w) := by
  classical
  have hw' : (canonicalRange JamesSpace).mkQ w ≠ 0 := by
    exact fun h ↦ hw ((Submodule.Quotient.mk_eq_zero (canonicalRange JamesSpace)).mp h)
  apply linearIndependent_iff'.mpr
  intro s a ha n hn
  have h := congrArg (canonicalQuotientMap (jamesSumProject n)) ha
  simp only [map_sum, map_smul, project_coordinateDefect, map_zero] at h
  have hsum : (∑ m ∈ s, a m • (if n = m then (canonicalRange JamesSpace).mkQ w else 0)) =
      a n • (canonicalRange JamesSpace).mkQ w := by
    rw [Finset.sum_eq_single n]
    · rw [if_pos rfl]
    · intro m _ hmn
      rw [if_neg hmn.symm, smul_zero]
    · exact fun hnot ↦ (hnot hn).elim
  rw [hsum] at h
  exact (smul_eq_zero.mp h).resolve_right hw'

/-- A noncanonical vector in the James bidual yields an independent family of
classes in the actual canonical-bidual quotient of the James ℓ₂ sum. -/
theorem jamesDirectSum_independent_bidual_defects :
    ∃ v : ℕ+ → (StrongBidual jamesDirectSum ⧸
        LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ jamesDirectSum).toLinearMap),
      LinearIndependent ℝ v := by
  have h : ∃ w : StrongBidual JamesSpace, w ∉ canonicalRange JamesSpace := by
    by_contra! hall
    exact Literature.jamesCanonicalImageMaximal.ne_top (top_unique fun w _ ↦ hall w)
  obtain ⟨w, hw⟩ := h
  exact ⟨coordinateDefect w, coordinateDefects_linearIndependent w hw⟩

/-- The canonical image of the actual James ℓ₂ sum has infinite codimension
in its strong bidual, as required by Ostrovskii's theorem. -/
theorem jamesDirectSum_not_finiteDimensional_bidual_quotient :
    ¬ FiniteDimensional ℝ (StrongBidual jamesDirectSum ⧸
      LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ jamesDirectSum).toLinearMap) := by
  intro hFinite
  obtain ⟨v, hv⟩ := jamesDirectSum_independent_bidual_defects
  exact Module.Finite.not_linearIndependent_of_infinite v hv

end Papers.ComplexityPolishSubgroups20261115.James
