module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Metrizable.Uniformity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal

/-!
  Finite-dimensional normed-domain case of the range/adjoint criterion.

This is a supplementary finite-dimensional packet saved paper-locally.
It is not imported into the aggregate build or counted as a completed claim.
-/

@[expose] public section

theorem continuousLinearMap_range_closed_of_finiteDimensional
    {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    (A : E →L[ℝ] F) : IsClosed (Set.range A) := by
  have hsub : IsClosed (A.toLinearMap.range : Set F) :=
    A.toLinearMap.range.closed_of_finiteDimensional
  have hEq : (A.toLinearMap.range : Set F) = Set.range A := by
    ext y
    rfl
  rw [← hEq]
  exact hsub

theorem continuousLinearMap_finiteDimensional_range_inverse_continuous
    {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    (A : E →L[ℝ] F) (hA : Function.Injective A) :
    ∃ B : A.toLinearMap.range →L[ℝ] E,
      ∀ x, B (A.toLinearMap.rangeRestrict x) = x := by
  let e : E ≃ₗ[ℝ] A.toLinearMap.range := LinearEquiv.ofInjective A.toLinearMap hA
  refine ⟨e.symm.toContinuousLinearMap, ?_⟩
  intro x
  have heval : A.toLinearMap.rangeRestrict x = e x := by
    apply Subtype.ext
    change A x = (LinearEquiv.ofInjective A.toLinearMap hA x : F)
    exact (LinearEquiv.ofInjective_apply (f := A.toLinearMap) (h := hA) x).symm
  rw [heval]
  simp

theorem continuousLinearMap_finiteDimensional_dual_surjective
    {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [PolynormableSpace ℝ F]
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (φ : E →L[ℝ] ℝ) :
    ∃ ψ : F →L[ℝ] ℝ, ψ.comp A = φ := by
  let S : Submodule ℝ F := A.toLinearMap.range
  let e : E ≃ₗ[ℝ] S := LinearEquiv.ofInjective A.toLinearMap hA
  let ar : E →L[ℝ] S := A.toLinearMap.rangeRestrict.toContinuousLinearMap
  let f : S →L[ℝ] ℝ :=
    (φ.toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨ψ, hψ⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range f
  have hfactor : A = S.subtypeL.comp ar := by
    ext x
    rfl
  have hψA : f.comp ar = ψ.comp A := by
    calc
      f.comp ar = (ψ.comp S.subtypeL).comp ar := by rw [hψ]
      _ = ψ.comp (S.subtypeL.comp ar) := by simp [ContinuousLinearMap.comp_assoc]
      _ = ψ.comp A := by rw [hfactor]
  have heval (x : E) : A.toLinearMap.rangeRestrict x = e x := by
    apply Subtype.ext
    change A x = (LinearEquiv.ofInjective A.toLinearMap hA x : F)
    exact (LinearEquiv.ofInjective_apply (f := A.toLinearMap) (h := hA) x).symm
  have hf : f.comp ar = φ := by
    ext x
    change φ (e.symm (A.toLinearMap.rangeRestrict x)) = φ x
    rw [heval x]
    simp
  exact ⟨ψ, hψA.symm.trans hf⟩

namespace WeakStarDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm-bounded part of the weak-star dual used at one successor stage. -/
def bounded (r : ℝ) : Set (WeakDual ℝ E) :=
  {φ | ‖WeakDual.toStrongDual φ‖ ≤ r}

/-- The manuscript's first derived stage, using the weak-star topology on `WeakDual` and
the increasing positive integer balls in the strong dual norm. -/
def first (L : Set (WeakDual ℝ E)) : Set (WeakDual ℝ E) :=
  ⋃ n : ℕ, closure (L ∩ bounded ((n + 1 : ℕ) : ℝ))

/-- The full dual is fixed by one weak-star derived operation: its increasing norm balls
exhaust all continuous linear functionals. -/
theorem first_univ : first (E := E) Set.univ = Set.univ := by
  ext φ
  constructor
  · intro _
    simp
  · intro _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖WeakDual.toStrongDual φ‖
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ n
    change φ ∈ ⋃ n : ℕ, closure (Set.univ ∩ bounded ((n + 1 : ℕ) : ℝ))
    apply Set.mem_iUnion.mpr
    refine ⟨n, subset_closure ?_⟩
    exact ⟨Set.mem_univ φ, (le_of_lt hn).trans hle⟩

/-- The image of the target dual under the adjoint, viewed in the weak-star dual. -/
def adjointImage {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    [PolynormableSpace ℝ F] (A : E →L[ℝ] F) : Set (WeakDual ℝ E) :=
  {φ | ∃ ψ : F →L[ℝ] ℝ, ψ.comp A = WeakDual.toStrongDual φ}

/-- A finite-dimensional continuous linear embedding into a Hausdorff polynormable space
has surjective adjoint on continuous duals. -/
theorem adjointImage_univ {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    [PolynormableSpace ℝ F] [FiniteDimensional ℝ E] (A : E →L[ℝ] F)
    (hA : Function.Injective A) : adjointImage A = Set.univ := by
  ext φ
  constructor
  · intro _
    simp
  · intro _
    obtain ⟨ψ, hψ⟩ := continuousLinearMap_finiteDimensional_dual_surjective A hA
      (WeakDual.toStrongDual φ)
    exact ⟨ψ, hψ⟩

/-- In finite dimension, the adjoint image is the full dual, so its first derived stage
is also the full dual. This is the finite-dimensional case of the manuscript's `ξ = 1`
adjoint condition. -/
theorem adjointImage_first_univ {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    [PolynormableSpace ℝ F] [FiniteDimensional ℝ E] (A : E →L[ℝ] F)
    (hA : Function.Injective A) :
    first (adjointImage A) = Set.univ := by
  rw [adjointImage_univ A hA]
  exact first_univ

abbrev CountableOrdinal := Papers.ComplexityPolishSubgroups20261115.CountableOrdinal

/-- The manuscript's cumulative transfinite operation on the weak-star dual. At zero it is
the initial adjoint image; at each nonzero countable ordinal it is the union of the first
derived stages of all earlier cumulative stages. -/
noncomputable def transfinite (L : Set (WeakDual ℝ E)) :
    CountableOrdinal → Set (WeakDual ℝ E) :=
  WellFoundedLT.fix (α := CountableOrdinal) fun ξ prev =>
    if ξ.val = 0 then L else
      ⋃ ζ : {η : CountableOrdinal // η < ξ}, first (prev ζ.1 ζ.2)

/-- One unfolding of the cumulative operation. -/
theorem transfinite_eq (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal) :
    transfinite (E := E) L ξ =
      if ξ.val = 0 then L else
        ⋃ ζ : {η : CountableOrdinal // η < ξ}, first (transfinite (E := E) L ζ.1) := by
  rw [transfinite, WellFoundedLT.fix_eq]

/-- When the initial set is the whole dual, every countable cumulative stage remains whole.
This handles the limit-stage union as well as the zero stage. -/
theorem transfinite_univ (ξ : CountableOrdinal) :
    transfinite (E := E) Set.univ ξ = Set.univ := by
  refine WellFoundedLT.induction
    (motive := fun ξ => transfinite (E := E) Set.univ ξ = Set.univ) ξ ?_
  intro ξ ih
  rw [transfinite_eq]
  by_cases hzero : ξ.val = 0
  · simp [hzero]
  · rw [if_neg hzero]
    apply Set.eq_univ_iff_forall.mpr
    intro φ
    have hpos : (0 : Ordinal) < ξ.val := by
      change (⊥ : Ordinal) < ξ.val
      apply bot_lt_iff_ne_bot.mpr
      simpa [Ordinal.bot_eq_zero] using hzero
    let zero : CountableOrdinal := ⟨0, by
      exact (zero_lt_one' Ordinal).trans
        (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)⟩
    have hzero_lt : zero < ξ := by
      change (0 : Ordinal) < ξ.val
      exact hpos
    rw [Set.mem_iUnion]
    refine ⟨⟨zero, hzero_lt⟩, ?_⟩
    rw [ih zero hzero_lt]
    rw [first_univ]
    exact Set.mem_univ φ

/-- For finite-dimensional `E`, every countable cumulative derived stage of the adjoint
image is the whole dual. The adjoint itself is already onto, so this includes the zero,
successor, and limit stages in the manuscript's recursion. -/
theorem adjointImage_transfinite_univ {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    [PolynormableSpace ℝ F] [FiniteDimensional ℝ E] (A : E →L[ℝ] F)
    (hA : Function.Injective A) (ξ : CountableOrdinal) :
    transfinite (adjointImage A) ξ = Set.univ := by
  rw [adjointImage_univ A hA]
  exact transfinite_univ ξ

end WeakStarDerivative

/-- Injectivity into a finite-dimensional target forces the domain to be
finite-dimensional. This covers the finite-target exceptional case without any
topological assumptions on the underlying vector spaces. -/
theorem finiteDimensional_domain_of_finiteDimensional_target {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (hA : Function.Injective A) :
    FiniteDimensional ℝ E :=
  FiniteDimensional.of_injective A hA

/-- A finite-dimensional range is in every successor multiplicative Borel level
used by the manuscript, under its metrizable target topology. -/
theorem finiteDimensional_range_isPi_successor {E F : Type*}
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    (A : E →L[ℝ] F)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi F
      (1 + ξ.val + 1) (Set.range A) := by
  letI : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  have hclosed : IsClosed (Set.range A) :=
    continuousLinearMap_range_closed_of_finiteDimensional A
  have hpi : Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi F 1
      (Set.range A) :=
    (Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.isPi_one_iff
      (X := F)).2 hclosed
  have hlevel : (1 : Ordinal) ≤ 1 + ξ.val + 1 := by
    calc
      1 ≤ 1 + ξ.val := by
        simpa using
          (add_le_add_left (bot_le : (⊥ : Ordinal) ≤ ξ.val) (1 : Ordinal))
      _ ≤ (1 + ξ.val) + 1 := le_of_lt (lt_add_one (1 + ξ.val))
  exact Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi.mono
    hpi zero_lt_one hlevel

/-- The submodule range and the subset range have canonically the same relative topology. -/
def finiteDimensional_rangeSubtype_homeomorph_setRange {E F : Type*}
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F]
    (A : E →L[ℝ] F) : A.toLinearMap.range ≃ₜ Set.range A := by
  have hR : (A.toLinearMap.range : Set F) = Set.range A := by
    ext y
    rfl
  exact Homeomorph.setCongr hR

/-- The inverse on the finite-dimensional range has Borel class at most every countable
ordinal. It is represented directly on the manuscript's subset range with its relative topology. -/
theorem finiteDimensional_inverse_borel_at_most {E F : Type*}
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F]
    (A : E →L[ℝ] F) (hA : Function.Injective A)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    ∃ B : Set.range A → E, Continuous B ∧
      (∀ x, B ⟨A x, ⟨x, rfl⟩⟩ = x) ∧
      ∀ C : Set E, IsClosed C →
        Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi
          (Set.range A) (1 + ξ.val) (B ⁻¹' C) := by
  letI : PseudoMetricSpace F := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F
  obtain ⟨B₀, hB₀⟩ := continuousLinearMap_finiteDimensional_range_inverse_continuous A hA
  let e := finiteDimensional_rangeSubtype_homeomorph_setRange A
  let B : Set.range A → E := fun y => B₀ (e.symm y)
  have hBcont : Continuous B := B₀.continuous.comp e.symm.continuous
  have hBinv : ∀ x, B ⟨A x, ⟨x, rfl⟩⟩ = x := by
    intro x
    change B₀ (e.symm ⟨A x, ⟨x, rfl⟩⟩) = x
    have heq : e.symm ⟨A x, ⟨x, rfl⟩⟩ = A.toLinearMap.rangeRestrict x := by
      apply Subtype.ext
      rfl
    rw [heq]
    exact hB₀ x
  refine ⟨B, hBcont, hBinv, ?_⟩
  intro C hC
  have hpre : IsClosed (B ⁻¹' C) := hC.preimage hBcont
  have hpi : Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi
      (Set.range A) 1 (B ⁻¹' C) :=
    (Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.isPi_one_iff
      (X := Set.range A)).2 hpre
  have hlevel : (1 : Ordinal) ≤ 1 + ξ.val := by
    simpa using
      (add_le_add_left (bot_le : (⊥ : Ordinal) ≤ ξ.val) (1 : Ordinal))
  exact Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.IsPi.mono
    hpi zero_lt_one hlevel

#print axioms continuousLinearMap_range_closed_of_finiteDimensional
#print axioms finiteDimensional_domain_of_finiteDimensional_target
#print axioms continuousLinearMap_finiteDimensional_range_inverse_continuous
#print axioms continuousLinearMap_finiteDimensional_dual_surjective
#print axioms WeakStarDerivative.first_univ
#print axioms WeakStarDerivative.adjointImage_univ
#print axioms WeakStarDerivative.adjointImage_first_univ
#print axioms WeakStarDerivative.transfinite_univ
#print axioms finiteDimensional_range_isPi_successor
#print axioms finiteDimensional_rangeSubtype_homeomorph_setRange
#print axioms finiteDimensional_inverse_borel_at_most
#print axioms WeakStarDerivative.adjointImage_transfinite_univ


end
