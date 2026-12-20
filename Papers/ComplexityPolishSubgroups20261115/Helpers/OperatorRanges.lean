module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesPublishedInputs
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Analysis.Normed.Group.Submodule
public import Papers.ComplexityPolishSubgroups20261115.Foundations.SRC005FiniteDimensional
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.IsWeak
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences

/-!
# The James-space seed domain

The seed domain is the positive-integer indexed Banach ℓ₂ sum of the actual cyclic-norm
James space. The imported modules prove its literal sequence-carrier and cyclic-norm
correspondence, and provide the separately registered James inputs and their checked consumers.
Dual identifications of this ℓ₂ sum, separability of its fourth dual, independent summand
defects, and the nuclear seed with its rank bounds are separate proof obligations.
-/

@[expose] public section

namespace WeakStarDerivative

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm ball in the weak dual is the pullback of the corresponding strong-dual ball. -/
lemma bounded_eq_preimage_closedBall (R : ℝ) :
    bounded (E := E) R =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := by
  ext φ
  simp [bounded, Metric.mem_closedBall, dist_zero_right]

/-- Banach–Alaoglu compactness for a norm ball viewed in the weak-star dual topology. -/
lemma compact_bounded (R : ℝ) : IsCompact (bounded (E := E) R) := by
  rw [bounded_eq_preimage_closedBall]
  exact WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := E) 0 R

/-- The norm balls are weak-star closed. -/
lemma closed_bounded (R : ℝ) : IsClosed (bounded (E := E) R) := by
  rw [bounded_eq_preimage_closedBall]
  exact WeakDual.isClosed_closedBall (𝕜 := ℝ) (E := E) 0 R

/-- Points obtained as limits of sequences from a set in the weak-star dual. -/
def sequentialClosure (L : Set (WeakDual ℝ E)) : Set (WeakDual ℝ E) :=
  {φ | ∃ u : ℕ → WeakDual ℝ E, (∀ n, u n ∈ L) ∧ Tendsto u atTop (𝓝 φ)}

/-- For a separable Banach predual, bounded weak-star closure is sequential closure.

The forward implication uses Banach–Alaoglu and metrizability of each compact dual ball.
Conversely, a weak-star convergent sequence is pointwise bounded; the uniform boundedness
principle makes it norm bounded, so one of the integer-radius balls contains the sequence. -/
theorem first_eq_sequentialClosure [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (L : Set (WeakDual ℝ E)) :
    first (E := E) L = sequentialClosure (E := E) L := by
  ext φ
  constructor
  · intro hφ
    rcases Set.mem_iUnion.mp hφ with ⟨n, hφ⟩
    let R : ℝ := ((n + 1 : ℕ) : ℝ)
    have hsub : L ∩ bounded (E := E) R ⊆ bounded (E := E) R := by
      intro x hx
      exact hx.2
    have hφB : φ ∈ bounded (E := E) R :=
      (closure_minimal hsub (closed_bounded (E := E) R)) hφ
    let B := {x : WeakDual ℝ E // x ∈ bounded (E := E) R}
    let S : Set B := {x | (x : WeakDual ℝ E) ∈ L}
    have himage : (Subtype.val '' S : Set (WeakDual ℝ E)) =
        L ∩ bounded (E := E) R := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hxL, hxB⟩
        exact ⟨⟨x, hxB⟩, hxL, rfl⟩
    have hclosureS : (⟨φ, hφB⟩ : B) ∈ closure S := by
      rw [closure_subtype, himage]
      exact hφ
    haveI : TopologicalSpace.MetrizableSpace B :=
      WeakDual.metrizable_of_isCompact ℝ E (bounded (E := E) R)
        (compact_bounded (E := E) R)
    obtain ⟨v, hv, hvlim⟩ := (mem_closure_iff_seq_limit).mp hclosureS
    refine ⟨fun k => (v k : WeakDual ℝ E), ?_, ?_⟩
    · intro k
      exact hv k
    · change Tendsto (Subtype.val ∘ v) atTop (𝓝 φ)
      exact continuous_subtype_val.continuousAt.tendsto.comp hvlim
  · intro hφ
    rcases hφ with ⟨u, huL, huφ⟩
    have h_vN : Bornology.IsVonNBounded ℝ (Set.range u) :=
      huφ.isVonNBounded_range ℝ
    have hbounded : Bornology.IsBounded (Set.range u) :=
      (WeakDual.isBounded_iff_isVonNBounded (𝕜 := ℝ) (E := E)).2 h_vN
    have himage : StrongDual.toWeakDual ⁻¹' Set.range u =
        Set.range (fun k => WeakDual.toStrongDual (u k)) := by
      ext ψ
      simp only [Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h := congrArg WeakDual.toStrongDual hk
        simpa using h
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h := congrArg StrongDual.toWeakDual hk
        simpa using h
    have hstrong : Bornology.IsBounded (Set.range (fun k => WeakDual.toStrongDual (u k))) := by
      rw [← himage]
      exact (WeakDual.isBounded_toWeakDual_preimage_iff_isBounded
        (𝕜 := ℝ) (E := E)).2 hbounded
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hstrong
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hncast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ n
    have hCr : C ≤ ((n + 1 : ℕ) : ℝ) := (le_of_lt hn).trans hncast
    let R : ℝ := ((n + 1 : ℕ) : ℝ)
    have hbound (k : ℕ) : u k ∈ bounded (E := E) R := by
      exact (hC (WeakDual.toStrongDual (u k)) ⟨k, rfl⟩).trans hCr
    have huT (k : ℕ) : u k ∈ L ∩ bounded (E := E) R :=
      ⟨huL k, hbound k⟩
    have hφclosure : φ ∈ closure (L ∩ bounded (E := E) R) :=
      isClosed_closure.mem_of_tendsto huφ
        (Filter.Eventually.of_forall fun k => subset_closure (huT k))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change φ ∈ closure (L ∩ bounded (E := E) ((n + 1 : ℕ) : ℝ))
    exact hφclosure

/-- The source-style weak-star hierarchy obtained by taking sequential closures.

This is the weak-star encoding of the displayed cumulative recursion. Its identification with
Saint-Raymond's pulled-back linear-class carrier is a separate statement/proof correspondence. -/
noncomputable def sourceStyleTransfinite (L : Set (WeakDual ℝ E)) :
    CountableOrdinal → Set (WeakDual ℝ E) :=
  WellFoundedLT.fix (α := CountableOrdinal) fun ξ prev =>
    if ξ.val = 0 then L else
      ⋃ ζ : {η : CountableOrdinal // η < ξ}, sequentialClosure (prev ζ.1 ζ.2)

/-- One unfolding of the source-style sequential hierarchy. -/
theorem sourceStyleTransfinite_eq (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal) :
    sourceStyleTransfinite (E := E) L ξ =
      if ξ.val = 0 then L else
        ⋃ ζ : {η : CountableOrdinal // η < ξ},
          sequentialClosure (sourceStyleTransfinite (E := E) L ζ.1) := by
  rw [sourceStyleTransfinite, WellFoundedLT.fix_eq]

/-- The source-style sequence recursion agrees with the bounded weak-star recursion in the
project for separable Banach preduals. This is the ordinal-recursion bridge only; it does not
identify the source paper's pulled-back linear-class carrier with the initial set `L`. -/
theorem sourceStyleTransfinite_eq_transfinite [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (L : Set (WeakDual ℝ E))
    (ξ : CountableOrdinal) :
    sourceStyleTransfinite (E := E) L ξ = transfinite L ξ := by
  refine WellFoundedLT.induction
    (motive := fun ξ => sourceStyleTransfinite (E := E) L ξ = transfinite L ξ)
    ξ ?_
  intro ξ ih
  rw [sourceStyleTransfinite_eq, transfinite_eq]
  by_cases hzero : ξ.val = 0
  · simp [hzero]
  · simp only [if_neg hzero]
    ext φ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ζ, hφ⟩
      refine ⟨ζ, ?_⟩
      rw [ih ζ.1 ζ.2] at hφ
      exact (first_eq_sequentialClosure (E := E) (L := transfinite L ζ.1)).symm ▸ hφ
    · rintro ⟨ζ, hφ⟩
      refine ⟨ζ, ?_⟩
      rw [ih ζ.1 ζ.2]
      exact (first_eq_sequentialClosure (E := E) (L := transfinite L ζ.1)) ▸ hφ

/-- The weak-star dual image obtained by pulling continuous linear functionals on the actual
operator range, with its inherited subspace topology, back to the Banach domain. -/
def rangeContinuousDualPullback {F : Type*} [AddCommGroup F] [TopologicalSpace F]
    [Module ℝ F] (A : E →L[ℝ] F) : Set (WeakDual ℝ E) :=
  {φ | ∃ f : (LinearMap.range A.toLinearMap) →L[ℝ] ℝ,
    f.comp A.rangeRestrict = WeakDual.toStrongDual φ}

/-- For a polynormable ambient target, every continuous linear form on `range A` extends to the
ambient space. Thus its pullback is exactly the adjoint image `A*(F*)`. This is the local
initial-carrier bridge; identifying it with the published source's `L₀` still requires the
independent source-definition/index correspondence. -/
theorem rangeContinuousDualPullback_eq_adjointImage {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [Module ℝ F]
    [ContinuousSMul ℝ F] [T2Space F] [PolynormableSpace ℝ F]
    (A : E →L[ℝ] F) :
    rangeContinuousDualPullback A = adjointImage A := by
  let S : Submodule ℝ F := LinearMap.range A.toLinearMap
  let r : E →L[ℝ] S := A.rangeRestrict
  have hfactor : A = S.subtypeL.comp r := by
    ext x
    rfl
  ext φ
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨ψExt, hExt⟩ := StrongDual.exists_extension S f
    have hrestrict : ψExt.comp S.subtypeL = f := by
      ext x
      exact hExt x
    refine ⟨ψExt, ?_⟩
    calc
      ψExt.comp A = ψExt.comp (S.subtypeL.comp r) := by rw [hfactor]
      _ = (ψExt.comp S.subtypeL).comp r := by simp [ContinuousLinearMap.comp_assoc]
      _ = f.comp r := by rw [hrestrict]
      _ = WeakDual.toStrongDual φ := hf
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp S.subtypeL, ?_⟩
    calc
      (ψ.comp S.subtypeL).comp r = ψ.comp (S.subtypeL.comp r) := by
        simp [ContinuousLinearMap.comp_assoc]
      _ = ψ.comp A := by rw [← hfactor]
      _ = WeakDual.toStrongDual φ := hψ

/-- The sequential closure contains its base set. -/
lemma subset_sequentialClosure_self (L : Set (WeakDual ℝ E)) :
    L ⊆ sequentialClosure (E := E) L := by
  intro φ hφ
  exact ⟨fun _ => φ, fun _ => hφ, tendsto_const_nhds⟩

/-- Sequential closure is monotone with respect to inclusion of its source sets. -/
lemma sequentialClosure_mono {L K : Set (WeakDual ℝ E)} (hLK : L ⊆ K) :
    sequentialClosure (E := E) L ⊆ sequentialClosure (E := E) K := by
  rintro φ ⟨u, hu, hlim⟩
  exact ⟨u, fun n => hLK (hu n), hlim⟩

/-- The source-style cumulative sequential hierarchy is increasing in its ordinal index. -/
theorem sourceStyleTransfinite_mono (L : Set (WeakDual ℝ E))
    {ξ η : CountableOrdinal} (hξη : ξ ≤ η) :
    sourceStyleTransfinite (E := E) L ξ ⊆
      sourceStyleTransfinite (E := E) L η := by
  by_cases hEq : ξ = η
  · subst η
    exact Set.Subset.rfl
  · have hlt : ξ < η := lt_of_le_of_ne hξη hEq
    intro φ hφ
    rw [sourceStyleTransfinite_eq (E := E) L η]
    have hη0 : η.val ≠ 0 := by
      intro hzero
      have hbad : ξ.val < 0 := by
        have hltVal : ξ.val < η.val := hlt
        rw [hzero] at hltVal
        exact hltVal
      exact (not_lt_of_ge (bot_le : (⊥ : Ordinal) ≤ ξ.val)) hbad
    simp only [if_neg hη0]
    exact Set.mem_iUnion.mpr
      ⟨⟨ξ, hlt⟩, subset_sequentialClosure_self (E := E) _ hφ⟩

/-- At a successor, this cumulative sequential recursion reduces to one sequential closure.
This is a statement about the local weak-star encoding only; it does not identify its stages
with Saint-Raymond's published `Lξ` carriers. -/
theorem sourceStyleTransfinite_succ (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal) :
    sourceStyleTransfinite (E := E) L
      (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) =
    sequentialClosure (E := E) (sourceStyleTransfinite (E := E) L ξ) := by
  rw [sourceStyleTransfinite_eq (E := E) L
    (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ)]
  have hne :
      (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val ≠ 0 := by
    simp [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val]
  rw [if_neg hne]
  ext φ
  constructor
  · intro hφ
    rcases Set.mem_iUnion.mp hφ with ⟨ζ, hφζ⟩
    have hζval : ζ.1.val <
        (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val := ζ.2
    rw [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val] at hζval
    have hζle : ζ.1 ≤ ξ := by
      change ζ.1.val ≤ ξ.val
      exact Order.lt_add_one_iff.mp hζval
    exact sequentialClosure_mono
      (sourceStyleTransfinite_mono (E := E) L hζle) hφζ
  · intro hφ
    have hξ : ξ <
        Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ := by
      change ξ.val <
        (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val
      rw [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val]
      exact Order.lt_add_one_iff.mpr le_rfl
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, hφ⟩

end WeakStarDerivative

namespace Papers.ComplexityPolishSubgroups20261115

noncomputable section

/-- The seed's Banach direct sum, using the published cyclic norm on every James summand. -/
-- @node: def:james-direct-sum
def jamesDirectSum : Type :=
  lp (fun _ : ℕ+ ↦ James.JamesSpace) 2 -- @realizes E(positive-integer ℓ₂ sum)
  -- @realizes J(actual James.JamesSpace with its proved cyclic supremum norm)
  -- @realizes n(positive integer indexing the James summands)
  -- @realizes \mathbb N(positive integers, represented by PNat)

instance : NormedAddCommGroup jamesDirectSum :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ+ ↦ James.JamesSpace) 2))

instance : NormedSpace ℝ jamesDirectSum :=
  inferInstanceAs (NormedSpace ℝ (lp (fun _ : ℕ+ ↦ James.JamesSpace) 2))

instance : CompleteSpace jamesDirectSum :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ+ ↦ James.JamesSpace) 2))
namespace CanonicalModels

variable {E F : Type*}
variable [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
variable [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
variable [ContinuousAdd F] [ContinuousConstSMul ℝ F]

/-- The zero-index model space is the closure of the range of the given operator. -/
def zeroIndexModelSpace (A : E →L[ℝ] F) : Submodule ℝ F :=
  (LinearMap.range A.toLinearMap).topologicalClosure

/-- The dense inclusion of the operator's range into its closed range closure. -/
def rangeIntoClosure (S : Submodule ℝ F) : S →L[ℝ] S.topologicalClosure :=
  S.subtypeL.codRestrict S.topologicalClosure fun x =>
    Submodule.le_topologicalClosure S x.property

/-- The zero-index map into the closure of the range. -/
def zeroIndexR (A : E →L[ℝ] F) : E →L[ℝ] zeroIndexModelSpace A :=
  rangeIntoClosure (LinearMap.range A.toLinearMap) ∘L A.rangeRestrict

/-- The zero-index map from the closed range model into the original target. -/
def zeroIndexV (A : E →L[ℝ] F) : zeroIndexModelSpace A →L[ℝ] F :=
  (zeroIndexModelSpace A).subtypeL

theorem rangeIntoClosure_denseRange (S : Submodule ℝ F) :
    DenseRange (rangeIntoClosure S) := by
  change DenseRange (Set.inclusion (Submodule.le_topologicalClosure S))
  rw [denseRange_inclusion_iff (Submodule.le_topologicalClosure S)]
  simp only [Submodule.topologicalClosure_coe, subset_rfl]

theorem zeroIndexR_denseRange (A : E →L[ℝ] F) : DenseRange (zeroIndexR A) := by
  have hsurj : Function.Surjective A.rangeRestrict := by
    intro y
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    exact Subtype.ext hx
  exact (rangeIntoClosure_denseRange (LinearMap.range A.toLinearMap)).comp
    hsurj.denseRange (rangeIntoClosure (LinearMap.range A.toLinearMap)).continuous

theorem zeroIndex_factorization (A : E →L[ℝ] F) :
    zeroIndexV A ∘L zeroIndexR A = A := by
  ext x
  rfl

theorem zeroIndexV_injective (A : E →L[ℝ] F) :
    Function.Injective (zeroIndexV A) := by
  intro x y h
  exact Subtype.ext h

theorem zeroIndexR_injective (A : E →L[ℝ] F) (hA : Function.Injective A) :
    Function.Injective (zeroIndexR A) := by
  intro x y h
  apply hA
  have hv := congrArg (zeroIndexV A) h
  simpa only [← ContinuousLinearMap.comp_apply, zeroIndex_factorization] using hv


/-- The image of the zero-index inclusion is exactly the closed range model. -/
theorem zeroIndexV_range_eq (A : E →L[ℝ] F) :
    Set.range (zeroIndexV A) = (zeroIndexModelSpace A : Set F) := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact x.property
  · intro hy
    refine ⟨⟨y, hy⟩, ?_⟩
    rfl

/-- The closed-range model and the actual range of its inclusion have the same relative
subspace topology. -/
def zeroIndexVRangeHomeomorph (A : E →L[ℝ] F) :
    zeroIndexModelSpace A ≃ₜ Set.range (zeroIndexV A) :=
  (Homeomorph.setCongr (zeroIndexV_range_eq A)).symm

/-- The inverse of the zero-index inclusion, defined on its actual subset range. -/
def zeroIndexVInverse (A : E →L[ℝ] F) :
    Set.range (zeroIndexV A) → zeroIndexModelSpace A :=
  (zeroIndexVRangeHomeomorph A).symm

/-- The zero-index inverse is continuous for the relative topology on the range. -/
theorem zeroIndexVInverse_continuous (A : E →L[ℝ] F) :
    Continuous (zeroIndexVInverse A) :=
  (zeroIndexVRangeHomeomorph A).symm.continuous

/-- The inverse of `v₀` has Borel class at most zero, in the manuscript's exact
closed-preimage `Π⁰₁` formulation. -/
theorem zeroIndexV_inverseClassLE (A : E →L[ℝ] F) :
    InverseBorelClassLE (A := zeroIndexV A) (zeroIndexVInverse A)
      CountableOrdinal.zero :=
  inverseBorelClassLE_zero_of_continuous (zeroIndexVInverse A)
    (zeroIndexVInverse_continuous A)

/-- The zero-index model is a separable Fréchet space in the inherited closed-subspace
  topology: polynormability is inherited by submodules, and Polishness by closed subsets. -/
theorem zeroIndexModelSpace_frechetData [PolynormableSpace ℝ F] [PolishSpace F]
    (A : E →L[ℝ] F) :
    PolynormableSpace ℝ (zeroIndexModelSpace A) ∧
      PolishSpace (zeroIndexModelSpace A) ∧
      TopologicalSpace.SeparableSpace (zeroIndexModelSpace A) := by
  have hPolish : PolishSpace (zeroIndexModelSpace A) := by
    change PolishSpace (LinearMap.range A.toLinearMap).topologicalClosure
    exact (Submodule.isClosed_topologicalClosure _).polishSpace
  have hSeparable : TopologicalSpace.SeparableSpace (zeroIndexModelSpace A) := by
    have hN : PolishSpace (zeroIndexModelSpace A) := hPolish
    infer_instance
  exact ⟨inferInstance, hPolish, hSeparable⟩
section Adjoint

variable {E₀ F₀ : Type*}
variable [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
variable [AddCommGroup F₀] [TopologicalSpace F₀] [IsTopologicalAddGroup F₀]
variable [Module ℝ F₀] [ContinuousSMul ℝ F₀] [T2Space F₀] [PolynormableSpace ℝ F₀]

/-- Hahn--Banach extension on the closed-range model shows that the adjoint image of `r₀`
equals the original adjoint image `A*(F*)`, which is the manuscript's derived stage `L_(0)`. -/
theorem zeroIndexAdjointRange (A : E₀ →L[ℝ] F₀) :
    WeakStarDerivative.adjointImage (zeroIndexR A) =
      WeakStarDerivative.adjointImage A := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨ψExt, hExt⟩ := StrongDual.exists_extension (zeroIndexModelSpace A) ψ
    have hrestrict : ψExt.comp (zeroIndexV A) = ψ := by
      ext x
      exact hExt x
    refine ⟨ψExt, ?_⟩
    calc
      ψExt.comp A = ψExt.comp ((zeroIndexV A).comp (zeroIndexR A)) := by
        rw [zeroIndex_factorization A]
      _ = (ψExt.comp (zeroIndexV A)).comp (zeroIndexR A) := by
        simp [ContinuousLinearMap.comp_assoc]
      _ = ψ.comp (zeroIndexR A) := by rw [hrestrict]
      _ = WeakDual.toStrongDual φ := hψ
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp (zeroIndexV A), ?_⟩
    calc
      (ψ.comp (zeroIndexV A)).comp (zeroIndexR A) =
          ψ.comp ((zeroIndexV A).comp (zeroIndexR A)) := by
        simp [ContinuousLinearMap.comp_assoc]
      _ = ψ.comp A := by rw [zeroIndex_factorization A]
      _ = WeakDual.toStrongDual φ := hψ

/-- At the zero ordinal the cumulative derived operation is the initial adjoint image.
Consequently `r₀*(N₀*) = L_(0)`. -/
theorem zeroIndexAdjointDerivedZero (A : E₀ →L[ℝ] F₀) :
    WeakStarDerivative.transfinite (WeakStarDerivative.adjointImage (zeroIndexR A))
      CountableOrdinal.zero = WeakStarDerivative.adjointImage A := by
  rw [zeroIndexAdjointRange]
  rw [WeakStarDerivative.transfinite_eq]
  simp [CountableOrdinal.zero]

/-- The continuous dual of `range A`, pulled back along the explicit continuous linear map
`A.rangeRestrict`, is the zero-derived carrier of the closed-range model. This records only the
local initial-stage match; identifying it with Saint-Raymond's published `L₀` still requires the
independent source-definition and indexing correspondence. -/
theorem rangeDualPullback_eq_zeroDerivedStage (A : E₀ →L[ℝ] F₀) :
    {φ : WeakDual ℝ E₀ | ∃ f : (LinearMap.range A.toLinearMap) →L[ℝ] ℝ,
      f.comp A.rangeRestrict = WeakDual.toStrongDual φ} =
      WeakStarDerivative.transfinite
        (WeakStarDerivative.adjointImage (zeroIndexR A)) CountableOrdinal.zero := by
  change WeakStarDerivative.rangeContinuousDualPullback A = _
  calc
    _ = WeakStarDerivative.adjointImage A :=
      WeakStarDerivative.rangeContinuousDualPullback_eq_adjointImage A
    _ = WeakStarDerivative.transfinite
        (WeakStarDerivative.adjointImage (zeroIndexR A)) CountableOrdinal.zero :=
      (zeroIndexAdjointDerivedZero A).symm

end Adjoint

end CanonicalModels
end

end Papers.ComplexityPolishSubgroups20261115

namespace Papers.ComplexityPolishSubgroups20261115
namespace CanonicalModels

variable {E F : Type*}
variable [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [UniformSpace F]
variable [ContinuousAdd F] [ContinuousConstSMul ℝ F]

/-- The zero-index model inherits completeness from a complete ambient space because it is
the topological closure of the range of the operator. -/
theorem zeroIndexModelSpace_complete [CompleteSpace F] (A : E →L[ℝ] F) :
    CompleteSpace (zeroIndexModelSpace A) := by
  unfold zeroIndexModelSpace
  infer_instance

end CanonicalModels
end Papers.ComplexityPolishSubgroups20261115

namespace WeakStarDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a successor, the manuscript's cumulative derived set is the bounded weak-star
first-derived operation of the preceding stage. This is the local operator hierarchy
identity; it does not identify these sets with Saint-Raymond's model carriers. -/
theorem transfinite_succ_eq_first [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal) :
    transfinite (E := E) L
      (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) =
      first (E := E) (transfinite (E := E) L ξ) := by
  calc
    transfinite (E := E) L
        (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) =
        sourceStyleTransfinite (E := E) L
          (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) :=
      (sourceStyleTransfinite_eq_transfinite (E := E) L _).symm
    _ = sequentialClosure (E := E) (sourceStyleTransfinite (E := E) L ξ) :=
      sourceStyleTransfinite_succ (E := E) L ξ
    _ = first (E := E) (sourceStyleTransfinite (E := E) L ξ) :=
      (first_eq_sequentialClosure (E := E) _).symm
    _ = first (E := E) (transfinite (E := E) L ξ) := by
      rw [sourceStyleTransfinite_eq_transfinite]


/-- At a limit index, the cumulative sequential hierarchy is the union of its earlier
stages. The hypothesis states that every earlier index has a strictly larger index still
below the limit. -/
theorem sourceStyleTransfinite_limit_eq_iUnion
    (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal)
    (hξ0 : ξ.val ≠ 0)
    (hlimit : ∀ η : CountableOrdinal, η < ξ →
      ∃ ζ : CountableOrdinal, η < ζ ∧ ζ < ξ) :
    sourceStyleTransfinite (E := E) L ξ =
      ⋃ η : {ζ : CountableOrdinal // ζ < ξ}, sourceStyleTransfinite (E := E) L η.1 := by
  rw [sourceStyleTransfinite_eq (E := E) L ξ]
  rw [if_neg hξ0]
  ext φ
  constructor
  · intro hφ
    rcases Set.mem_iUnion.mp hφ with ⟨η, hφη⟩
    obtain ⟨ζ, hηζ, hζξ⟩ := hlimit η.1 η.2
    have hζ0 : ζ.val ≠ 0 := by
      intro hz
      have hηζval : η.1.val < ζ.val := by
        change η.1.val < ζ.val at hηζ
        exact hηζ
      have hbad : η.1.val < (⊥ : Ordinal) := by
        rw [hz] at hηζval
        exact hηζval
      exact (not_lt_of_ge (bot_le : (⊥ : Ordinal) ≤ η.1.val)) hbad
    have hφζ : φ ∈ sourceStyleTransfinite (E := E) L ζ := by
      rw [sourceStyleTransfinite_eq (E := E) L ζ]
      rw [if_neg hζ0]
      exact Set.mem_iUnion.mpr ⟨⟨η.1, hηζ⟩, hφη⟩
    exact Set.mem_iUnion.mpr ⟨⟨ζ, hζξ⟩, hφζ⟩
  · intro hφ
    rcases Set.mem_iUnion.mp hφ with ⟨η, hφη⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨η.1, η.2⟩, subset_sequentialClosure_self (E := E) _ hφη⟩

/-- The local transfinite derived operation has its source-style union recurrence at
limit indices. This uses the established sequential-closure bridge and keeps the range
pullback carrier separate from Saint-Raymond's Borel-linear-form definition. -/
theorem transfinite_limit_eq_iUnion [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (L : Set (WeakDual ℝ E)) (ξ : CountableOrdinal)
    (hξ0 : ξ.val ≠ 0)
    (hlimit : ∀ η : CountableOrdinal, η < ξ →
      ∃ ζ : CountableOrdinal, η < ζ ∧ ζ < ξ) :
    transfinite (E := E) L ξ =
      ⋃ η : {ζ : CountableOrdinal // ζ < ξ}, transfinite (E := E) L η.1 := by
  rw [← sourceStyleTransfinite_eq_transfinite (E := E) L ξ]
  rw [sourceStyleTransfinite_limit_eq_iUnion (E := E) L ξ hξ0 hlimit]
  apply Set.iUnion_congr
  intro η
  exact sourceStyleTransfinite_eq_transfinite (E := E) L η.1

/-- The range-dual pullback hierarchy generated by continuous linear forms on the
operator's actual range, using the source's sequential-closure recurrence. This is not
yet identified with the paper's Borel-linear-form class until the Corollary 26 bridge. -/
noncomputable def rangePullbackSequenceHierarchy
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    (A : E →L[ℝ] F) : CountableOrdinal → Set (WeakDual ℝ E) :=
  sourceStyleTransfinite (E := E) (rangeContinuousDualPullback A)

theorem rangePullbackSequenceHierarchy_zero
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    (A : E →L[ℝ] F) :
    rangePullbackSequenceHierarchy A Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.zero =
      rangeContinuousDualPullback A := by
  rw [rangePullbackSequenceHierarchy, sourceStyleTransfinite_eq]
  simp [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.zero]

theorem rangePullbackSequenceHierarchy_succ
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    rangePullbackSequenceHierarchy A (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) =
      sequentialClosure (E := E) (rangePullbackSequenceHierarchy A ξ) := by
  rw [rangePullbackSequenceHierarchy]
  exact sourceStyleTransfinite_succ (E := E) (rangeContinuousDualPullback A) ξ

theorem rangePullbackSequenceHierarchy_limit
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    (A : E →L[ℝ] F) (ξ : CountableOrdinal)
    (hξ0 : ξ.val ≠ 0)
    (hlimit : ∀ η : CountableOrdinal, η < ξ →
      ∃ ζ : CountableOrdinal, η < ζ ∧ ζ < ξ) :
    rangePullbackSequenceHierarchy A ξ =
      ⋃ η : {ζ : CountableOrdinal // ζ < ξ}, rangePullbackSequenceHierarchy A η.1 := by
  exact sourceStyleTransfinite_limit_eq_iUnion (E := E)
    (rangeContinuousDualPullback A) ξ hξ0 hlimit

theorem rangePullbackSequenceHierarchy_eq_transfinite
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [PolynormableSpace ℝ F]
    (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    rangePullbackSequenceHierarchy A ξ =
      transfinite (E := E) (adjointImage A) ξ := by
  change sourceStyleTransfinite (E := E) (rangeContinuousDualPullback A) ξ = _
  rw [rangeContinuousDualPullback_eq_adjointImage]
  exact sourceStyleTransfinite_eq_transfinite (E := E) (adjointImage A) ξ


open Filter
open scoped Topology

/-- Pulling back a pointwise convergent sequence of continuous forms on a range along a
continuous linear map from a Banach space preserves continuity of the limit. -/
theorem rangePullback_pointwiseLimit_continuous [CompleteSpace E]
    {F : Type*} [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    (A : E →L[ℝ] F)
    (f : (LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)
    (fseq : ℕ → (LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)
    (hcont : ∀ n, ∃ g : (LinearMap.range A.toLinearMap) →L[ℝ] ℝ,
      g.toLinearMap = fseq n)
    (hlim : ∀ v, Filter.Tendsto (fun n => fseq n v) atTop (𝓝 (f v))) :
    ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp A.toLinearMap.rangeRestrict := by
  choose g hg using hcont
  let q : ℕ → E →L[ℝ] ℝ := fun n => (g n).comp A.rangeRestrict
  have hq (n : ℕ) : (q n).toLinearMap = (fseq n).comp A.toLinearMap.rangeRestrict := by
    ext x
    simp [q, hg n]
  have hpoint (x : E) :
      Filter.Tendsto (fun n => q n x) atTop (𝓝 (f (A.toLinearMap.rangeRestrict x))) := by
    have heval (n : ℕ) : q n x = fseq n (A.toLinearMap.rangeRestrict x) := by
      have hh := congrArg (fun L : E →ₗ[ℝ] ℝ => L x) (hq n)
      simpa using hh
    simpa only [heval] using hlim (A.toLinearMap.rangeRestrict x)
  have hpointBound : ∀ x, ∃ C, ∀ n, ‖q n x‖ ≤ C := by
    intro x
    have hbdd : Bornology.IsBounded (Set.range fun n => q n x) :=
      Metric.isBounded_range_of_tendsto (fun n => q n x) (hpoint x)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    refine ⟨C + ‖q 0 x‖, ?_⟩
    intro n
    calc
      ‖q n x‖ = dist (q n x) 0 := by rw [dist_zero_right]
      _ ≤ dist (q n x) (q 0 x) + dist (q 0 x) 0 := dist_triangle _ _ _
      _ ≤ C + ‖q 0 x‖ := by
        gcongr
        · exact hC ⟨n, rfl⟩ ⟨0, rfl⟩
        · rw [dist_zero_right]
  obtain ⟨C, hC⟩ := banach_steinhaus hpointBound
  have hbounded : Bornology.IsBounded (Set.range q) := by
    apply Metric.isBounded_iff.mpr
    refine ⟨2 * C, ?_⟩
    intro a ha b hb
    rcases ha with ⟨n, rfl⟩
    rcases hb with ⟨m, rfl⟩
    calc
      dist (q n) (q m) = ‖q n - q m‖ := dist_eq_norm _ _
      _ ≤ ‖q n‖ + ‖q m‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC n) (hC m)
      _ = 2 * C := by ring
  let limitMap : E →L[ℝ] ℝ :=
    ContinuousLinearMap.ofTendstoOfBoundedRange (fun x => f (A.toLinearMap.rangeRestrict x)) q
      (tendsto_pi_nhds.mpr hpoint) hbounded
  refine ⟨limitMap, ?_⟩
  ext x
  simp [limitMap, ContinuousLinearMap.toLinearMap_rangeRestrict]

end WeakStarDerivative
 
namespace WeakStarDerivative

open Filter Set
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma topDualPairing_injective : Function.Injective (topDualPairing ℝ E) := by
  intro φ ψ h
  ext x
  have hx := congrArg (fun f : E →ₗ[ℝ] ℝ => f x) h
  simpa [topDualPairing_apply] using hx

theorem weakDual_tendsto_of_pointwise {α : Type*} {l : Filter α}
    (u : α → WeakDual ℝ E) (φ : WeakDual ℝ E)
    (hpoint : ∀ x, Filter.Tendsto (fun i => u i x) l (𝓝 (φ x))) :
    Filter.Tendsto u l (𝓝 φ) := by
  letI : TopologicalSpace (StrongDual ℝ E) :=
    inferInstanceAs (TopologicalSpace (WeakDual ℝ E))
  letI : (topDualPairing ℝ E).IsWeak := ⟨rfl⟩
  apply (LinearMap.IsWeak.tendsto_iff_forall_eval_tendsto
    (B := topDualPairing ℝ E) topDualPairing_injective).2
  intro x
  change Filter.Tendsto (fun i => u i x) l (𝓝 (φ x))
  exact hpoint x

theorem rangePullback_pointwiseLimit_continuous_of_continuous_pullbacks
    [CompleteSpace E]
    (A : E →L[ℝ] F)
    (f : (LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)
    (fseq : ℕ → (LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)
    (hcont : ∀ n, ∃ g : E →L[ℝ] ℝ,
      g.toLinearMap = (fseq n).comp A.toLinearMap.rangeRestrict)
    (hlim : ∀ v, Filter.Tendsto (fun n => fseq n v) atTop (𝓝 (f v))) :
    ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp A.toLinearMap.rangeRestrict := by
  choose g hg using hcont
  let q : ℕ → E →L[ℝ] ℝ := fun n => g n
  have hq (n : ℕ) : (q n).toLinearMap =
      (fseq n).comp A.toLinearMap.rangeRestrict := hg n
  have hpoint (x : E) :
      Filter.Tendsto (fun n => q n x) atTop
        (𝓝 (f (A.toLinearMap.rangeRestrict x))) := by
    have heval (n : ℕ) : q n x = fseq n (A.toLinearMap.rangeRestrict x) := by
      have hh := congrArg (fun L : E →ₗ[ℝ] ℝ => L x) (hq n)
      simpa using hh
    simpa only [heval] using hlim (A.toLinearMap.rangeRestrict x)
  have hpointBound : ∀ x, ∃ C, ∀ n, ‖q n x‖ ≤ C := by
    intro x
    have hbdd : Bornology.IsBounded (Set.range fun n => q n x) :=
      Metric.isBounded_range_of_tendsto (fun n => q n x) (hpoint x)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    refine ⟨C + ‖q 0 x‖, ?_⟩
    intro n
    calc
      ‖q n x‖ = dist (q n x) 0 := by rw [dist_zero_right]
      _ ≤ dist (q n x) (q 0 x) + dist (q 0 x) 0 := dist_triangle _ _ _
      _ ≤ C + ‖q 0 x‖ := by
        gcongr
        · exact hC ⟨n, rfl⟩ ⟨0, rfl⟩
        · rw [dist_zero_right]
  obtain ⟨C, hC⟩ := banach_steinhaus hpointBound
  have hbounded : Bornology.IsBounded (Set.range q) := by
    apply Metric.isBounded_iff.mpr
    refine ⟨2 * C, ?_⟩
    intro a ha b hb
    rcases ha with ⟨n, rfl⟩
    rcases hb with ⟨m, rfl⟩
    calc
      dist (q n) (q m) = ‖q n - q m‖ := dist_eq_norm _ _
      _ ≤ ‖q n‖ + ‖q m‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC n) (hC m)
      _ = 2 * C := by ring
  let limitMap : E →L[ℝ] ℝ :=
    ContinuousLinearMap.ofTendstoOfBoundedRange
      (fun x => f (A.toLinearMap.rangeRestrict x)) q
      (tendsto_pi_nhds.mpr hpoint) hbounded
  refine ⟨limitMap, ?_⟩
  ext x
  simp [limitMap]

def rangeFormSequentialClosure
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Set (V →ₗ[ℝ] ℝ)) : Set (V →ₗ[ℝ] ℝ) :=
  {f | ∃ u : ℕ → V →ₗ[ℝ] ℝ, (∀ n, u n ∈ L) ∧
    ∀ v, Filter.Tendsto (fun n => u n v) atTop (𝓝 (f v))}

def rangeFormPullbackImage (A : E →L[ℝ] F)
    (L : Set ((LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)) : Set (WeakDual ℝ E) :=
  {φ | ∃ f, f ∈ L ∧
    f.comp A.toLinearMap.rangeRestrict = (WeakDual.toStrongDual φ).toLinearMap}

theorem factor_linear_map_of_surjective
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : E →ₗ[ℝ] V) (hr : Function.Surjective r)
    (q : E →ₗ[ℝ] ℝ) (hker : LinearMap.ker r ≤ LinearMap.ker q) :
    ∃ f : V →ₗ[ℝ] ℝ, f.comp r = q := by
  let e : (E ⧸ LinearMap.ker r) ≃ₗ[ℝ] V :=
    r.quotKerEquivRange.trans
      (LinearEquiv.ofTop (LinearMap.range r) (LinearMap.range_eq_top.mpr hr))
  let qbar : (E ⧸ LinearMap.ker r) →ₗ[ℝ] ℝ :=
    (LinearMap.ker r).liftQ q hker
  let f : V →ₗ[ℝ] ℝ := qbar.comp e.symm.toLinearMap
  refine ⟨f, ?_⟩
  ext x
  change qbar (e.symm (r x)) = q x
  have he : e ((LinearMap.ker r).mkQ x) = r x := by
    simp [e, LinearMap.quotKerEquivRange_apply_mk]
  have hpre : e.symm (r x) = (LinearMap.ker r).mkQ x := by
    apply e.injective
    simpa [he]
  rw [hpre]
  simp [qbar]

theorem rangeFormSequentialClosure_pullbackImage_eq
    [CompleteSpace E]
    (A : E →L[ℝ] F)
    (L : Set ((LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ))
    (hcont : ∀ f, f ∈ L → ∃ g : E →L[ℝ] ℝ,
      g.toLinearMap = f.comp A.toLinearMap.rangeRestrict) :
    rangeFormPullbackImage A (rangeFormSequentialClosure L) =
      sequentialClosure (rangeFormPullbackImage A L) := by
  ext φ
  constructor
  · rintro ⟨f, ⟨fseq, hfseq, hlim⟩, hpb⟩
    have hcontseq : ∀ n, ∃ g : E →L[ℝ] ℝ,
        g.toLinearMap = (fseq n).comp A.toLinearMap.rangeRestrict := by
      intro n
      exact hcont (fseq n) (hfseq n)
    obtain ⟨g, hg⟩ :=
      rangePullback_pointwiseLimit_continuous_of_continuous_pullbacks
        A f fseq hcontseq hlim
    have hlinear : g.toLinearMap = (WeakDual.toStrongDual φ).toLinearMap :=
      hg.trans hpb
    have hgφ : g = WeakDual.toStrongDual φ := by
      ext x
      exact congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hlinear
    have hweak : StrongDual.toWeakDual g = φ := by
      rw [hgφ]
      exact WeakDual.toWeakDual_toStrongDual φ
    let gseq : ℕ → E →L[ℝ] ℝ := fun n => Classical.choose (hcontseq n)
    have hgseq (n : ℕ) : (gseq n).toLinearMap =
        (fseq n).comp A.toLinearMap.rangeRestrict :=
      Classical.choose_spec (hcontseq n)
    let useq : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (gseq n)
    have hmem (n : ℕ) : useq n ∈ rangeFormPullbackImage A L := by
      refine ⟨fseq n, hfseq n, ?_⟩
      change (fseq n).comp A.toLinearMap.rangeRestrict =
        (WeakDual.toStrongDual (useq n)).toLinearMap
      simpa [useq, gseq] using (hgseq n).symm
    have hpoint : ∀ x, Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) := by
      intro x
      have heval (n : ℕ) : useq n x = fseq n (A.toLinearMap.rangeRestrict x) := by
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hgseq n)
        simpa [useq, gseq] using hh
      have hlimit : φ x = f (A.toLinearMap.rangeRestrict x) := by
        calc
          φ x = g x := by
            have hh := congrArg (fun ψ : WeakDual ℝ E => ψ x) hweak
            simpa using hh.symm
          _ = f (A.toLinearMap.rangeRestrict x) := by
            have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hg
            simpa using hh
      simpa only [heval, hlimit] using hlim (A.toLinearMap.rangeRestrict x)
    exact ⟨useq, hmem, weakDual_tendsto_of_pointwise useq φ hpoint⟩
  · rintro ⟨useq, hu, huφ⟩
    choose f hf hf_pb using hu
    let r : E →ₗ[ℝ] LinearMap.range A.toLinearMap := A.toLinearMap.rangeRestrict
    let q : E →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ).toLinearMap
    have hEval (x : E) :
        Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) := by
      have hh := (WeakBilin.eval_continuous (topDualPairing ℝ E) x).continuousAt.tendsto.comp huφ
      change Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) at hh
      exact hh
    have hker : LinearMap.ker r ≤ LinearMap.ker q := by
      intro x hx
      change q x = 0
      have hx0 : r x = 0 := LinearMap.mem_ker.mp hx
      have hzero (n : ℕ) : useq n x = 0 := by
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hf_pb n)
        have hxy : f n (r x) = useq n x := by simpa using hh
        simpa [hx0] using hxy.symm
      have hconst : Filter.Tendsto (fun _ : ℕ => 0) atTop (𝓝 (φ x)) := by
        simpa only [hzero] using hEval x
      have huniq := tendsto_nhds_unique hconst tendsto_const_nhds
      simpa [q] using huniq
    obtain ⟨f0, hf0⟩ :=
      factor_linear_map_of_surjective r (LinearMap.surjective_rangeRestrict A.toLinearMap) q hker
    have hlim0 (v : LinearMap.range A.toLinearMap) :
        Filter.Tendsto (fun n => f n v) atTop (𝓝 (f0 v)) := by
      obtain ⟨x, hx⟩ := LinearMap.surjective_rangeRestrict A.toLinearMap v
      have heval (n : ℕ) : f n v = useq n x := by
        rw [← hx]
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hf_pb n)
        simpa using hh
      have hlimit : f0 v = φ x := by
        rw [← hx]
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hf0
        simpa [q] using hh
      simpa only [heval, hlimit] using hEval x
    exact ⟨f0, ⟨f, hf, hlim0⟩, hf0⟩

def rangeContinuousLinearForms (A : E →L[ℝ] F) :
    Set ((LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ) :=
  {f | ∃ g : (LinearMap.range A.toLinearMap) →L[ℝ] ℝ, g.toLinearMap = f}

theorem rangeFormPullbackImage_iUnion {ι : Type*}
    (A : E →L[ℝ] F) (K : ι → Set ((LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ)) :
    rangeFormPullbackImage A (⋃ i, K i) = ⋃ i, rangeFormPullbackImage A (K i) := by
  ext φ
  simp only [rangeFormPullbackImage, Set.mem_iUnion]
  constructor
  · rintro ⟨f, ⟨i, hfi⟩, hpb⟩
    exact ⟨i, f, hfi, hpb⟩
  · rintro ⟨i, f, hfi, hpb⟩
    exact ⟨f, ⟨i, hfi⟩, hpb⟩

theorem rangeFormPullbackImage_rangeContinuousLinearForms
    (A : E →L[ℝ] F) :
    rangeFormPullbackImage A (rangeContinuousLinearForms A) =
      rangeContinuousDualPullback A := by
  ext φ
  constructor
  · rintro ⟨f, ⟨g, hgf⟩, hpb⟩
    have hcomp : (g.comp A.rangeRestrict).toLinearMap =
        (WeakDual.toStrongDual φ).toLinearMap := by
      change g.toLinearMap.comp A.toLinearMap.rangeRestrict = _
      calc
        _ = f.comp A.toLinearMap.rangeRestrict := by rw [hgf]
        _ = _ := hpb
    exact ⟨g, ContinuousLinearMap.ext (fun x => congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hcomp)⟩
  · rintro ⟨g, hpb⟩
    refine ⟨g.toLinearMap, ⟨g, rfl⟩, ?_⟩
    change g.toLinearMap.comp A.toLinearMap.rangeRestrict = _
    exact congrArg ContinuousLinearMap.toLinearMap hpb

noncomputable def sourceRangeFormHierarchy (A : E →L[ℝ] F) :
    CountableOrdinal → Set ((LinearMap.range A.toLinearMap) →ₗ[ℝ] ℝ) :=
  WellFoundedLT.fix (α := CountableOrdinal) fun ξ prev =>
    if ξ.val = 0 then rangeContinuousLinearForms A else
      ⋃ ζ : {η : CountableOrdinal // η < ξ},
        rangeFormSequentialClosure (prev ζ.1 ζ.2)

theorem sourceRangeFormHierarchy_eq (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    sourceRangeFormHierarchy A ξ =
      if ξ.val = 0 then rangeContinuousLinearForms A else
        ⋃ ζ : {η : CountableOrdinal // η < ξ},
          rangeFormSequentialClosure (sourceRangeFormHierarchy A ζ.1) := by
  rw [sourceRangeFormHierarchy, WellFoundedLT.fix_eq]

lemma rangeFormSequentialClosure_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Set (V →ₗ[ℝ] ℝ)) : L ⊆ rangeFormSequentialClosure L := by
  intro f hf
  exact ⟨fun _ => f, fun _ => hf, fun v => tendsto_const_nhds⟩

lemma rangeFormSequentialClosure_mono {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L K : Set (V →ₗ[ℝ] ℝ)} (hLK : L ⊆ K) :
    rangeFormSequentialClosure L ⊆ rangeFormSequentialClosure K := by
  rintro f ⟨u, hu, hlim⟩
  exact ⟨u, fun n => hLK (hu n), hlim⟩

theorem sourceRangeFormHierarchy_mono (A : E →L[ℝ] F)
    {ξ η : CountableOrdinal} (hξη : ξ ≤ η) :
    sourceRangeFormHierarchy A ξ ⊆ sourceRangeFormHierarchy A η := by
  by_cases hEq : ξ = η
  · subst η
    exact Set.Subset.rfl
  · have hlt : ξ < η := lt_of_le_of_ne hξη hEq
    intro f hf
    rw [sourceRangeFormHierarchy_eq]
    have hη0 : η.val ≠ 0 := by
      intro hzero
      have hltVal : ξ.val < η.val := hlt
      have hbad : ξ.val < (⊥ : Ordinal) := by rw [hzero] at hltVal; exact hltVal
      exact (not_lt_of_ge (bot_le : (⊥ : Ordinal) ≤ ξ.val)) hbad
    rw [if_neg hη0]
    exact Set.mem_iUnion.mpr
      ⟨⟨ξ, hlt⟩, rangeFormSequentialClosure_self _ hf⟩

theorem sourceRangeFormHierarchy_succ (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    sourceRangeFormHierarchy A
      (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ) =
        rangeFormSequentialClosure (sourceRangeFormHierarchy A ξ) := by
  rw [sourceRangeFormHierarchy_eq]
  have hne :
      (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val ≠ 0 := by
    simp [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val]
  rw [if_neg hne]
  ext f
  constructor
  · intro hf
    rcases Set.mem_iUnion.mp hf with ⟨ζ, hφζ⟩
    have hζval : ζ.1.val <
        (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val := ζ.2
    rw [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val] at hζval
    have hζle : ζ.1 ≤ ξ := by
      change ζ.1.val ≤ ξ.val
      exact Order.lt_add_one_iff.mp hζval
    exact rangeFormSequentialClosure_mono
      (sourceRangeFormHierarchy_mono A hζle) hφζ
  · intro hf
    have hξ : ξ <
        Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ := by
      change ξ.val <
        (Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ ξ).val
      rw [Papers.ComplexityPolishSubgroups20261115.CountableOrdinal.succ_val]
      exact Order.lt_add_one_iff.mpr le_rfl
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, hf⟩

theorem sourceRangeFormHierarchy_limit_eq_iUnion (A : E →L[ℝ] F)
    (ξ : CountableOrdinal) (hξ0 : ξ.val ≠ 0)
    (hlimit : ∀ η : CountableOrdinal, η < ξ →
      ∃ ζ : CountableOrdinal, η < ζ ∧ ζ < ξ) :
    sourceRangeFormHierarchy A ξ =
      ⋃ η : {ζ : CountableOrdinal // ζ < ξ}, sourceRangeFormHierarchy A η.1 := by
  rw [sourceRangeFormHierarchy_eq, if_neg hξ0]
  ext f
  constructor
  · intro hf
    rcases Set.mem_iUnion.mp hf with ⟨η, hφη⟩
    obtain ⟨ζ, hηζ, hζξ⟩ := hlimit η.1 η.2
    have hζ0 : ζ.val ≠ 0 := by
      intro hz
      have hηζval : η.1.val < ζ.val := hηζ
      have hbad : η.1.val < (⊥ : Ordinal) := by rw [hz] at hηζval; exact hηζval
      exact (not_lt_of_ge (bot_le : (⊥ : Ordinal) ≤ η.1.val)) hbad
    have hφζ : f ∈ sourceRangeFormHierarchy A ζ := by
      rw [sourceRangeFormHierarchy_eq, if_neg hζ0]
      exact Set.mem_iUnion.mpr ⟨⟨η.1, hηζ⟩, hφη⟩
    exact Set.mem_iUnion.mpr ⟨⟨ζ, hζξ⟩, hφζ⟩
  · intro hf
    rcases Set.mem_iUnion.mp hf with ⟨η, hφη⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨η.1, η.2⟩, rangeFormSequentialClosure_self _ hφη⟩
theorem sourceRangeFormHierarchy_pullback_continuous [CompleteSpace E]
    (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    ∀ f, f ∈ sourceRangeFormHierarchy A ξ →
      ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp A.toLinearMap.rangeRestrict := by
  refine WellFoundedLT.induction
    (motive := fun ξ => ∀ f, f ∈ sourceRangeFormHierarchy A ξ →
      ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp A.toLinearMap.rangeRestrict)
    ξ ?_
  intro ξ ih f hf
  rw [sourceRangeFormHierarchy_eq] at hf
  by_cases hzero : ξ.val = 0
  · simp only [if_pos hzero] at hf
    change ∃ g : (LinearMap.range A.toLinearMap) →L[ℝ] ℝ, g.toLinearMap = f at hf
    obtain ⟨g, hg⟩ := hf
    refine ⟨g.comp A.rangeRestrict, ?_⟩
    change g.toLinearMap.comp A.toLinearMap.rangeRestrict = _
    rw [hg]
  · simp only [if_neg hzero, Set.mem_iUnion] at hf
    rcases hf with ⟨η, hη⟩
    rcases hη with ⟨fseq, hfseq, hlim⟩
    have hcontseq (n : ℕ) :
        ∃ g : E →L[ℝ] ℝ, g.toLinearMap = (fseq n).comp A.toLinearMap.rangeRestrict :=
      ih η.1 η.2 (fseq n) (hfseq n)
    exact rangePullback_pointwiseLimit_continuous_of_continuous_pullbacks
      A f fseq hcontseq hlim

theorem sourceRangeFormHierarchy_pullbackImage_eq [CompleteSpace E]
    (A : E →L[ℝ] F) (ξ : CountableOrdinal) :
    rangeFormPullbackImage A (sourceRangeFormHierarchy A ξ) =
      rangePullbackSequenceHierarchy A ξ := by
  refine WellFoundedLT.induction
    (motive := fun ξ =>
      rangeFormPullbackImage A (sourceRangeFormHierarchy A ξ) =
        rangePullbackSequenceHierarchy A ξ)
    ξ ?_
  intro ξ ih
  rw [sourceRangeFormHierarchy_eq, rangePullbackSequenceHierarchy, sourceStyleTransfinite_eq]
  by_cases hzero : ξ.val = 0
  · simp only [if_pos hzero]
    exact rangeFormPullbackImage_rangeContinuousLinearForms A
  · simp only [if_neg hzero]
    rw [rangeFormPullbackImage_iUnion]
    apply Set.iUnion_congr
    intro η
    rw [rangeFormSequentialClosure_pullbackImage_eq A
      (sourceRangeFormHierarchy A η.1)
      (sourceRangeFormHierarchy_pullback_continuous A η.1)]
    rw [ih η.1 η.2]
    rfl

#check rangeFormPullbackImage_rangeContinuousLinearForms
#check sourceRangeFormHierarchy_pullback_continuous
#check sourceRangeFormHierarchy_pullbackImage_eq
#check rangeFormSequentialClosure_self
#check rangeFormSequentialClosure_mono
#check sourceRangeFormHierarchy_mono
#check sourceRangeFormHierarchy_succ
#check sourceRangeFormHierarchy_limit_eq_iUnion
#print axioms rangeFormPullbackImage_rangeContinuousLinearForms
#print axioms sourceRangeFormHierarchy_pullback_continuous
#print axioms sourceRangeFormHierarchy_pullbackImage_eq
#print axioms rangeFormSequentialClosure_self
#print axioms rangeFormSequentialClosure_mono
#print axioms sourceRangeFormHierarchy_mono
#print axioms sourceRangeFormHierarchy_succ
#print axioms sourceRangeFormHierarchy_limit_eq_iUnion
end
end WeakStarDerivative

namespace Papers.ComplexityPolishSubgroups20261115
namespace CanonicalModels

noncomputable section
section EvaluationRestriction

open scoped Topology
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : Submodule ℝ (StrongDual ℝ E))

local instance instDualAdd : NormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance instDualNorm : NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance instMAdd : NormedAddCommGroup M := Submodule.normedAddCommGroup M
local instance instMTop : TopologicalSpace M :=
  (Submodule.normedAddCommGroup M).toMetricSpace.toUniformSpace.toTopologicalSpace
local instance instMNorm : NormedSpace ℝ M := Submodule.normedSpace M
local instance instWeakDualLocallyConvex : LocallyConvexSpace ℝ (WeakDual ℝ E) := by
  change LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E))
  exact WeakBilin.locallyConvexSpace

local instance instDoubleDualAdd : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := StrongDual ℝ E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance instDoubleDualNorm : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
  ContinuousLinearMap.toNormedSpace (E := StrongDual ℝ E) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)
local instance instMStrongDualAdd : NormedAddCommGroup (StrongDual ℝ M) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := M) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance instMStrongDualNorm : NormedSpace ℝ (StrongDual ℝ M) :=
  ContinuousLinearMap.toNormedSpace (E := M) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

/-- The operator-norm topology on the dual submodule is its inherited subtype topology. -/
theorem normedSubmoduleTopology_eq_induced :
    (inferInstance : TopologicalSpace M) =
      TopologicalSpace.induced (↑) (inferInstance : TopologicalSpace (StrongDual ℝ E)) := by
  rfl

/-- Restriction from the bidual to the dual of M, given by composition with the inclusion. -/
noncomputable def evalRestrictDual :
    StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ M :=
  (ContinuousLinearMap.compL ℝ M (StrongDual ℝ E) ℝ).flip M.subtypeL

/-- The evaluation map of E on the dual subspace M. -/
noncomputable def evalRestrict : E →L[ℝ] StrongDual ℝ M :=
  (evalRestrictDual M).comp (NormedSpace.inclusionInDoubleDual ℝ E)

@[simp] theorem evalRestrictDual_apply (Ψ : StrongDual ℝ (StrongDual ℝ E)) (φ : M) :
    evalRestrictDual M Ψ φ = Ψ (φ : StrongDual ℝ E) := by
  simp [evalRestrictDual, ContinuousLinearMap.compL_apply]

@[simp] theorem evalRestrict_apply_apply (x : E) (φ : M) :
    evalRestrict M x φ = (φ : StrongDual ℝ E) x := by
  simp [evalRestrict, NormedSpace.dual_def]

/-- Restriction to M is contractive in the operator norm. -/
theorem evalRestrictDual_norm_le : ‖evalRestrictDual M‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (evalRestrictDual M) zero_le_one
  intro Ψ
  change ‖Ψ.comp M.subtypeL‖ ≤ 1 * ‖Ψ‖
  calc
    ‖Ψ.comp M.subtypeL‖ ≤ ‖Ψ‖ * ‖M.subtypeL‖ := Ψ.opNorm_comp_le M.subtypeL
    _ ≤ ‖Ψ‖ * 1 :=
      mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le M) (norm_nonneg _)
    _ = 1 * ‖Ψ‖ := by ring

/-- The evaluation map is contractive. -/
theorem evalRestrict_norm_le_one : ‖evalRestrict M‖ ≤ 1 := by
  calc
    ‖evalRestrict M‖ = ‖(evalRestrictDual M).comp
        (NormedSpace.inclusionInDoubleDual ℝ E)‖ := rfl
    _ ≤ ‖evalRestrictDual M‖ * ‖NormedSpace.inclusionInDoubleDual ℝ E‖ :=
      (evalRestrictDual M).opNorm_comp_le (NormedSpace.inclusionInDoubleDual ℝ E)
    _ ≤ 1 * 1 := by
      exact mul_le_mul (evalRestrictDual_norm_le M)
        (NormedSpace.inclusionInDoubleDual_norm_le ℝ E)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

/-- Pointwise, evaluation does not increase the norm. -/
theorem evalRestrict_norm_apply (x : E) : ‖evalRestrict M x‖ ≤ ‖x‖ := by
  calc
    ‖evalRestrict M x‖ ≤ ‖evalRestrict M‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm (evalRestrict M) x
    _ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (evalRestrict_norm_le_one M) (norm_nonneg _)
    _ = ‖x‖ := one_mul _

/-- M is total when its only common annihilator in E is zero. -/
def MTotal : Prop := ∀ x : E, (∀ φ : M, (φ : StrongDual ℝ E) x = 0) → x = 0

/-- The kernel of evaluation consists exactly of vectors annihilated by every member of M. -/
theorem evalRestrict_eq_zero_iff (x : E) :
    evalRestrict M x = 0 ↔ ∀ φ : M, (φ : StrongDual ℝ E) x = 0 := by
  constructor
  · intro h φ
    have hφ := congrArg (fun T : StrongDual ℝ M => T φ) h
    simpa using hφ
  · intro h
    ext φ
    simp [h]

/-- The evaluation map is injective exactly when the dual subspace is total. -/
theorem evalRestrict_injective_iff_total :
    Function.Injective (evalRestrict M) ↔ MTotal M := by
  constructor
  · intro hinj x hx
    apply hinj
    simpa using (evalRestrict_eq_zero_iff M x).2 hx

  · intro htotal x y hxy
    apply sub_eq_zero.mp
    apply htotal (x - y)
    intro φ
    have hφ := congrArg (fun T : StrongDual ℝ M => T φ) hxy
    rw [evalRestrict_apply_apply, evalRestrict_apply_apply] at hφ
    calc
      (φ : StrongDual ℝ E) (x - y) =
          (φ : StrongDual ℝ E) x - (φ : StrongDual ℝ E) y := map_sub _ _ _
      _ = 0 := sub_eq_zero.mpr hφ

#print axioms evalRestrict_apply_apply
#print axioms evalRestrictDual_norm_le
#print axioms evalRestrict_norm_le_one
#print axioms evalRestrict_eq_zero_iff
#print axioms evalRestrict_injective_iff_total

/-- The operator norm is the supremum of the output norms on the closed unit ball. -/
theorem continuousLinearMap_norm_eq_unitBall_sSup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] ℝ) :
    ‖f‖ = sSup {r : ℝ | ∃ x : V, ‖x‖ ≤ 1 ∧ r = ‖f x‖} := by
  let S : Set ℝ := {r : ℝ | ∃ x : V, ‖x‖ ≤ 1 ∧ r = ‖f x‖}
  have hSbound : BddAbove S := by
    refine ⟨‖f‖, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    calc
      ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖f‖ := mul_one _
  have hzero : 0 ∈ S := by
    change ∃ x : V, ‖x‖ ≤ 1 ∧ 0 = ‖f x‖
    exact ⟨0, by norm_num, by simp⟩
  have hSnonempty : S.Nonempty := ⟨0, hzero⟩
  have hSsup_nonneg : 0 ≤ sSup S := le_csSup hSbound hzero
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hSsup_nonneg
    intro x hx
    apply le_csSup hSbound
    exact ⟨x, le_of_eq hx, rfl⟩
  · apply csSup_le hSnonempty
    rintro r ⟨x, hx, rfl⟩
    calc
      ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖f‖ := mul_one _

/-- The manuscript seminorm p_M is the norm of evaluation into M*. -/
noncomputable def pM (x : E) : ℝ :=
  sSup {r : ℝ | ∃ φ : M, ‖φ‖ ≤ 1 ∧ r = |(φ : StrongDual ℝ E) x|}

theorem pM_eq_evalRestrict_norm (x : E) :
    pM M x = ‖evalRestrict M x‖ := by
  rw [pM, continuousLinearMap_norm_eq_unitBall_sSup]
  congr 1

/-- The unit ball of M, viewed in the weak-star dual of E. -/
def pMWeakUnitBall : Set (WeakDual ℝ E) :=
  {φ | WeakDual.toStrongDual φ ∈ M ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1}

/-- Functionals dominated pointwise by the seminorm p_M. -/
def pMDominatedDualBall : Set (WeakDual ℝ E) :=
  {φ | ∀ x : E, ‖φ x‖ ≤ pM M x}

theorem pMWeakUnitBall_convex : Convex ℝ (pMWeakUnitBall M) := by
  intro f hf g hg a b ha hb hab
  change WeakDual.toStrongDual (a • f + b • g) ∈ M ∧
    ‖WeakDual.toStrongDual (a • f + b • g)‖ ≤ 1
  constructor
  · rw [map_add, map_smul, map_smul]
    exact M.add_mem (M.smul_mem _ hf.1) (M.smul_mem _ hg.1)
  · rw [map_add, map_smul, map_smul]
    calc
      ‖a • WeakDual.toStrongDual f + b • WeakDual.toStrongDual g‖ ≤
          ‖a • WeakDual.toStrongDual f‖ + ‖b • WeakDual.toStrongDual g‖ := norm_add_le _ _
      _ = |a| * ‖WeakDual.toStrongDual f‖ + |b| * ‖WeakDual.toStrongDual g‖ := by
        simp [norm_smul]
      _ ≤ |a| * 1 + |b| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hf.2 (abs_nonneg a))
        (mul_le_mul_of_nonneg_left hg.2 (abs_nonneg b))
      _ = 1 := by rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith

theorem pMWeakUnitBall_subset_dominated :
    pMWeakUnitBall M ⊆ pMDominatedDualBall M := by
  rintro φ ⟨hM, hnorm⟩ x
  have hbounded : BddAbove {r : ℝ | ∃ f : M, ‖f‖ ≤ 1 ∧ r = |(f : StrongDual ℝ E) x|} := by
    refine ⟨‖x‖, ?_⟩
    rintro r ⟨f, hf, rfl⟩
    change ‖(f : StrongDual ℝ E)‖ ≤ 1 at hf
    calc
      |(f : StrongDual ℝ E) x| = ‖(f : StrongDual ℝ E) x‖ := by simp
      _ ≤ ‖(f : StrongDual ℝ E)‖ * ‖x‖ := (f : StrongDual ℝ E).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hmem : |(WeakDual.toStrongDual φ) x| ≤ pM M x := by
    rw [pM]
    apply le_csSup hbounded
    refine ⟨⟨WeakDual.toStrongDual φ, hM⟩, ?_, rfl⟩
    change ‖WeakDual.toStrongDual φ‖ ≤ 1
    exact hnorm
  calc
    ‖φ x‖ = |(WeakDual.toStrongDual φ) x| := by simp
    _ ≤ pM M x := hmem

theorem pMDominatedDualBall_closed : IsClosed (pMDominatedDualBall M) := by
  rw [show pMDominatedDualBall M = ⋂ x : E, {φ : WeakDual ℝ E | ‖φ x‖ ≤ pM M x} by
    ext φ
    simp [pMDominatedDualBall]]
  exact isClosed_iInter fun x =>
    isClosed_le (continuous_norm.comp (WeakDual.eval_continuous x)) continuous_const

theorem pMWeakUnitBall_closure_eq_dominated :
    closure (pMWeakUnitBall M) = pMDominatedDualBall M := by
  apply Subset.antisymm
  · exact closure_minimal (pMWeakUnitBall_subset_dominated M)
      (pMDominatedDualBall_closed M)
  · intro φ hφ
    by_contra hnot
    obtain ⟨F, u, hF, hφF⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ)
        (pMWeakUnitBall_convex M).closure isClosed_closure hnot
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective
      (topDualPairing ℝ E) F
    have hFx : ∀ ψ : WeakDual ℝ E, F ψ = ψ x := by
      intro ψ
      have h := congrArg (fun g : StrongDual ℝ (WeakDual ℝ E) => g ψ) hx
      calc
        F ψ = (WeakBilin.eval (topDualPairing ℝ E) x) ψ := h.symm
        _ = ψ x := by rfl
    have hpM : pM M x ≤ u := by
      rw [pM]
      apply csSup_le
      · exact ⟨0, ⟨0, by simp, by simp⟩⟩
      · rintro r ⟨f, hf, rfl⟩
        let c : WeakDual ℝ E := StrongDual.toWeakDual (f : StrongDual ℝ E)
        have hc : c ∈ pMWeakUnitBall M := by
          constructor
          · simp [c]
          · simpa [c] using hf
        have hcneg : -c ∈ pMWeakUnitBall M := by
          constructor
          · change -(f : StrongDual ℝ E) ∈ M
            exact M.neg_mem f.property
          · simpa [c] using hf
        have hplus : (f : StrongDual ℝ E) x < u := by
          have hs := hF c (subset_closure hc)
          rw [hFx] at hs
          simpa [c] using hs
        have hminus : -((f : StrongDual ℝ E) x) < u := by
          have hs := hF (-c) (subset_closure hcneg)
          rw [hFx] at hs
          have hneg_eval : (-c) x = -((f : StrongDual ℝ E) x) := by
            change -(c x) = -((f : StrongDual ℝ E) x)
            simp [c]
          rw [hneg_eval] at hs
          simpa using hs
        have hminus' : -u < (f : StrongDual ℝ E) x := by linarith
        exact (abs_lt.mpr ⟨hminus', hplus⟩).le
    have hφx : φ x ≤ u := by
      have h_abs : |φ x| ≤ pM M x := by simpa using hφ x
      exact le_trans (le_abs_self (φ x)) (le_trans h_abs hpM)
    have hSep : u < φ x := by
      simpa [hFx] using hφF
    exact (not_lt_of_ge hφx) hSep

/-- The weak-star image of the dual submodule M. -/
def pMWeakSubspace : Set (WeakDual ℝ E) :=
  {φ | WeakDual.toStrongDual φ ∈ M}

/-- Integer dilations carry the unit ball of M onto each bounded part of M. -/
theorem pMWeakSubspace_inter_bounded_eq_image_smul (n : ℕ) (hn : 0 < n) :
    pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) (n : ℝ) =
      (fun φ : WeakDual ℝ E => (n : ℝ) • φ) ''
        (pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) 1) := by
  ext φ
  constructor
  · rintro ⟨hM, hbound⟩
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨(n : ℝ)⁻¹ • φ, ?_, ?_⟩
    · constructor
      · change WeakDual.toStrongDual ((n : ℝ)⁻¹ • φ) ∈ M
        rw [map_smul]
        exact M.smul_mem _ hM
      · change ‖WeakDual.toStrongDual ((n : ℝ)⁻¹ • φ)‖ ≤ 1
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnR)]
        change ‖WeakDual.toStrongDual φ‖ ≤ (n : ℝ) at hbound
        calc
          (n : ℝ)⁻¹ * ‖WeakDual.toStrongDual φ‖ ≤
              (n : ℝ)⁻¹ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hnR.le)
          _ = 1 := by field_simp [hnR.ne']
    · simp [smul_smul, hnR.ne']
  · rintro ⟨ψ, ⟨hM, hbound⟩, rfl⟩
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    constructor
    · change WeakDual.toStrongDual ((n : ℝ) • ψ) ∈ M
      rw [map_smul]
      exact M.smul_mem _ hM
    · change ‖WeakDual.toStrongDual ((n : ℝ) • ψ)‖ ≤ (n : ℝ)
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnR.le]
      change ‖WeakDual.toStrongDual ψ‖ ≤ 1 at hbound
      calc
        (n : ℝ) * ‖WeakDual.toStrongDual ψ‖ ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hbound hnR.le
        _ = (n : ℝ) := mul_one _

theorem closure_pMWeakSubspace_inter_bounded_eq_image_smul
    (n : ℕ) (hn : 0 < n) :
    closure (pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) (n : ℝ)) =
      (fun φ : WeakDual ℝ E => (n : ℝ) • φ) ''
        closure (pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) 1) := by
  rw [pMWeakSubspace_inter_bounded_eq_image_smul M n hn]
  let h : WeakDual ℝ E ≃ₜ WeakDual ℝ E :=
    Homeomorph.smulOfNeZero (n : ℝ) (by exact_mod_cast hn.ne')
  change closure (h '' (pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) 1)) =
    h '' closure (pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) 1)
  exact (h.image_closure _).symm

theorem pMWeakUnitBall_eq_pMWeakSubspace_inter_bounded :
    pMWeakUnitBall M =
      pMWeakSubspace M ∩ WeakStarDerivative.bounded (E := E) 1 := by
  ext φ
  simp [pMWeakUnitBall, pMWeakSubspace, WeakStarDerivative.bounded]

theorem first_eq_iUnion_integer_dilates_unitBallClosure :
    WeakStarDerivative.first (pMWeakSubspace M) =
      ⋃ n : ℕ, (fun φ : WeakDual ℝ E => ((n + 1 : ℕ) : ℝ) • φ) ''
        closure (pMWeakUnitBall M) := by
  have hunit : closure (pMWeakSubspace M ∩
      WeakStarDerivative.bounded (E := E) 1) = closure (pMWeakUnitBall M) := by
    rw [← pMWeakUnitBall_eq_pMWeakSubspace_inter_bounded M]
  unfold WeakStarDerivative.first
  ext φ
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hφ⟩
    refine ⟨n, ?_⟩
    rw [closure_pMWeakSubspace_inter_bounded_eq_image_smul M (n + 1)
      (Nat.succ_pos n)] at hφ
    rw [hunit] at hφ
    exact hφ
  · rintro ⟨n, hφ⟩
    refine ⟨n, ?_⟩
    rw [closure_pMWeakSubspace_inter_bounded_eq_image_smul M (n + 1)
      (Nat.succ_pos n)]
    rw [hunit]
    exact hφ

#check pMWeakSubspace_inter_bounded_eq_image_smul
#check closure_pMWeakSubspace_inter_bounded_eq_image_smul
#check pMWeakUnitBall_eq_pMWeakSubspace_inter_bounded
#check first_eq_iUnion_integer_dilates_unitBallClosure
#print axioms pMWeakSubspace_inter_bounded_eq_image_smul
#print axioms closure_pMWeakSubspace_inter_bounded_eq_image_smul
#print axioms pMWeakUnitBall_eq_pMWeakSubspace_inter_bounded
#print axioms first_eq_iUnion_integer_dilates_unitBallClosure
#check pMWeakUnitBall_closure_eq_dominated
#print axioms pMWeakUnitBall_closure_eq_dominated

/-- Restriction from the bidual onto the dual of M is surjective by Hahn–Banach. -/
theorem evalRestrictDual_surjective_by_HB :
    Function.Surjective (evalRestrictDual M) := by
  intro φ
  obtain ⟨Ψ, hΨ, _hNorm⟩ := exists_extension_norm_eq M φ
  refine ⟨Ψ, ?_⟩
  ext x
  exact hΨ x

/-- Restriction of a bidual functional to M is contractive. -/
theorem evalRestrictDual_norm_apply (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
    ‖evalRestrictDual M Ψ‖ ≤ ‖Ψ‖ := by
  calc
    ‖evalRestrictDual M Ψ‖ ≤ ‖evalRestrictDual M‖ * ‖Ψ‖ :=
      ContinuousLinearMap.le_opNorm (evalRestrictDual M) Ψ
    _ ≤ 1 * ‖Ψ‖ :=
      mul_le_mul_of_nonneg_right (evalRestrictDual_norm_le M) (norm_nonneg _)
    _ = ‖Ψ‖ := one_mul _

/-- The annihilator of M in E**. -/
def MPerp : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) :=
  (evalRestrictDual M).toLinearMap.ker

/-- Membership in MPerp means vanishing on every functional in M. -/
theorem mem_MPerp_iff (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
    Ψ ∈ MPerp M ↔ ∀ φ : M, Ψ (φ : StrongDual ℝ E) = 0 := by
  change evalRestrictDual M Ψ = 0 ↔ ∀ φ : M, Ψ (φ : StrongDual ℝ E) = 0
  constructor
  · intro h φ
    have hφ := congrArg (fun T : StrongDual ℝ M => T φ) h
    simpa [evalRestrictDual_apply] using hφ
  · intro h
    ext φ
    simp [evalRestrictDual_apply, h]

/-- Mperp is closed as the kernel of a continuous restriction map. -/
theorem MPerp_isClosed : IsClosed (MPerp M : Set (StrongDual ℝ (StrongDual ℝ E))) := by
  simpa [MPerp] using ContinuousLinearMap.isClosed_ker (evalRestrictDual M)

local instance instMPerpClosed :
    IsClosed (MPerp M : Set (StrongDual ℝ (StrongDual ℝ E))) := MPerp_isClosed M

/-- The quotient norm after restriction is the infimum over the annihilator coset. -/
theorem evalRestrictDual_quotientNorm (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
    ‖evalRestrictDual M Ψ‖ =
      sInf ((fun η : StrongDual ℝ (StrongDual ℝ E) => ‖Ψ + η‖) '' (MPerp M : Set _)) := by
  let S : Set ℝ :=
    (fun η : StrongDual ℝ (StrongDual ℝ E) => ‖Ψ + η‖) '' (MPerp M : Set _)
  have hSnonempty : S.Nonempty := by
    have hzero : (0 : StrongDual ℝ (StrongDual ℝ E)) ∈ MPerp M := by
      simp [MPerp]
    exact ⟨‖Ψ‖, ⟨0, hzero, by simp [S]⟩⟩
  have hSbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨η, hη, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · apply le_csInf hSnonempty
    intro r hr
    rcases hr with ⟨η, hη, rfl⟩
    have hη0 : evalRestrictDual M η = 0 := by
      have hall := (mem_MPerp_iff M η).1 hη
      ext φ
      simp [evalRestrictDual_apply, hall φ]
    calc
      ‖evalRestrictDual M Ψ‖ = ‖evalRestrictDual M (Ψ + η)‖ := by
        rw [map_add, hη0, add_zero]
      _ ≤ ‖Ψ + η‖ := evalRestrictDual_norm_apply M _
  · obtain ⟨Ψ₀, hΨ₀, hNorm⟩ :=
      exists_extension_norm_eq M (evalRestrictDual M Ψ)
    have hEq : evalRestrictDual M Ψ₀ = evalRestrictDual M Ψ := by
      ext φ
      exact hΨ₀ φ
    have hη0 : evalRestrictDual M (Ψ₀ - Ψ) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hmem : ‖Ψ₀‖ ∈ S := by
      refine ⟨Ψ₀ - Ψ, ?_, ?_⟩
      · change evalRestrictDual M (Ψ₀ - Ψ) = 0
        exact hη0
      · dsimp [S]
        congr 1
        abel
    calc
      sInf S ≤ ‖Ψ₀‖ := csInf_le hSbdd hmem
      _ = ‖evalRestrictDual M Ψ‖ := hNorm

/-- The module quotient norm agrees with the restricted-dual norm. -/
theorem quotient_norm_mk_evalRestrictDual (Ψ : StrongDual ℝ (StrongDual ℝ E)) :
    ‖(Submodule.mkQ (MPerp M) Ψ : StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M)‖ =
      ‖evalRestrictDual M Ψ‖ := by
  change ‖QuotientAddGroup.mk' (MPerp M).toAddSubgroup Ψ‖ = _
  rw [quotient_norm_mk_eq]
  exact (evalRestrictDual_quotientNorm M Ψ).symm

/-- The canonical map E → E**/Mperp given by evaluation followed by quotient. -/
noncomputable def quotientEval : E →L[ℝ]
    (StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) :=
  (MPerp M).mkQL.comp (NormedSpace.inclusionInDoubleDual ℝ E)

/-- The manuscript seminorm p_M is exactly the norm of the quotient evaluation map. -/
theorem pM_eq_quotientEval_norm (x : E) :
    pM M x = ‖quotientEval M x‖ := by
  rw [pM_eq_evalRestrict_norm]
  change ‖evalRestrictDual M ((NormedSpace.inclusionInDoubleDual ℝ E) x)‖ =
    ‖(MPerp M).mkQ ((NormedSpace.inclusionInDoubleDual ℝ E) x)‖
  rw [← quotient_norm_mk_evalRestrictDual M
    ((NormedSpace.inclusionInDoubleDual ℝ E) x)]

/-- A separate copy of `E` carrying the norm induced by evaluation on `M`.
The underlying normed space `E` and its dual are left unchanged. -/
def PMDomain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Submodule ℝ (StrongDual ℝ E)) := ULift.{0} E

local instance pMDomainAddCommGroup : AddCommGroup (PMDomain E M) := by
  change AddCommGroup (ULift.{0} E)
  infer_instance

local instance pMDomainModule : Module ℝ (PMDomain E M) := by
  change Module ℝ (ULift.{0} E)
  infer_instance

def PMDomain.toE (x : PMDomain E M) : E :=
  (show ULift.{0} E from x).down

def PMDomain.ofE (x : E) : PMDomain E M := ULift.up x

theorem PMDomain.toE_ofE (x : E) : PMDomain.toE (M := M) (PMDomain.ofE (M := M) x) = x := rfl

theorem PMDomain.ofE_toE (x : PMDomain E M) : PMDomain.ofE (M := M) (PMDomain.toE (M := M) x) = x := rfl

theorem PMDomain.toE_add (x y : PMDomain E M) :
    PMDomain.toE (M := M) (x + y) = PMDomain.toE (M := M) x + PMDomain.toE (M := M) y := rfl

theorem PMDomain.toE_smul (c : ℝ) (x : PMDomain E M) :
    PMDomain.toE (M := M) (c • x) = c • PMDomain.toE (M := M) x := rfl

theorem PMDomain.ext {x y : PMDomain E M}
    (h : PMDomain.toE (M := M) x = PMDomain.toE (M := M) y) : x = y := by
  calc
    x = PMDomain.ofE (M := M) (PMDomain.toE (M := M) x) := (PMDomain.ofE_toE (M := M) x).symm
    _ = PMDomain.ofE (M := M) (PMDomain.toE (M := M) y) := congrArg (PMDomain.ofE (M := M)) h
    _ = y := PMDomain.ofE_toE (M := M) y

def pMEvaluation : PMDomain E M →ₗ[ℝ] StrongDual ℝ M where
  toFun x := evalRestrict M (PMDomain.toE (M := M) x)
  map_add' x y := by
    rw [PMDomain.toE_add (M := M)]
    exact map_add (evalRestrict M) _ _
  map_smul' c x := by
    rw [PMDomain.toE_smul (M := M)]
    exact map_smul (evalRestrict M) c _

theorem pMEvaluation_injective_iff_total : Function.Injective (pMEvaluation M) ↔ MTotal M := by
  constructor
  · intro hinj x hx
    have heval : evalRestrict M x = 0 := (evalRestrict_eq_zero_iff M x).2 hx
    have hmap : pMEvaluation M (PMDomain.ofE (M := M) x) =
        pMEvaluation M (PMDomain.ofE (M := M) 0) := by
      change evalRestrict M x = evalRestrict M 0
      simpa using heval
    have h := hinj hmap
    have hdown := congrArg (PMDomain.toE (M := M)) h
    rw [PMDomain.toE_ofE (M := M), PMDomain.toE_ofE (M := M)] at hdown
    exact hdown
  · intro htotal x y hxy
    apply PMDomain.ext (M := M)
    apply (evalRestrict_injective_iff_total M).2 htotal
    change evalRestrict M (PMDomain.toE (M := M) x) = evalRestrict M (PMDomain.toE (M := M) y) at hxy
    exact hxy

local instance (priority := high) pMDomainSeminormedAddCommGroup [Fact (MTotal M)] :
    SeminormedAddCommGroup (PMDomain E M) :=
  SeminormedAddCommGroup.induced (PMDomain E M) (StrongDual ℝ M) (pMEvaluation M)

local instance (priority := high) pMDomainNormedAddCommGroup [Fact (MTotal M)] :
    NormedAddCommGroup (PMDomain E M) :=
  NormedAddCommGroup.induced (PMDomain E M) (StrongDual ℝ M) (pMEvaluation M)
    ((pMEvaluation_injective_iff_total M).2 Fact.out)

local instance (priority := high) pMDomainNormedSpace [Fact (MTotal M)] :
    NormedSpace ℝ (PMDomain E M) :=
  NormedSpace.induced ℝ (PMDomain E M) (StrongDual ℝ M) (pMEvaluation M)

theorem pMDomain_norm_eq [Fact (MTotal M)] (x : PMDomain E M) :
    ‖x‖ = pM M (PMDomain.toE (M := M) x) := by
  calc
    ‖x‖ = ‖pMEvaluation M x‖ := rfl
    _ = ‖evalRestrict M (PMDomain.toE (M := M) x)‖ := rfl
    _ = pM M (PMDomain.toE (M := M) x) := (pM_eq_evalRestrict_norm M _).symm

noncomputable def quotientEvalPM : PMDomain E M →ₗ[ℝ]
    (StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) where
  toFun x := quotientEval M (PMDomain.toE (M := M) x)
  map_add' x y := by
    rw [PMDomain.toE_add (M := M)]
    exact map_add (quotientEval M) _ _
  map_smul' c x := by
    rw [PMDomain.toE_smul (M := M)]
    exact map_smul (quotientEval M) c _

theorem quotientEvalPM_norm [Fact (MTotal M)] (x : PMDomain E M) :
    ‖quotientEvalPM M x‖ = ‖x‖ := by
  calc
    ‖quotientEvalPM M x‖ = pM M (PMDomain.toE (M := M) x) :=
      (pM_eq_quotientEval_norm M _).symm
    _ = ‖x‖ := (pMDomain_norm_eq M x).symm

noncomputable def quotientEvalPMIsometry [Fact (MTotal M)] :
    PMDomain E M →ₗᵢ[ℝ] (StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) := by
  exact { toLinearMap := quotientEvalPM M, norm_map' := quotientEvalPM_norm M }

theorem quotientEvalPM_range :
    Set.range (quotientEvalPM M) = Set.range (quotientEval M) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    exact ⟨PMDomain.toE (M := M) x, rfl⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨PMDomain.ofE (M := M) x, rfl⟩


section CompletionExtension

variable [Fact (MTotal M)]

/-- Extend the p_M quotient isometry to the normed completion. -/
noncomputable def quotientEvalPMCompletion :
    UniformSpace.Completion (PMDomain E M) →L[ℝ]
      (StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) :=
  (quotientEvalPMIsometry M).toContinuousLinearMap.fromCompletion

@[simp] theorem quotientEvalPMCompletion_coe (x : PMDomain E M) :
    quotientEvalPMCompletion M (x : UniformSpace.Completion (PMDomain E M)) =
      quotientEvalPM M x := by
  change ((quotientEvalPMIsometry M).toContinuousLinearMap.fromCompletion) x =
    quotientEvalPM M x
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl
theorem quotientEvalPMCompletion_norm
    (x : UniformSpace.Completion (PMDomain E M)) :
    ‖quotientEvalPMCompletion M x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq
      (continuous_norm.comp (quotientEvalPMCompletion M).continuous)
      continuous_norm) ?_
  intro x
  rw [quotientEvalPMCompletion_coe, UniformSpace.Completion.norm_coe]
  exact quotientEvalPM_norm M x

noncomputable def quotientEvalPMCompletionIsometry :
    UniformSpace.Completion (PMDomain E M) →ₗᵢ[ℝ]
      (StrongDual ℝ (StrongDual ℝ E) ⧸ MPerp M) := by
  exact { toLinearMap := (quotientEvalPMCompletion M).toLinearMap, norm_map' := quotientEvalPMCompletion_norm M }

theorem quotientEvalPMCompletion_range_eq_closure :
    Set.range (quotientEvalPMCompletion M) = closure (Set.range (quotientEval M)) := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    have hz : z ∈ closure (Set.range ((↑) : PMDomain E M →
        UniformSpace.Completion (PMDomain E M))) :=
      UniformSpace.Completion.isDenseInducing_coe.dense z
    have hmem := mem_closure_image
      (quotientEvalPMCompletion M).continuous.continuousAt hz
    apply closure_mono _ hmem
    rintro w ⟨z, ⟨x, rfl⟩, rfl⟩
    refine ⟨PMDomain.toE (M := M) x, ?_⟩
    rw [quotientEvalPMCompletion_coe]
    rfl
  · have hbase : Set.range (quotientEval M) ⊆ Set.range (quotientEvalPMCompletion M) := by
      rintro y ⟨x, rfl⟩
      refine ⟨(PMDomain.ofE (M := M) x :
        UniformSpace.Completion (PMDomain E M)), ?_⟩
      rw [quotientEvalPMCompletion_coe]
      rfl
    have hclosed : IsClosed (Set.range (quotientEvalPMCompletion M)) := by
      apply (quotientEvalPMCompletionIsometry M).isometry.antilipschitz.isClosed_range
      exact (quotientEvalPMCompletionIsometry M).isometry.uniformContinuous
    exact closure_minimal hbase hclosed

/-- The canonical dense map from the original normed space into the p_M completion. -/
def pMCompletionLinear : E →ₗ[ℝ] UniformSpace.Completion (PMDomain E M) where
  toFun x := (PMDomain.ofE (M := M) x : UniformSpace.Completion (PMDomain E M))
  map_add' x y := by
    rw [← UniformSpace.Completion.coe_add]
    have h : PMDomain.ofE (M := M) (x + y) =
        PMDomain.ofE (M := M) x + PMDomain.ofE (M := M) y := by
      apply PMDomain.ext (M := M)
      simp [PMDomain.toE_add, PMDomain.toE_ofE]
    exact congrArg (fun z : PMDomain E M =>
      (z : UniformSpace.Completion (PMDomain E M))) h
  map_smul' c x := by
    rw [← UniformSpace.Completion.coe_smul]
    have h : PMDomain.ofE (M := M) (c • x) =
        c • PMDomain.ofE (M := M) x := by
      apply PMDomain.ext (M := M)
      simp [PMDomain.toE_smul, PMDomain.toE_ofE]
    exact congrArg (fun z : PMDomain E M =>
      (z : UniformSpace.Completion (PMDomain E M))) h

/-- The natural continuous embedding of E into its p_M completion. -/
noncomputable def jM : E →L[ℝ] UniformSpace.Completion (PMDomain E M) :=
  (pMCompletionLinear M).mkContinuous 1 (by
    intro x
    rw [one_mul]
    calc
      ‖pMCompletionLinear M x‖ = ‖PMDomain.ofE (M := M) x‖ := by
        change ‖(PMDomain.ofE (M := M) x : UniformSpace.Completion (PMDomain E M))‖ = _
        rw [UniformSpace.Completion.norm_coe]
      _ = pM M x := by rw [pMDomain_norm_eq M, PMDomain.toE_ofE]
      _ = ‖evalRestrict M x‖ := pM_eq_evalRestrict_norm M x
      _ ≤ ‖x‖ := evalRestrict_norm_apply M x)

@[simp] theorem jM_apply (x : E) :
    jM M x = (PMDomain.ofE (M := M) x : UniformSpace.Completion (PMDomain E M)) := rfl

theorem jM_norm_apply (x : E) : ‖jM M x‖ = pM M x := by
  rw [jM_apply, UniformSpace.Completion.norm_coe, pMDomain_norm_eq M,
    PMDomain.toE_ofE]

/-- Pullback along j_M from the continuous dual of the completion to the weak dual of E. -/
noncomputable def jMstar (Ψ : StrongDual ℝ (UniformSpace.Completion (PMDomain E M))) :
    WeakDual ℝ E :=
  StrongDual.toWeakDual (Ψ.comp (jM M))

def pMFunctionalLinear (φ : WeakDual ℝ E) : PMDomain E M →ₗ[ℝ] ℝ where
  toFun y := φ (PMDomain.toE (M := M) y)
  map_add' x y := by simp [PMDomain.toE_add]
  map_smul' c x := by simp [PMDomain.toE_smul]

/-- The unit ball of the completion dual pulls back to the p_M-dominated dual ball. -/
theorem completionDual_unitBall_image_eq_dominated :
    (jMstar M) '' {Ψ : StrongDual ℝ (UniformSpace.Completion (PMDomain E M)) | ‖Ψ‖ ≤ 1} =
      pMDominatedDualBall M := by
  apply Subset.antisymm
  · rintro φ ⟨Ψ, hΨ, rfl⟩ x
    change ‖Ψ (jM M x)‖ ≤ pM M x
    calc
      ‖Ψ (jM M x)‖ ≤ ‖Ψ‖ * ‖jM M x‖ := ContinuousLinearMap.le_opNorm Ψ _
      _ ≤ 1 * ‖jM M x‖ := mul_le_mul_of_nonneg_right hΨ (norm_nonneg _)
      _ = pM M x := by rw [jM_norm_apply, one_mul]
  · intro φ hφ
    have hbound (y : PMDomain E M) :
        ‖pMFunctionalLinear M φ y‖ ≤ 1 * ‖y‖ := by
      rw [one_mul]
      calc
        ‖pMFunctionalLinear M φ y‖ = ‖φ (PMDomain.toE (M := M) y)‖ := rfl
        _ ≤ pM M (PMDomain.toE (M := M) y) := hφ (PMDomain.toE (M := M) y)
        _ = ‖y‖ := (pMDomain_norm_eq M y).symm
    let f : PMDomain E M →L[ℝ] ℝ := (pMFunctionalLinear M φ).mkContinuous 1 hbound
    have hExt (z : UniformSpace.Completion (PMDomain E M)) :
        ‖f.fromCompletion z‖ ≤ ‖z‖ := by
      refine UniformSpace.Completion.induction_on z
        (isClosed_le
          (continuous_norm.comp f.fromCompletion.continuous)
          continuous_norm) ?_
      intro y
      rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
      change ‖pMFunctionalLinear M φ y‖ ≤ ‖y‖
      simpa only [one_mul] using hbound y
    have hnorm : ‖f.fromCompletion‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      simpa only [one_mul] using hExt z
    refine ⟨f.fromCompletion, hnorm, ?_⟩
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext x
    simp [jMstar, jM_apply, f, pMFunctionalLinear, PMDomain.toE_ofE]

private theorem jMstar_smul (c : ℝ)
    (Ψ : StrongDual ℝ (UniformSpace.Completion (PMDomain E M))) :
    jMstar M (c • Ψ) = c • jMstar M Ψ := by
  apply (WeakDual.toStrongDual_inj _ _).mp
  ext x
  simp [jMstar]

theorem range_jMstar_eq_iUnion_dilates_dominated :
    Set.range (jMstar M) =
      ⋃ n : ℕ,
        (fun φ : WeakDual ℝ E => ((n + 1 : ℕ) : ℝ) • φ) '' pMDominatedDualBall M := by
  ext φ
  constructor
  · rintro ⟨Ψ, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖Ψ‖
    let c : ℝ := ((n + 1 : ℕ) : ℝ)
    have hcpos : 0 < c := by
      dsimp [c]
      exact_mod_cast Nat.succ_pos n
    have hbound : ‖Ψ‖ ≤ c := by
      exact le_trans (le_of_lt hn) (by
        change (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
        exact_mod_cast Nat.le_succ n)
    have hscaled : ‖c⁻¹ • Ψ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
      calc
        c⁻¹ * ‖Ψ‖ ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hcpos.le)
        _ = 1 := by field_simp [hcpos.ne']
    have hdom : jMstar M (c⁻¹ • Ψ) ∈ pMDominatedDualBall M := by
      rw [← completionDual_unitBall_image_eq_dominated M]
      exact ⟨c⁻¹ • Ψ, hscaled, rfl⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨jMstar M (c⁻¹ • Ψ), hdom, ?_⟩
    change c • jMstar M (c⁻¹ • Ψ) = jMstar M Ψ
    rw [jMstar_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  · intro hφ
    obtain ⟨n, hφ⟩ := Set.mem_iUnion.mp hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    have hψ' : ψ ∈
        (jMstar M) '' {Ψ : StrongDual ℝ (UniformSpace.Completion (PMDomain E M)) | ‖Ψ‖ ≤ 1} := by
      rwa [completionDual_unitBall_image_eq_dominated M]
    obtain ⟨Ψ, hΨ, hEq⟩ := hψ'
    refine ⟨((n + 1 : ℕ) : ℝ) • Ψ, ?_⟩
    rw [jMstar_smul, hEq]

theorem range_jMstar_eq_first :
    Set.range (jMstar M) = WeakStarDerivative.first (pMWeakSubspace M) := by
  rw [range_jMstar_eq_iUnion_dilates_dominated M,
    first_eq_iUnion_integer_dilates_unitBallClosure,
    pMWeakUnitBall_closure_eq_dominated]

#check range_jMstar_eq_iUnion_dilates_dominated
#print axioms range_jMstar_eq_iUnion_dilates_dominated
#check range_jMstar_eq_first
#print axioms range_jMstar_eq_first

#check jM
#check jMstar
#check pMFunctionalLinear
#check completionDual_unitBall_image_eq_dominated
#print axioms pMCompletionLinear
#print axioms jM
#print axioms jMstar
#print axioms pMFunctionalLinear
#print axioms completionDual_unitBall_image_eq_dominated
#check quotientEvalPMCompletion
#check quotientEvalPMCompletion_norm
#check quotientEvalPMCompletionIsometry
#check quotientEvalPM_range
#check quotientEvalPMCompletion_range_eq_closure
#print axioms quotientEvalPMCompletion_norm
#print axioms quotientEvalPMCompletion_range_eq_closure

end CompletionExtension
#print axioms pMEvaluation_injective_iff_total
#print axioms pMDomain_norm_eq
#print axioms quotientEvalPM_norm
#print axioms quotientEvalPMIsometry
#print axioms continuousLinearMap_norm_eq_unitBall_sSup
#print axioms pM_eq_evalRestrict_norm
end EvaluationRestriction
end
end CanonicalModels
end Papers.ComplexityPolishSubgroups20261115

open Filter Set
open scoped Topology

namespace WeakStarDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- Algebraic linear forms obtained as pointwise limits of sequences from `L`. -/
def sourceFormSequentialClosure (L : Set (V →ₗ[ℝ] ℝ)) : Set (V →ₗ[ℝ] ℝ) :=
  {f | ∃ u : ℕ → V →ₗ[ℝ] ℝ, (∀ n, u n ∈ L) ∧
    ∀ v, Filter.Tendsto (fun n => u n v) atTop (𝓝 (f v))}

/-- Pullback to the Banach model, represented in its weak dual. -/
def sourceFormPullbackImage (u : E →L[ℝ] V)
    (L : Set (V →ₗ[ℝ] ℝ)) : Set (WeakDual ℝ E) :=
  {φ | ∃ f, f ∈ L ∧
    f.comp u.toLinearMap = (WeakDual.toStrongDual φ).toLinearMap}

/-- A pointwise limit of continuous pullbacks is continuous when the domain is Banach.
The codomain of `u` is an arbitrary topological real vector space. -/
theorem sourcePullback_pointwiseLimit_continuous [CompleteSpace E]
    (u : E →L[ℝ] V)
    (f : V →ₗ[ℝ] ℝ)
    (fseq : ℕ → V →ₗ[ℝ] ℝ)
    (hcont : ∀ n, ∃ g : E →L[ℝ] ℝ,
      g.toLinearMap = (fseq n).comp u.toLinearMap)
    (hlim : ∀ v, Filter.Tendsto (fun n => fseq n v) atTop (𝓝 (f v))) :
    ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp u.toLinearMap := by
  choose g hg using hcont
  let q : ℕ → E →L[ℝ] ℝ := fun n => g n
  have hq (n : ℕ) : (q n).toLinearMap = (fseq n).comp u.toLinearMap := hg n
  have hpoint (x : E) :
      Filter.Tendsto (fun n => q n x) atTop (𝓝 (f (u x))) := by
    have heval (n : ℕ) : q n x = fseq n (u x) := by
      have hh := congrArg (fun L : E →ₗ[ℝ] ℝ => L x) (hq n)
      simpa using hh
    simpa only [heval] using hlim (u x)
  have hpointBound : ∀ x, ∃ C, ∀ n, ‖q n x‖ ≤ C := by
    intro x
    have hbdd : Bornology.IsBounded (Set.range fun n => q n x) :=
      Metric.isBounded_range_of_tendsto (fun n => q n x) (hpoint x)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    refine ⟨C + ‖q 0 x‖, ?_⟩
    intro n
    calc
      ‖q n x‖ = dist (q n x) 0 := by rw [dist_zero_right]
      _ ≤ dist (q n x) (q 0 x) + dist (q 0 x) 0 := dist_triangle _ _ _
      _ ≤ C + ‖q 0 x‖ := by
        gcongr
        · exact hC ⟨n, rfl⟩ ⟨0, rfl⟩
        · rw [dist_zero_right]
  obtain ⟨C, hC⟩ := banach_steinhaus hpointBound
  have hbounded : Bornology.IsBounded (Set.range q) := by
    apply Metric.isBounded_iff.mpr
    refine ⟨2 * C, ?_⟩
    intro a ha b hb
    rcases ha with ⟨n, rfl⟩
    rcases hb with ⟨m, rfl⟩
    calc
      dist (q n) (q m) = ‖q n - q m‖ := dist_eq_norm _ _
      _ ≤ ‖q n‖ + ‖q m‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC n) (hC m)
      _ = 2 * C := by ring
  let limitMap : E →L[ℝ] ℝ :=
    ContinuousLinearMap.ofTendstoOfBoundedRange (fun x => f (u x)) q
      (tendsto_pi_nhds.mpr hpoint) hbounded
  refine ⟨limitMap, ?_⟩
  ext x
  simp [limitMap]

/-- Pullback of a one-step source pointwise-limit class equals the weak-star sequential
closure of the pullbacks, for a continuous linear surjection onto the source space. -/
theorem sourceFormSequentialClosure_pullbackImage_eq [CompleteSpace E]
    (u : E →L[ℝ] V) (hu : Function.Surjective u)
    (L : Set (V →ₗ[ℝ] ℝ))
    (hcont : ∀ f, f ∈ L → ∃ g : E →L[ℝ] ℝ,
      g.toLinearMap = f.comp u.toLinearMap) :
    sourceFormPullbackImage u (sourceFormSequentialClosure L) =
      sequentialClosure (E := E) (sourceFormPullbackImage u L) := by
  ext φ
  constructor
  · rintro ⟨f, ⟨fseq, hfseq, hlim⟩, hpb⟩
    have hcontseq : ∀ n, ∃ g : E →L[ℝ] ℝ,
        g.toLinearMap = (fseq n).comp u.toLinearMap := by
      intro n
      exact hcont (fseq n) (hfseq n)
    obtain ⟨g, hg⟩ := sourcePullback_pointwiseLimit_continuous u f fseq hcontseq hlim
    have hlinear : g.toLinearMap = (WeakDual.toStrongDual φ).toLinearMap := hg.trans hpb
    have hgφ : g = WeakDual.toStrongDual φ := by
      ext x
      exact congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hlinear
    have hweak : StrongDual.toWeakDual g = φ := by
      rw [hgφ]
      exact WeakDual.toWeakDual_toStrongDual φ
    let gseq : ℕ → E →L[ℝ] ℝ := fun n => Classical.choose (hcontseq n)
    have hgseq (n : ℕ) : (gseq n).toLinearMap =
        (fseq n).comp u.toLinearMap := Classical.choose_spec (hcontseq n)
    let useq : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (gseq n)
    have hmem (n : ℕ) : useq n ∈ sourceFormPullbackImage u L := by
      refine ⟨fseq n, hfseq n, ?_⟩
      change (fseq n).comp u.toLinearMap =
        (WeakDual.toStrongDual (useq n)).toLinearMap
      simpa [useq, gseq] using (hgseq n).symm
    have hpoint : ∀ x, Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) := by
      intro x
      have heval (n : ℕ) : useq n x = fseq n (u x) := by
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hgseq n)
        simpa [useq, gseq] using hh
      have hlimit : φ x = f (u x) := by
        calc
          φ x = g x := by
            have hh := congrArg (fun ψ : WeakDual ℝ E => ψ x) hweak
            simpa using hh.symm
          _ = f (u x) := by
            have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hg
            simpa using hh
      simpa only [heval, hlimit] using hlim (u x)
    exact ⟨useq, hmem, weakDual_tendsto_of_pointwise useq φ hpoint⟩
  · rintro ⟨useq, huφ, huT⟩
    choose f hf hf_pb using huφ
    let q : E →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ).toLinearMap
    have hEval (x : E) :
        Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) := by
      have hh := (WeakBilin.eval_continuous (topDualPairing ℝ E) x).continuousAt.tendsto.comp huT
      change Filter.Tendsto (fun n => useq n x) atTop (𝓝 (φ x)) at hh
      exact hh
    have hker : LinearMap.ker u.toLinearMap ≤ LinearMap.ker q := by
      intro x hx
      change q x = 0
      have hx0 : u.toLinearMap x = 0 := LinearMap.mem_ker.mp hx
      have hzero (n : ℕ) : useq n x = 0 := by
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hf_pb n)
        have hxy : f n (u.toLinearMap x) = useq n x := by simpa using hh
        simpa [hx0] using hxy.symm
      have hconst : Filter.Tendsto (fun _ : ℕ => 0) atTop (𝓝 (φ x)) := by
        simpa only [hzero] using hEval x
      have huniq := tendsto_nhds_unique hconst tendsto_const_nhds
      simpa [q] using huniq
    obtain ⟨f0, hf0⟩ :=
      factor_linear_map_of_surjective u.toLinearMap hu q hker
    have hlim0 (v : V) : Filter.Tendsto (fun n => f n v) atTop (𝓝 (f0 v)) := by
      obtain ⟨x, hx⟩ := hu v
      have heval (n : ℕ) : f n v = useq n x := by
        rw [← hx]
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) (hf_pb n)
        simpa using hh
      have hlimit : f0 v = φ x := by
        rw [← hx]
        have hh := congrArg (fun T : E →ₗ[ℝ] ℝ => T x) hf0
        simpa [q] using hh
      simpa only [heval, hlimit] using hEval x
    have hseq : f0 ∈ sourceFormSequentialClosure L := ⟨f, hf, hlim0⟩
    refine ⟨f0, hseq, ?_⟩
    exact hf0

end WeakStarDerivative

#check WeakStarDerivative.sourcePullback_pointwiseLimit_continuous
#print axioms WeakStarDerivative.sourcePullback_pointwiseLimit_continuous
#check WeakStarDerivative.sourceFormSequentialClosure_pullbackImage_eq
#print axioms WeakStarDerivative.sourceFormSequentialClosure_pullbackImage_eq

namespace WeakStarDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The continuous linear forms on the source locally convex space. -/
def sourceContinuousLinearForms : Set (V →ₗ[ℝ] ℝ) :=
  {f | ∃ g : V →L[ℝ] ℝ, g.toLinearMap = f}

/-- Pullback of the continuous dual of V to the Banach model E. -/
def sourceContinuousDualPullback (u : E →L[ℝ] V) : Set (WeakDual ℝ E) :=
  {φ | ∃ g : V →L[ℝ] ℝ,
    g.comp u = WeakDual.toStrongDual φ}

/-- The exact Definition 12 linear-class hierarchy on V: continuous forms at zero,
pointwise sequential limits at successors, and the cumulative source recurrence. -/
noncomputable def sourceLinearClassHierarchy (u : E →L[ℝ] V) :
    Papers.ComplexityPolishSubgroups20261115.CountableOrdinal → Set (V →ₗ[ℝ] ℝ) :=
  WellFoundedLT.fix (α := Papers.ComplexityPolishSubgroups20261115.CountableOrdinal)
    fun ξ prev =>
      if ξ.val = 0 then sourceContinuousLinearForms (V := V) else
        ⋃ ζ : {η : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal // η < ξ},
          sourceFormSequentialClosure (prev ζ.1 ζ.2)

theorem sourceLinearClassHierarchy_eq (u : E →L[ℝ] V)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    sourceLinearClassHierarchy u ξ =
      if ξ.val = 0 then sourceContinuousLinearForms (V := V) else
        ⋃ ζ : {η : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal // η < ξ},
          sourceFormSequentialClosure (sourceLinearClassHierarchy u ζ.1) := by
  rw [sourceLinearClassHierarchy, WellFoundedLT.fix_eq]

theorem sourceFormPullbackImage_sourceContinuousLinearForms (u : E →L[ℝ] V) :
    sourceFormPullbackImage u (sourceContinuousLinearForms (V := V)) =
      sourceContinuousDualPullback u := by
  ext φ
  constructor
  · rintro ⟨f, ⟨g, hgf⟩, hpb⟩
    refine ⟨g, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    have h1 : g (u x) = f (u x) :=
      congrArg (fun q : V →ₗ[ℝ] ℝ => q (u x)) hgf
    have h2 : f (u x) = (WeakDual.toStrongDual φ) x := by
      have hh := congrArg (fun q : E →ₗ[ℝ] ℝ => q x) hpb
      simpa using hh
    exact h1.trans h2
  · rintro ⟨g, hpb⟩
    refine ⟨g.toLinearMap, ⟨g, rfl⟩, ?_⟩
    ext x
    have hh := congrArg (fun T : E →L[ℝ] ℝ => T x) hpb
    simpa using hh

theorem sourceFormPullbackImage_iUnion {ι : Type*} (u : E →L[ℝ] V)
    (K : ι → Set (V →ₗ[ℝ] ℝ)) :
    sourceFormPullbackImage u (⋃ i, K i) = ⋃ i, sourceFormPullbackImage u (K i) := by
  ext φ
  simp only [sourceFormPullbackImage, Set.mem_iUnion]
  constructor
  · rintro ⟨f, ⟨i, hfi⟩, hpb⟩
    exact ⟨i, f, hfi, hpb⟩
  · rintro ⟨i, f, hfi, hpb⟩
    exact ⟨f, ⟨i, hfi⟩, hpb⟩

theorem sourceLinearClassHierarchy_pullback_continuous [CompleteSpace E]
    (u : E →L[ℝ] V)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    ∀ f, f ∈ sourceLinearClassHierarchy u ξ →
      ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp u.toLinearMap := by
  refine WellFoundedLT.induction
    (motive := fun ξ => ∀ f, f ∈ sourceLinearClassHierarchy u ξ →
      ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f.comp u.toLinearMap)
    ξ ?_
  intro ξ ih f hf
  rw [sourceLinearClassHierarchy_eq] at hf
  by_cases hzero : ξ.val = 0
  · simp only [if_pos hzero] at hf
    change ∃ g : V →L[ℝ] ℝ, g.toLinearMap = f at hf
    obtain ⟨g, hg⟩ := hf
    refine ⟨g.comp u, ?_⟩
    change g.toLinearMap.comp u.toLinearMap = _
    rw [hg]
  · simp only [if_neg hzero, Set.mem_iUnion] at hf
    rcases hf with ⟨η, hη⟩
    rcases hη with ⟨fseq, hfseq, hlim⟩
    have hcontseq (n : ℕ) :
        ∃ g : E →L[ℝ] ℝ, g.toLinearMap = (fseq n).comp u.toLinearMap :=
      ih η.1 η.2 (fseq n) (hfseq n)
    exact sourcePullback_pointwiseLimit_continuous u f fseq hcontseq hlim

theorem sourceLinearClassHierarchy_pullbackImage_eq [CompleteSpace E]
    (u : E →L[ℝ] V) (hu : Function.Surjective u)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal) :
    sourceFormPullbackImage u (sourceLinearClassHierarchy u ξ) =
      sourceStyleTransfinite (E := E) (sourceContinuousDualPullback u) ξ := by
  refine WellFoundedLT.induction
    (motive := fun ξ =>
      sourceFormPullbackImage u (sourceLinearClassHierarchy u ξ) =
        sourceStyleTransfinite (E := E) (sourceContinuousDualPullback u) ξ)
    ξ ?_
  intro ξ ih
  rw [sourceLinearClassHierarchy_eq, sourceStyleTransfinite_eq]
  by_cases hzero : ξ.val = 0
  · simp only [if_pos hzero]
    exact sourceFormPullbackImage_sourceContinuousLinearForms u
  · simp only [if_neg hzero]
    rw [sourceFormPullbackImage_iUnion]
    apply Set.iUnion_congr
    intro η
    rw [sourceFormSequentialClosure_pullbackImage_eq u hu
      (sourceLinearClassHierarchy u η.1)
      (sourceLinearClassHierarchy_pullback_continuous u η.1)]
    rw [ih η.1 η.2]

theorem sourceLinearClassHierarchy_iff_localDerivedPullback
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : E →L[ℝ] V) (hu : Function.Surjective u)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal)
    (f : V →ₗ[ℝ] ℝ) :
    f ∈ sourceLinearClassHierarchy u ξ ↔
      ∃ g : E →L[ℝ] ℝ,
        g.toLinearMap = f.comp u.toLinearMap ∧
        StrongDual.toWeakDual g ∈
          transfinite (E := E) (sourceContinuousDualPullback u) ξ := by
  have himage := sourceLinearClassHierarchy_pullbackImage_eq u hu ξ
  constructor
  · intro hf
    obtain ⟨g, hcomp⟩ := sourceLinearClassHierarchy_pullback_continuous u ξ f hf
    refine ⟨g, hcomp, ?_⟩
    have hmem : StrongDual.toWeakDual g ∈
        sourceFormPullbackImage u (sourceLinearClassHierarchy u ξ) :=
      ⟨f, hf, by simpa [hcomp]⟩
    rw [himage] at hmem
    rw [sourceStyleTransfinite_eq_transfinite] at hmem
    exact hmem
  · rintro ⟨g, hcomp, hmem⟩
    have hmem' : StrongDual.toWeakDual g ∈
        sourceStyleTransfinite (E := E) (sourceContinuousDualPullback u) ξ := by
      rw [sourceStyleTransfinite_eq_transfinite]
      exact hmem
    rw [← himage] at hmem'
    obtain ⟨f', hf', hpb⟩ := hmem'
    have hcomp' : f'.comp u.toLinearMap = f.comp u.toLinearMap := by
      calc
        f'.comp u.toLinearMap = (WeakDual.toStrongDual (StrongDual.toWeakDual g)).toLinearMap := hpb
        _ = g.toLinearMap := by ext x; rfl
        _ = f.comp u.toLinearMap := hcomp
    have heq : f' = f := by
      ext v
      obtain ⟨x, hx⟩ := hu v
      have h := congrArg (fun q : E →ₗ[ℝ] ℝ => q x) hcomp'
      change f' (u x) = f (u x) at h
      simpa [hx] using h
    simpa [heq] using hf'

#check sourceContinuousLinearForms
#check sourceContinuousDualPullback
#check sourceLinearClassHierarchy_pullbackImage_eq
#check sourceLinearClassHierarchy_iff_localDerivedPullback
#print axioms sourceLinearClassHierarchy_pullbackImage_eq
#print axioms sourceLinearClassHierarchy_iff_localDerivedPullback

end WeakStarDerivative


namespace WeakStarDerivative

/-- Corollary 26's algebraic pullback statement for a source space realized as the actual
range of an operator into an arbitrary polynormable locally convex target. The right side is
the manuscript's derived adjoint hierarchy `(A* F*)_(ξ)`. -/
theorem sourceLinearClassHierarchy_iff_adjointDerivedPullback_general
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [PolynormableSpace ℝ F]
    (A : E →L[ℝ] F)
    (ξ : Papers.ComplexityPolishSubgroups20261115.CountableOrdinal)
    (f : LinearMap.range A.toLinearMap →ₗ[ℝ] ℝ) :
    f ∈ sourceLinearClassHierarchy A.rangeRestrict ξ ↔
      ∃ g : E →L[ℝ] ℝ,
        g.toLinearMap = f.comp A.rangeRestrict.toLinearMap ∧
        StrongDual.toWeakDual g ∈ transfinite (E := E) (adjointImage A) ξ := by
  have hlocal := sourceLinearClassHierarchy_iff_localDerivedPullback
    (u := A.rangeRestrict)
    (hu := LinearMap.surjective_rangeRestrict A.toLinearMap) ξ f
  have hdual : sourceContinuousDualPullback A.rangeRestrict = adjointImage A := by
    change rangeContinuousDualPullback A = adjointImage A
    exact rangeContinuousDualPullback_eq_adjointImage A
  simpa only [hdual] using hlocal

#check sourceLinearClassHierarchy_iff_adjointDerivedPullback_general
#print axioms sourceLinearClassHierarchy_iff_adjointDerivedPullback_general

end WeakStarDerivative

