/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in External/TauCeti/LICENSE.
Adaptation to the paper's Haar L1 interface and null quotient, 2026.
-/
module
public import Papers.PedersenFellMooreRanks.Helpers.FullGroupCStarTypes
public import Papers.PedersenFellMooreRanks.Helpers.UniversalCStarCompletion
public import Papers.PedersenFellMooreRanks.Helpers.GroupCyclicSubrepresentation
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Universal C*-seminorm completion of the actual Haar L1 algebra

The supremum and C*-identity proofs adapt TauCeti commit
7550358f47732d3a41117cdb6dc90d7aae03dcad,
Analysis/CStarAlgebra/Action/Covariant/FullSeminorm.lean, lines 94-190.
The completion uses the proved generic construction in UniversalCStarCompletion.
No compact-support/L1 identification is assumed.
-/

@[expose] public section

noncomputable section
universe u v w

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

namespace HaarUniversal

/-- For [a locally compact group](hyp:G), [a Haar integrable-function algebra](hyp:L1), and
[a strongly continuous unitary representation](hyp:π), the [operator seminorm](goal) assigns
to each integrable function the operator norm of its integrated action. -/
def operatorSeminorm (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) : Seminorm ℂ (HaarL1 G) :=
  (normSeminorm ℂ (π.H →L[ℂ] π.H)).comp (integratedL1FormFor G L1 π).toLinearMap

/-- [The operator seminorms arising from all strongly continuous unitary representations
are bounded above by a common seminorm](goal). -/
lemma operators_bddAbove (L1 : HaarL1GroupAlgebraData G) :
    BddAbove (Set.range (operatorSeminorm G L1)) := by
  refine ⟨normSeminorm ℂ _, ?_⟩
  rintro _ ⟨π, rfl⟩ f
  exact_mod_cast (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).norm_le f

/-- For [a locally compact group](hyp:G) with [a Haar integrable-function algebra](hyp:L1),
the [universal operator seminorm](goal) is the supremum of the operator seminorms of all
strongly continuous unitary representations on Hilbert spaces in the group's universe. -/
def seminorm (L1 : HaarL1GroupAlgebraData G) : Seminorm ℂ (HaarL1 G) :=
  sSup (Set.range (operatorSeminorm G L1))

/-- [The operator norm of an integrable function's action in any strongly continuous unitary
representation in the group's universe is at most its universal operator seminorm](goal). -/
lemma operator_le (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (f : HaarL1 G) :
    ‖integratedL1FormFor G L1 π f‖ ≤ seminorm G L1 f :=
  le_csSup (operators_bddAbove G L1) (Set.mem_range_self π) f

/-- If [a real bound is nonnegative](hyp:hc) and [every strongly continuous unitary
representation in the group's universe gives the function an operator norm at most that
bound](hyp:h), then [the function's universal operator seminorm is at most that bound](goal). -/
lemma seminorm_le (L1 : HaarL1GroupAlgebraData G) {f : HaarL1 G} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      ‖integratedL1FormFor G L1 π f‖ ≤ c) : seminorm G L1 f ≤ c := by
  rw [seminorm, Seminorm.sSup_apply (operators_bddAbove G L1)]
  apply Real.iSup_le _ hc
  rintro ⟨_, π, rfl⟩
  exact h π

/-- [The universal operator seminorm of an integrable function equals the previously defined
universal group C*-seminorm, viewed as a real number](goal). -/
lemma seminorm_eq_universal (L1 : HaarL1GroupAlgebraData G) (f : HaarL1 G) :
    seminorm G L1 f = (universalGroupCStarSeminorm G L1 f : ℝ) := by
  have hb : BddAbove (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
      ‖integratedL1FormFor G L1 π f‖₊) := by
    refine ⟨‖f‖₊, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).norm_le f
  apply le_antisymm
  · apply seminorm_le G L1 (NNReal.coe_nonneg _) fun π ↦ ?_
    exact_mod_cast (le_csSup hb (Set.mem_range_self π))
  · exact_mod_cast (csSup_le' (fun _ ⟨π, hπ⟩ ↦ hπ ▸ (show
      ‖integratedL1FormFor G L1 π f‖₊ ≤ ⟨seminorm G L1 f, apply_nonneg _ _⟩ by
        exact_mod_cast operator_le G L1 π f)) :
      universalGroupCStarSeminorm G L1 f ≤ ⟨seminorm G L1 f, apply_nonneg _ _⟩)

/-- [The universal operator seminorm of a convolution is at most the product of the
universal operator seminorms of its two factors](goal). -/
lemma mul_le (L1 : HaarL1GroupAlgebraData G) (f g : HaarL1 G) :
    seminorm G L1 (L1.convolution f g) ≤ seminorm G L1 f * seminorm G L1 g := by
  apply seminorm_le G L1 (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  intro π
  have hm :=
    (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_convolution f g
  change integratedL1FormFor G L1 π (L1.convolution f g) =
    integratedL1FormFor G L1 π f * integratedL1FormFor G L1 π g at hm
  rw [hm]
  exact (norm_mul_le _ _).trans (mul_le_mul (operator_le G L1 π f)
    (operator_le G L1 π g) (norm_nonneg _) (apply_nonneg _ _))

/-- [Applying the involution to an integrable function leaves its universal operator
seminorm unchanged](goal). -/
lemma star_eq (L1 : HaarL1GroupAlgebraData G) (f : HaarL1 G) :
    seminorm G L1 (L1.involution f) = seminorm G L1 f := by
  have key (g : HaarL1 G) : seminorm G L1 (L1.involution g) ≤ seminorm G L1 g := by
    apply seminorm_le G L1 (apply_nonneg _ _)
    intro π
    have hs :=
      (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_involution g
    change integratedL1FormFor G L1 π (L1.involution g) =
      star (integratedL1FormFor G L1 π g) at hs
    rw [hs]
    exact (norm_star (integratedL1FormFor G L1 π g)).le.trans (operator_le G L1 π g)
  exact le_antisymm (key f) (by simpa only [L1.involution_involution] using key (L1.involution f))

/-- [The universal operator seminorm of the convolution of a function's involution with
the function itself equals the square of the function's universal operator seminorm](goal). -/
lemma cstar (L1 : HaarL1GroupAlgebraData G) (f : HaarL1 G) :
    seminorm G L1 (L1.convolution (L1.involution f) f) =
      seminorm G L1 f * seminorm G L1 f := by
  refine le_antisymm ((mul_le G L1 _ _).trans_eq (by rw [star_eq])) ?_
  have hsqrt : seminorm G L1 f ≤
      Real.sqrt (seminorm G L1 (L1.convolution (L1.involution f) f)) := by
    apply seminorm_le G L1 (Real.sqrt_nonneg _)
    intro π
    refine Real.le_sqrt_of_sq_le ?_
    have hm := (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_convolution
      (L1.involution f) f
    have hs :=
      (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_involution f
    change integratedL1FormFor G L1 π (L1.convolution (L1.involution f) f) =
      integratedL1FormFor G L1 π (L1.involution f) * integratedL1FormFor G L1 π f at hm
    change integratedL1FormFor G L1 π (L1.involution f) =
      star (integratedL1FormFor G L1 π f) at hs
    rw [sq, ← CStarRing.norm_star_mul_self, ← hs, ← hm]
    exact operator_le G L1 π _
  calc seminorm G L1 f * seminorm G L1 f
      ≤ Real.sqrt (seminorm G L1 (L1.convolution (L1.involution f) f)) *
          Real.sqrt (seminorm G L1 (L1.convolution (L1.involution f) f)) :=
        mul_le_mul hsqrt hsqrt (apply_nonneg _ _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (apply_nonneg _ _)

end HaarUniversal
end Papers.PedersenFellMooreRanks



namespace Papers.PedersenFellMooreRanks


variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

namespace HaarUniversal

/-- For [a locally compact group](hyp:G) and [a choice of Haar convolution and
involution](hyp:_L1), the [underlying space of the Haar algebra](goal) is the space of
complex integrable functions modulo equality almost everywhere. -/
def Algebra (_L1 : HaarL1GroupAlgebraData G) : Type u := HaarL1 G

variable {G}

/-- For [a Haar integrable-function algebra](hyp:L1), its [commutative additive group
structure](goal) is inherited from integrable functions. -/
instance (L1 : HaarL1GroupAlgebraData G) : AddCommGroup (Algebra G L1) :=
  inferInstanceAs (AddCommGroup (HaarL1 G))

/-- For [a Haar integrable-function algebra](hyp:L1), [multiplication](goal) is convolution. -/
instance (L1 : HaarL1GroupAlgebraData G) : Mul (Algebra G L1) := ⟨L1.convolution⟩

/-- For [a Haar integrable-function algebra](hyp:L1), addition and convolution give a
[ring structure without a required multiplicative identity](goal). -/
instance (L1 : HaarL1GroupAlgebraData G) : NonUnitalRing (Algebra G L1) where
  __ : AddCommGroup (Algebra G L1) := inferInstance
  mul_assoc := L1.convolution_assoc
  zero_mul f := by
    change L1.convolution 0 f = 0
    simpa only [zero_smul] using L1.convolution_smul_left 0 0 f
  mul_zero f := by
    change L1.convolution f 0 = 0
    simpa only [zero_smul] using L1.convolution_smul_right 0 f 0
  left_distrib := L1.convolution_add_right
  right_distrib := L1.convolution_add_left

/-- For [a Haar integrable-function algebra](hyp:L1), the [complex vector-space
structure](goal) is inherited from integrable functions. -/
instance (L1 : HaarL1GroupAlgebraData G) : Module ℂ (Algebra G L1) :=
  inferInstanceAs (Module ℂ (HaarL1 G))

/-- For [a Haar integrable-function algebra](hyp:L1), its specified involution gives the
[ring involution that preserves addition and reverses the order of convolution](goal). -/
instance (L1 : HaarL1GroupAlgebraData G) : StarRing (Algebra G L1) where
  star := L1.involution
  star_involutive := L1.involution_involution
  star_mul := L1.involution_convolution
  star_add := L1.involution_add

/-- For [a Haar integrable-function algebra](hyp:L1), [the involution of a complex scalar
multiple is the conjugate scalar times the involution of the function](goal). -/
instance (L1 : HaarL1GroupAlgebraData G) : StarModule ℂ (Algebra G L1) where
  star_smul := L1.involution_smul

/-- For [a Haar integrable-function algebra](hyp:L1), [scaling the left factor of a
convolution scales the convolution by the same complex scalar](goal). -/
instance (L1 : HaarL1GroupAlgebraData G) : IsScalarTower ℂ (Algebra G L1) (Algebra G L1) where
  smul_assoc := L1.convolution_smul_left

/-- For [a Haar integrable-function algebra](hyp:L1), [scaling the right factor of a
convolution scales the convolution by the same complex scalar](goal). -/
instance (L1 : HaarL1GroupAlgebraData G) : SMulCommClass ℂ (Algebra G L1) (Algebra G L1) where
  smul_comm c x y := (L1.convolution_smul_right c x y).symm

variable (G)

/-- For [a locally compact group](hyp:G) and [its Haar integrable-function algebra](hyp:L1),
the [data for the canonical C*-completion](goal) consist of the universal operator seminorm
together with its multiplicative bound, invariance under involution, and C*-identity. -/
def data (L1 : HaarL1GroupAlgebraData G) : CanonicalCStarCompletion.Data (Algebra G L1) where
  seminorm := seminorm G L1
  mul_le := mul_le G L1
  star_eq := star_eq G L1
  cstar := cstar G L1

/-- For [a locally compact group](hyp:G) and [its Haar integrable-function algebra](hyp:L1),
the [full group C*-completion](goal) is obtained by identifying functions whose difference has
zero universal operator seminorm and completing the resulting normed algebra. -/
def completion (L1 : HaarL1GroupAlgebraData G) : FullGroupCStarCompletion G L1 where
  Carrier := CanonicalCStarCompletion.Carrier (data G L1)
  fullCStarSeminorm f := ⟨seminorm G L1 f, apply_nonneg _ _⟩
  seminorm_eq_universal := by
    funext f
    exact NNReal.coe_injective (seminorm_eq_universal G L1 f)
  seminorm_zero := by exact NNReal.coe_injective (map_zero _)
  seminorm_add_le f g := by
    change seminorm G L1 (f + g) ≤ seminorm G L1 f + seminorm G L1 g
    exact map_add_le_add _ _ _
  seminorm_smul_le c f := by
    change seminorm G L1 (c • f) ≤ ‖c‖ * seminorm G L1 f
    exact (map_smul_eq_mul _ _ _).le
  seminorm_mul_le f g := mul_le G L1 f g
  seminorm_star f := by exact NNReal.coe_injective (star_eq G L1 f)
  seminorm_cstar f := by
    apply NNReal.coe_injective
    change seminorm G L1 (L1.convolution (L1.involution f) f) = (seminorm G L1 f) ^ 2
    simpa only [pow_two] using cstar G L1 f
  nullSubmodule := CanonicalCStarCompletion.nullSubmodule (data G L1)
  null_iff f := by
    have hf := CanonicalCStarCompletion.mem_nullSubmodule (data G L1)
      (show Algebra G L1 from f)
    change _ ↔ seminorm G L1 f = 0 at hf
    exact hf.trans (show seminorm G L1 f = 0 ↔
      (⟨seminorm G L1 f, apply_nonneg _ _⟩ : NNReal) = 0 from
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg (fun x : NNReal ↦ (x : ℝ)) h⟩)
  completionMap := CanonicalCStarCompletion.quotientMap (data G L1)
  dense_range := CanonicalCStarCompletion.denseRange_quotientMap (data G L1)
  quotient_norm f := by
    apply NNReal.coe_injective
    exact CanonicalCStarCompletion.norm_of (data G L1) f
  completion_mul f g := map_mul (CanonicalCStarCompletion.of (data G L1))
    (show Algebra G L1 from f) (show Algebra G L1 from g)
  completion_star f := map_star (CanonicalCStarCompletion.of (data G L1)) (show Algebra G L1 from f)

end HaarUniversal

/-- [Every locally compact group under consideration admits a full group C*-construction
consisting of a Haar integrable-function algebra and its C*-completion](goal). -/
theorem canonical_full_group_cstar_construction_exists :
    Nonempty (FullGroupCStarConstruction G) :=
  ⟨{ l1 := haarL1GroupAlgebra G
     completion := HaarUniversal.completion G (haarL1GroupAlgebra G) }⟩

open scoped InnerProductSpace

/-- If [a complex linear isometry intertwines two strongly continuous unitary
representations at every group element](hyp:hV), then [it also intertwines their integrated
actions on every integrable function and every vector](goal), even when the Hilbert spaces
belong to different universes. -/
theorem isometry_integratedL1_intertwines (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (σ : StronglyContinuousUnitaryRepresentation.{u, w} G) (V : σ.H →ₗᵢ[ℂ] π.H)
    (hV : ∀ g x, V (σ.op g x) = π.op g (V x)) (f : HaarL1 G) (x : σ.H) :
    V (integratedL1FormFor G L1 σ f x) = integratedL1FormFor G L1 π f (V x) := by
  let hf : HaarL1Representative G f :=
    { toFun := f
      ae_eq := Filter.EventuallyEq.rfl
      aestronglyMeasurable := MeasureTheory.Lp.aestronglyMeasurable f }
  let T := V.toContinuousLinearMap
  apply ext_inner_left ℂ
  intro z
  have hσ := (Classical.choice (blackadar_integrated_l1_form_exists G L1 σ)).coefficient_formula
    f hf x (T.adjoint z)
  have hπ := (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).coefficient_formula
    f hf (V x) z
  change ⟪T.adjoint z, integratedL1FormFor G L1 σ f x⟫_ℂ = _ at hσ
  change ⟪z, integratedL1FormFor G L1 π f (V x)⟫_ℂ = _ at hπ
  calc
    ⟪z, V (integratedL1FormFor G L1 σ f x)⟫_ℂ =
        ⟪T.adjoint z, integratedL1FormFor G L1 σ f x⟫_ℂ :=
      (T.adjoint_inner_left _ _).symm
    _ = ∫ g, hf.toFun g * ⟪T.adjoint z, σ.op g x⟫_ℂ
        ∂ MeasureTheory.Measure.haar (G := G) := hσ
    _ = ∫ g, hf.toFun g * ⟪z, π.op g (V x)⟫_ℂ
        ∂ MeasureTheory.Measure.haar (G := G) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with g
      congr 1
      exact (T.adjoint_inner_left _ _).trans (congrArg (inner ℂ z) (hV g x))
    _ = ⟪z, integratedL1FormFor G L1 π f (V x)⟫_ℂ := hπ.symm


namespace HaarUniversal

/-- [The norm of an integrable function's integrated operator in any strongly continuous
unitary representation is at most its universal operator seminorm](goal), regardless of the
universe containing the representation's Hilbert space. -/
theorem operator_le_anyUniverse (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (f : HaarL1 G) :
    ‖integratedL1FormFor G L1 π f‖ ≤ seminorm G L1 f := by
  apply (integratedL1FormFor G L1 π f).opNorm_le_bound (apply_nonneg _ _)
  intro ξ
  obtain ⟨K, _, _, _, V, hV, η, rfl⟩ := groupRep_exists_smallInvariantRange π ξ
  let σ := cyclicRestrictedRepresentation π V hV
  have hinter := isometry_integratedL1_intertwines G L1 π σ V
    (cyclicRestrictedRepresentation_intertwines π V hV) f η
  calc ‖integratedL1FormFor G L1 π f (V η)‖ =
        ‖V (integratedL1FormFor G L1 σ f η)‖ := congrArg norm hinter.symm
    _ = ‖integratedL1FormFor G L1 σ f η‖ := V.norm_map _
    _ ≤ seminorm G L1 f * ‖η‖ :=
      (integratedL1FormFor G L1 σ f).le_of_opNorm_le (operator_le G L1 σ f) η
    _ = seminorm G L1 f * ‖V η‖ := congrArg (seminorm G L1 f * ·) (V.norm_map η).symm

/-- For [a locally compact group](hyp:G), [a Haar integrable-function algebra](hyp:L1), and
[a strongly continuous unitary representation](hyp:π), the [integrated homomorphism](goal)
sends integrable functions to their integrated operators and preserves complex linear
combinations, convolution, and involution. -/
def integratedStarHom (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) :
    Algebra G L1 →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) where
  toFun := integratedL1FormFor G L1 π
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_convolution
  map_star' := (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).preserves_involution

end HaarUniversal

end Papers.PedersenFellMooreRanks

