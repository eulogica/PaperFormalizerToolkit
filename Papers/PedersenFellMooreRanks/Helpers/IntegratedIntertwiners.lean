module
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorContinuity

/-!
# Integration preserves actual intertwiners

The Haar-L1 coefficient formula and dense completion show that a group intertwiner also
intertwines the full C*-representations. A nonzero map from a finite-dimensional representation
onto an irreducible target is surjective, so it gives the required kernel inclusion.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology InnerProductSpace CStarAlgebra
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- If [a bounded linear map commutes with the group actions of two unitary
representations](hyp:hT), [it also intertwines their integrated operators for every
Haar-integrable function](goal). -/
lemma integratedL1Form_intertwines (ρ π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    (T : ρ.H →L[ℂ] π.H) (hT : ∀ g ξ, T (ρ.op g ξ) = π.op g (T ξ)) (f : HaarL1 G) :
    T ∘L integratedL1Form G ρ f = integratedL1Form G π f ∘L T := by
  let hf : HaarL1Representative G f :=
    ⟨fun g ↦ f g, Filter.EventuallyEq.rfl, (MeasureTheory.Lp.memLp f).aestronglyMeasurable⟩
  let Dρ := Classical.choice (blackadar_integrated_l1_form_exists G
    (fullGroupCStarConstruction G).l1 ρ)
  let Dπ := Classical.choice (blackadar_integrated_l1_form_exists G
    (fullGroupCStarConstruction G).l1 π)
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  change ⟪η, T (Dρ.toContinuousLinearMap f ξ)⟫_ℂ =
    ⟪η, Dπ.toContinuousLinearMap f (T ξ)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, Dρ.coefficient_formula f hf ξ,
    Dπ.coefficient_formula f hf (T ξ)]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change hf.toFun g * ⟪T.adjoint η, ρ.op g ξ⟫_ℂ =
    hf.toFun g * ⟪η, π.op g (T ξ)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, hT g ξ]

/-- If [a bounded linear map commutes with the group actions of two unitary
representations](hyp:hT), [it also intertwines their integrated operators at every
element of the full group C*-algebra](goal). -/
lemma integratedForm_intertwines (ρ π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    (T : ρ.H →L[ℂ] π.H) (hT : ∀ g ξ, T (ρ.op g ξ) = π.op g (T ξ))
    (a : FullGroupCStarAlgebra G) :
    T ∘L integratedForm G ρ a = integratedForm G π a ∘L T := by
  let S : Set (FullGroupCStarAlgebra G) :=
    {a | T ∘L integratedForm G ρ a = integratedForm G π a ∘L T}
  have hclosed : IsClosed S := by
    apply isClosed_eq
    · fun_prop
    · fun_prop
  have hsubset : Set.range (fun f : HaarL1 G ↦ fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) ⊆ S := by
    rintro b ⟨f, rfl⟩
    change T ∘L integratedForm G ρ _ = integratedForm G π _ ∘L T
    rw [integratedForm_agrees, integratedForm_agrees]
    exact integratedL1Form_intertwines G ρ π T hT f
  apply closure_minimal hsubset hclosed
  rw [(show Dense _ from fullGroupCStarL1_denseRange G).closure_eq]
  trivial

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- For a finite-dimensional source representation and [an irreducible target
representation](hyp:hπ), if a bounded linear map [commutes with their group actions](hyp:hT)
and [is nonzero](hyp:hne), [it is surjective onto the target representation space](goal). -/
lemma unitaryIntertwiner_surjective_of_nonzero
    (ρ π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    [FiniteDimensional ℂ ρ.H] (hπ : π.IsIrreducible)
    (T : ρ.H →L[ℂ] π.H) (hT : ∀ g ξ, T (ρ.op g ξ) = π.op g (T ξ)) (hne : T ≠ 0) :
    Function.Surjective T := by
  let V := LinearMap.range T.toLinearMap
  have hinv : ∀ g ξ, ξ ∈ V → π.op g ξ ∈ V := by
    rintro g ξ ⟨η, rfl⟩
    exact ⟨ρ.op g η, hT g η⟩
  have hclosed : IsClosed (V : Set π.H) := V.closed_of_finiteDimensional
  rcases hπ.2 V hclosed hinv with hbot | htop
  · exfalso
    apply hne
    apply ContinuousLinearMap.ext
    intro ξ
    change T ξ = 0
    have hmem : T ξ ∈ V := ⟨ξ, rfl⟩
    simpa only [hbot, Submodule.mem_bot] using hmem
  · intro ξ
    have hmem : ξ ∈ V := by rw [htop]; trivial
    exact hmem

/-- If a bounded linear map [commutes with two unitary group actions](hyp:hT) and
[is surjective](hyp:hsurj), and [a full group C*-algebra element acts nontrivially in the
target representation](hyp:ha), [that element also acts nontrivially in the source
representation](goal). -/
lemma integratedForm_nonzero_of_quotient_intertwiner
    (ρ π : StronglyContinuousUnitaryRepresentation.{u, u} G)
    (T : ρ.H →L[ℂ] π.H) (hT : ∀ g ξ, T (ρ.op g ξ) = π.op g (T ξ))
    (hsurj : Function.Surjective T) (a : FullGroupCStarAlgebra G)
    (ha : integratedForm G π a ≠ 0) : integratedForm G ρ a ≠ 0 := by
  intro hzero
  apply ha
  apply ContinuousLinearMap.ext
  intro ξ
  obtain ⟨η, rfl⟩ := hsurj ξ
  have h := congrArg (fun A : ρ.H →L[ℂ] π.H ↦ A η)
    (integratedForm_intertwines G ρ π T hT a)
  simpa only [ContinuousLinearMap.comp_apply, hzero, zero_apply, map_zero]
    using h.symm

end Papers.PedersenFellMooreRanks
