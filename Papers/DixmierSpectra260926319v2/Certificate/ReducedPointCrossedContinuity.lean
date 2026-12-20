module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct
public import Papers.DixmierSpectra260926319v2.Certificate.CrossedRegularDiagonalContinuity
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Strong continuity of the reduced regular representations

The bounded operator families that are strongly continuous together with
their adjoints form a norm-closed star subalgebra. The regular coefficient
and translation operators belong to this subalgebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set
open scoped ENNReal Topology

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]

/-- The strong continuity property for bounded point families. -/
def ReducedPointStrongContinuous (T : ReducedPointCrossedAmbient Γ X) : Prop :=
  ∀ v : CrossedPointL2 Γ, Continuous (fun x : X => T x v)

theorem ReducedPointStrongContinuous.mul {T S : ReducedPointCrossedAmbient Γ X}
    (hT : ReducedPointStrongContinuous T) (hS : ReducedPointStrongContinuous S) :
    ReducedPointStrongContinuous (T * S) := by
  intro v
  change Continuous (fun x : X => T x (S x v))
  apply continuous_iff_continuousAt.mpr
  intro x
  have hBound : Tendsto (fun y : X => ‖T‖ * ‖S y v - S x v‖) (𝓝 x) (𝓝 0) := by
    have hConst : ContinuousAt (fun _ : X => S x v) x := continuousAt_const
    have hCont : ContinuousAt (fun y : X => ‖T‖ * ‖S y v - S x v‖) x :=
      ((hS v).continuousAt.sub hConst).norm.const_mul ‖T‖
    change Tendsto (fun y : X => ‖T‖ * ‖S y v - S x v‖)
      (𝓝 x) (𝓝 (‖T‖ * ‖S x v - S x v‖)) at hCont
    simpa only [sub_self, norm_zero, mul_zero] using hCont
  have hSmall : Tendsto (fun y : X => T y (S y v) - T y (S x v)) (𝓝 x) (𝓝 0) := by
    apply squeeze_zero_norm _ hBound
    intro y
    rw [← map_sub]
    exact ((T y).le_opNorm (S y v - S x v)).trans
      (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (p := ∞) (by simp) T y) (norm_nonneg _))
  change Tendsto (fun y : X => T y (S y v)) (𝓝 x) (𝓝 (T x (S x v)))
  simpa only [sub_add_cancel, zero_add] using
    hSmall.add (hT (S x v)).continuousAt

theorem isClosed_reducedPointStrongContinuous :
    IsClosed {T : ReducedPointCrossedAmbient Γ X | ReducedPointStrongContinuous T} := by
  let C : Set (ReducedPointCrossedAmbient Γ X) := {T | ReducedPointStrongContinuous T}
  change IsClosed C
  apply isClosed_of_closure_subset
  intro T hT
  letI : NeBot (𝓝[C] T) := mem_closure_iff_nhdsWithin_neBot.mp hT
  intro v
  have hTendsto : Tendsto (fun S : ReducedPointCrossedAmbient Γ X => S) (𝓝[C] T) (𝓝 T) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hUniform : TendstoUniformly (fun (S : ReducedPointCrossedAmbient Γ X) (x : X) => S x v)
      (fun x : X => T x v) (𝓝[C] T) := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    let M := ‖v‖ + 1
    have hM : 0 < M := by dsimp [M]; positivity
    filter_upwards [(Metric.tendsto_nhds.mp hTendsto) (ε / M) (div_pos hε hM)] with S hS
    intro x
    calc
      dist (T x v) (S x v) = ‖((T - S) x) v‖ := by
        rw [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply, ContinuousLinearMap.sub_apply]
      _ ≤ ‖(T - S) x‖ * ‖v‖ := ((T - S) x).le_opNorm v
      _ ≤ ‖T - S‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (p := ∞) (by simp) (T - S) x)
          (norm_nonneg _)
      _ ≤ ‖T - S‖ * M := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < ε := by
        rw [← dist_eq_norm, dist_comm T S]
        exact (lt_div_iff₀ hM).mp hS
  have hInC : ∀ᶠ S in 𝓝[C] T, S ∈ C := self_mem_nhdsWithin
  exact hUniform.continuous (hInC.frequently.mono fun S hS => hS v)

/-- The star subalgebra of bounded families continuous in the strong-star topology. -/
def reducedPointStrongStarSubalgebra : StarSubalgebra ℂ (ReducedPointCrossedAmbient Γ X) where
  carrier := {T | ReducedPointStrongContinuous T ∧ ReducedPointStrongContinuous (star T)}
  mul_mem' := by
    intro T S hT hS
    refine ⟨hT.1.mul hS.1, ?_⟩
    rw [star_mul]
    exact hS.2.mul hT.2
  add_mem' := by
    intro T S hT hS
    refine ⟨fun v => (hT.1 v).add (hS.1 v), ?_⟩
    rw [star_add]
    exact fun v => (hT.2 v).add (hS.2 v)
  zero_mem' := ⟨fun v => continuous_const, by rw [star_zero]; exact fun v => continuous_const⟩
  one_mem' := ⟨fun v => continuous_const, by rw [star_one]; exact fun v => continuous_const⟩
  algebraMap_mem' c := by
    constructor
    · intro v
      change Continuous (fun _ : X => c • v)
      exact continuous_const
    · have hc : star (algebraMap ℂ (ReducedPointCrossedAmbient Γ X) c) =
          algebraMap ℂ (ReducedPointCrossedAmbient Γ X) (star c) := by
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one,
          ← Algebra.algebraMap_eq_smul_one]
      rw [hc]
      intro v
      change Continuous (fun _ : X => (star c) • v)
      exact continuous_const
  star_mem' := by
    intro T hT
    exact ⟨hT.2, (star_star T).symm ▸ hT.1⟩

theorem isClosed_reducedPointStrongStarSubalgebra :
    IsClosed (↑(reducedPointStrongStarSubalgebra (Γ := Γ) (X := X)) :
      Set (ReducedPointCrossedAmbient Γ X)) := by
  let C : Set (ReducedPointCrossedAmbient Γ X) := {T | ReducedPointStrongContinuous T}
  have hC : IsClosed C := isClosed_reducedPointStrongContinuous
  change IsClosed (C ∩ (star : ReducedPointCrossedAmbient Γ X → _) ⁻¹' C)
  exact hC.inter (hC.preimage continuous_star)

/-- On each vector, the reduced representation is continuous in its evaluation point. -/
theorem continuous_reducedPointCrossedRepresentation_apply [ContinuousConstSMul Γ X]
    (b : ReducedPointCrossedProduct Γ X) (v : CrossedPointL2 Γ) :
    Continuous (fun x : X => reducedPointCrossedRepresentation Γ X x b v) := by
  have hGen : Set.range (reducedPointCrossedCoefficients Γ X) ∪
      Set.range (fun g : Γ => (reducedPointCrossedShift Γ X g).val) ⊆
        (↑(reducedPointStrongStarSubalgebra (Γ := Γ) (X := X)) :
          Set (ReducedPointCrossedAmbient Γ X)) := by
    rintro B (⟨f, rfl⟩ | ⟨g, rfl⟩)
    · refine ⟨fun w => continuous_regularPointDiagonal_apply f w, ?_⟩
      rw [← map_star]
      exact fun w => continuous_regularPointDiagonal_apply (star f) w
    · refine ⟨fun w => continuous_const, ?_⟩
      intro w
      let T := (reducedPointCrossedShift Γ X g).val
      let u : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ :=
        (Unitary.linearIsometryEquiv.symm (regularPointLeftShift Γ g)).val
      have hEval (x : X) : T x = u := rfl
      have hConst : Continuous (fun _ : X => (star u) w) := continuous_const
      change Continuous (fun x : X => (star T) x w)
      exact hConst.congr fun x =>
        (congrArg (fun V : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ => V w)
          ((lp.star_apply T x).trans (congrArg star (hEval x)))).symm
  have hLe : reducedPointCrossedSubalgebra Γ X ≤
      reducedPointStrongStarSubalgebra (Γ := Γ) (X := X) :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hGen)
      (isClosed_reducedPointStrongStarSubalgebra (Γ := Γ) (X := X))
  have h := hLe b.property
  exact h.1 v

end Papers.DixmierSpectra260926319v2.Certificate
