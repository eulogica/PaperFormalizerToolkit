module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedProduct
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Norm continuity for the compact translation action

Right translation of a coefficient gives a norm-continuous family of
continuous functions. Left multiplication by the discrete group allows
each regular diagonal to be computed from that family at the identity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter Set
open scoped CStarAlgebra ENNReal Topology

variable {Γ K : Type*} [Group Γ] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MulAction Γ K]

private noncomputable def rightTranslatedCoefficient (f : C(K, ℂ)) (x : K) : C(K, ℂ) :=
  ⟨fun y => f (y * x), f.continuous.comp (continuous_id.mul continuous_const)⟩

private theorem continuous_rightTranslatedCoefficient (f : C(K, ℂ)) :
    Continuous (rightTranslatedCoefficient f) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun z : K × K => f (z.2 * z.1))
  exact f.continuous.comp (continuous_snd.mul continuous_fst)

private theorem continuous_regularPointDiagonal_of_mul (ρ : Γ →* K)
    (hAction : ∀ g x, g • x = ρ g * x) (f : C(K, ℂ)) :
    Continuous (fun x : K => regularPointDiagonal (Γ := Γ) x f) := by
  have hEq (x : K) :
      regularPointDiagonalStarAlgHom (Γ := Γ) (1 : K) (rightTranslatedCoefficient f x) =
        regularPointDiagonal (Γ := Γ) x f := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext t
    change f ((t • (1 : K)) * x) * v t = f (t • x) * v t
    rw [hAction t (1 : K), mul_one, hAction t x]
  exact ((map_continuous (regularPointDiagonalStarAlgHom (Γ := Γ) (1 : K))).comp
    (continuous_rightTranslatedCoefficient f)).congr hEq

private noncomputable def reducedPointNormContinuousSubalgebra :
    StarSubalgebra ℂ (ReducedPointCrossedAmbient Γ K) where
  carrier := {T | Continuous (fun x : K => T x)}
  mul_mem' := by
    intro T S hT hS
    change Continuous (fun x : K => T x) at hT
    change Continuous (fun x : K => S x) at hS
    change Continuous (fun x : K => T x * S x)
    exact hT.mul hS
  add_mem' := by
    intro T S hT hS
    change Continuous (fun x : K => T x) at hT
    change Continuous (fun x : K => S x) at hS
    change Continuous (fun x : K => T x + S x)
    exact hT.add hS
  zero_mem' := by
    change Continuous (fun _ : K => (0 : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ))
    exact continuous_const
  one_mem' := by
    change Continuous (fun _ : K => (1 : CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ))
    exact continuous_const
  algebraMap_mem' c := by
    change Continuous (fun x : K => (algebraMap ℂ (ReducedPointCrossedAmbient Γ K) c) x)
    exact (continuous_const : Continuous (fun _ : K =>
      algebraMap ℂ (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ) c)).congr fun x =>
        (reducedPointCrossedAmbient_algebraMap_apply Γ K c x).symm
  star_mem' := by
    intro T hT
    change Continuous (fun x : K => T x) at hT
    change Continuous (fun x : K => (star T) x)
    exact (continuous_star.comp hT).congr fun x => (lp.star_apply T x).symm

private theorem isClosed_reducedPointNormContinuousSubalgebra :
    IsClosed (↑(reducedPointNormContinuousSubalgebra (Γ := Γ) (K := K)) :
      Set (ReducedPointCrossedAmbient Γ K)) := by
  let C : Set (ReducedPointCrossedAmbient Γ K) := {T | Continuous (fun x : K => T x)}
  change IsClosed C
  apply isClosed_of_closure_subset
  intro T hT
  letI : NeBot (𝓝[C] T) := mem_closure_iff_nhdsWithin_neBot.mp hT
  have hTendsto : Tendsto (fun S : ReducedPointCrossedAmbient Γ K => S) (𝓝[C] T) (𝓝 T) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hUniform : TendstoUniformly (fun (S : ReducedPointCrossedAmbient Γ K) (x : K) => S x)
      (fun x : K => T x) (𝓝[C] T) := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hTendsto) ε hε] with S hS
    intro x
    calc
      dist (T x) (S x) = ‖(T - S) x‖ := by
        rw [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply]
      _ ≤ ‖T - S‖ := lp.norm_apply_le_norm (p := ∞) (by simp) (T - S) x
      _ < ε := by rwa [← dist_eq_norm, dist_comm T S]
  have hInC : ∀ᶠ S in 𝓝[C] T, S ∈ C := self_mem_nhdsWithin
  exact hUniform.continuous (hInC.frequently.mono fun S hS => hS)

/-- The regular evaluation representations for an action given by left
translation through a homomorphism are continuous in operator norm. -/
theorem continuous_reducedPointCrossedRepresentation_of_mul (ρ : Γ →* K)
    (hAction : ∀ g x, g • x = ρ g * x) (b : ReducedPointCrossedProduct Γ K) :
    Continuous (fun x : K => reducedPointCrossedRepresentation Γ K x b) := by
  let S := reducedPointNormContinuousSubalgebra (Γ := Γ) (K := K)
  have hGen : Set.range (reducedPointCrossedCoefficients Γ K) ∪
      Set.range (fun g : Γ => (reducedPointCrossedShift Γ K g).val) ⊆ (S : Set _) := by
    rintro T (⟨f, rfl⟩ | ⟨g, rfl⟩)
    · change Continuous (fun x : K => regularPointDiagonal (Γ := Γ) x f)
      exact continuous_regularPointDiagonal_of_mul ρ hAction f
    · change Continuous (fun _ : K =>
        (Unitary.linearIsometryEquiv.symm (regularPointLeftShift Γ g)).val)
      exact continuous_const
  have hLe : reducedPointCrossedSubalgebra Γ K ≤ S :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hGen)
      isClosed_reducedPointNormContinuousSubalgebra
  change Continuous (fun x : K => b.val x)
  exact hLe b.property

end Papers.DixmierSpectra260926319v2.Certificate
