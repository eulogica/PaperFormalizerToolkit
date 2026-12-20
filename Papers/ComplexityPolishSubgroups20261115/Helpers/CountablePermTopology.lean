module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures

open Set Topology TopologicalSpace

/-! First establish the Polish topology on Baire space with mathlib's explicit metric. -/

#synth CompleteSpace (ℕ → ℕ)
#synth MetrizableSpace (ℕ → ℕ)
#synth PolishSpace (ℕ → ℕ)

abbrev PermPair := (ℕ → ℕ) × (ℕ → ℕ)

instance : PolishSpace PermPair := by infer_instance

/-- Joint evaluation is continuous whenever both the function and its discrete index vary
continuously. -/
theorem continuous_eval_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ℕ → ℕ} {g : X → ℕ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hnear : ∀ᶠ y in 𝓝 x, g y ∈ ({g x} : Set ℕ) :=
    hg.continuousAt.eventually ((isOpen_discrete ({g x} : Set ℕ)).mem_nhds (by simp))
  have heq : (fun y => f y (g y)) =ᶠ[𝓝 x] fun y => f y (g x) := by
    filter_upwards [hnear] with y hy
    exact congrArg (f y) (Set.mem_singleton_iff.mp hy)
  exact ((continuous_apply (g x)).comp hf).continuousAt.congr_of_eventuallyEq heq

/-- Evaluation is jointly continuous when the index space is discrete. -/
theorem continuous_eval_baire :
    Continuous (fun p : (ℕ → ℕ) × ℕ => p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hnear : ∀ᶠ q : (ℕ → ℕ) × ℕ in 𝓝 p, q.2 ∈ ({p.2} : Set ℕ) :=
    continuous_snd.continuousAt.eventually
      ((isOpen_discrete ({p.2} : Set ℕ)).mem_nhds (by simp))
  have heq : (fun q : (ℕ → ℕ) × ℕ => q.1 q.2) =ᶠ[𝓝 p]
      fun q => q.1 p.2 := by
    filter_upwards [hnear] with q hq
    exact congrArg (fun n => q.1 n) (Set.mem_singleton_iff.mp hq)
  apply ((continuous_apply p.2).comp continuous_fst).continuousAt.congr_of_eventuallyEq
  exact heq

/-- The two-sided coordinate code of a permutation. -/
def permPair (σ : Equiv.Perm ℕ) : PermPair := (σ, σ.symm)

theorem permPair_injective : Function.Injective permPair := by
  intro σ τ h
  apply Equiv.ext
  intro n
  exact congrFun (congrArg Prod.fst h) n

def PairReciprocal : Set PermPair :=
  {p | ∀ n, p.1 (p.2 n) = n ∧ p.2 (p.1 n) = n}

theorem continuous_pairEval₁ (n : ℕ) :
    Continuous (fun p : PermPair => p.1 (p.2 n)) := by
  have h : Continuous (fun p : PermPair => (p.1, p.2 n)) :=
    continuous_fst.prodMk ((continuous_apply n).comp continuous_snd)
  simpa [Function.comp_def] using continuous_eval_baire.comp h

theorem continuous_pairEval₂ (n : ℕ) :
    Continuous (fun p : PermPair => p.2 (p.1 n)) := by
  have h : Continuous (fun p : PermPair => (p.2, p.1 n)) :=
    continuous_snd.prodMk ((continuous_apply n).comp continuous_fst)
  simpa [Function.comp_def] using continuous_eval_baire.comp h

theorem isClosed_pairReciprocal : IsClosed PairReciprocal := by
  have hset : PairReciprocal = ⋂ n : ℕ,
      {p : PermPair | p.1 (p.2 n) = n} ∩ {p : PermPair | p.2 (p.1 n) = n} := by
    ext p
    simp [PairReciprocal]
  rw [hset]
  exact isClosed_iInter fun n =>
    (isClosed_eq (continuous_pairEval₁ n) continuous_const).inter
      (isClosed_eq (continuous_pairEval₂ n) continuous_const)

theorem permPair_range : Set.range permPair = PairReciprocal := by
  ext p
  constructor
  · rintro ⟨σ, rfl⟩ n
    constructor <;> simp [permPair]
  · intro hp
    let σ : Equiv.Perm ℕ :=
      Equiv.mk p.1 p.2 (fun n => (hp n).2) (fun n => (hp n).1)
    refine ⟨σ, ?_⟩
    apply Prod.ext <;> rfl

instance : TopologicalSpace (Equiv.Perm ℕ) :=
  induced permPair inferInstance

theorem permPair_isClosedEmbedding : IsClosedEmbedding permPair := by
  refine ⟨⟨IsInducing.induced permPair, permPair_injective⟩, ?_⟩
  rw [permPair_range]
  exact isClosed_pairReciprocal

instance : PolishSpace (Equiv.Perm ℕ) :=
  permPair_isClosedEmbedding.polishSpace

theorem continuous_permPair : Continuous permPair := continuous_induced_dom

theorem continuous_perm_toFun :
    Continuous (fun σ : Equiv.Perm ℕ => (σ : ℕ → ℕ)) :=
  continuous_fst.comp continuous_permPair

theorem continuous_perm_apply (n : ℕ) :
    Continuous (fun σ : Equiv.Perm ℕ => σ n) :=
  (continuous_apply n).comp (continuous_fst.comp continuous_permPair)

theorem continuous_perm_symm_apply (n : ℕ) :
    Continuous (fun σ : Equiv.Perm ℕ => σ.symm n) :=
  (continuous_apply n).comp (continuous_snd.comp continuous_permPair)

theorem continuous_perm_invToFun :
    Continuous (fun σ : Equiv.Perm ℕ => (σ.symm : ℕ → ℕ)) :=
  continuous_snd.comp continuous_permPair

theorem continuous_eval_perm :
    Continuous (fun p : Equiv.Perm ℕ × ℕ => p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hnear : ∀ᶠ q : Equiv.Perm ℕ × ℕ in 𝓝 p, q.2 ∈ ({p.2} : Set ℕ) :=
    continuous_snd.continuousAt.eventually
      ((isOpen_discrete ({p.2} : Set ℕ)).mem_nhds (by simp))
  have heq : (fun q : Equiv.Perm ℕ × ℕ => q.1 q.2) =ᶠ[𝓝 p]
      fun q => q.1 p.2 := by
    filter_upwards [hnear] with q hq
    exact congrArg (fun n => q.1 n) (Set.mem_singleton_iff.mp hq)
  exact ((continuous_perm_apply p.2).comp continuous_fst).continuousAt
    |>.congr_of_eventuallyEq heq

theorem perm_mul_symm_apply (σ τ : Equiv.Perm ℕ) (n : ℕ) :
    (σ * τ).symm n = τ.symm (σ.symm n) := by
  apply (σ * τ).injective
  calc
    (σ * τ) ((σ * τ).symm n) = n := by simp
    _ = (σ * τ) (τ.symm (σ.symm n)) := by simp [Equiv.Perm.mul_apply]

theorem continuous_perm_mul :
    Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ => p.1 * p.2) := by
  apply continuous_induced_rng.2
  have hForward : Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ =>
      fun n : ℕ => (p.1 * p.2) n) := by
    apply continuous_pi
    intro n
    have hf : Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ =>
        (p.1 : ℕ → ℕ)) := continuous_perm_toFun.comp continuous_fst
    have hg : Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ => p.2 n) :=
      (continuous_perm_apply n).comp continuous_snd
    have h := continuous_eval_of_continuous hf hg
    simpa [Equiv.Perm.mul_apply, Function.comp_def] using h
  have hBackward : Continuous
      (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ =>
        fun n : ℕ => (p.1 * p.2).symm n) := by
    apply continuous_pi
    intro n
    have hf : Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ =>
        (p.2.symm : ℕ → ℕ)) := continuous_perm_invToFun.comp continuous_snd
    have hg : Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ => p.1.symm n) :=
      (continuous_perm_symm_apply n).comp continuous_fst
    have h := continuous_eval_of_continuous hf hg
    exact h.congr fun p => (perm_mul_symm_apply p.1 p.2 n).symm
  change Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ =>
    (((p.1 * p.2 : Equiv.Perm ℕ) : ℕ → ℕ),
      (((p.1 * p.2).symm : Equiv.Perm ℕ) : ℕ → ℕ)))
  exact hForward.prodMk hBackward

theorem continuous_perm_inv :
    Continuous (fun σ : Equiv.Perm ℕ => σ.symm) := by
  apply continuous_induced_rng.2
  have heq : permPair ∘ (fun σ : Equiv.Perm ℕ => σ.symm) =
      Prod.swap ∘ permPair := by
    funext σ
    apply Prod.ext <;> simp [permPair]
  rw [heq]
  exact continuous_swap.comp continuous_permPair

@[instance_reducible]
def forwardPointwiseTopology : TopologicalSpace (Equiv.Perm ℕ) :=
  induced (fun σ : Equiv.Perm ℕ => (σ : ℕ → ℕ)) inferInstance

/-- The two-sided closed-pair topology used above is exactly the usual pointwise topology
induced by the forward permutation coordinates. The extra inverse coordinates are continuous
because a fixed inverse value is locally determined by one forward coordinate. -/
theorem permPairTopology_eq_forwardPointwise :
    (inferInstance : TopologicalSpace (Equiv.Perm ℕ)) = forwardPointwiseTopology := by
  apply le_antisymm
  · have hf : Continuous (fun σ : Equiv.Perm ℕ => (σ : ℕ → ℕ)) := by
      exact (continuous_fst.comp continuous_permPair).congr (by intro σ; rfl)
    exact continuous_iff_le_induced.mp hf
  · letI : TopologicalSpace (Equiv.Perm ℕ) := forwardPointwiseTopology
    have hf : Continuous (fun σ : Equiv.Perm ℕ => (σ : ℕ → ℕ)) :=
      continuous_induced_dom
    have hinvCoord (n : ℕ) : Continuous (fun σ : Equiv.Perm ℕ => σ.symm n) := by
      rw [continuous_iff_continuousAt]
      intro σ
      let m := σ.symm n
      have hcoord : Continuous (fun τ : Equiv.Perm ℕ => (τ : ℕ → ℕ) m) :=
        (continuous_apply m).comp hf
      have hnear : ∀ᶠ τ in 𝓝 σ, τ m ∈ ({n} : Set ℕ) :=
        hcoord.continuousAt.eventually
          ((isOpen_discrete ({n} : Set ℕ)).mem_nhds (by simp [m]))
      have heq : (fun τ : Equiv.Perm ℕ => τ.symm n) =ᶠ[𝓝 σ] fun _ => m := by
        filter_upwards [hnear] with τ hτ
        have hτm : τ m = n := Set.mem_singleton_iff.mp hτ
        apply τ.injective
        simpa [hτm]
      exact continuous_const.continuousAt.congr_of_eventuallyEq heq
    have hi : Continuous (fun σ : Equiv.Perm ℕ => (σ.symm : ℕ → ℕ)) :=
      continuous_pi hinvCoord
    have hp : Continuous permPair := by
      change Continuous (fun σ : Equiv.Perm ℕ =>
        ((σ : ℕ → ℕ), (σ.symm : ℕ → ℕ)))
      exact hf.prodMk hi
    exact continuous_iff_le_induced.mp hp

#print axioms continuous_eval_baire
#print axioms permPair_isClosedEmbedding
#print axioms continuous_perm_mul
#print axioms continuous_perm_inv
#print axioms permPairTopology_eq_forwardPointwise

end Papers.ComplexityPolishSubgroups20261115.CountableStructures
