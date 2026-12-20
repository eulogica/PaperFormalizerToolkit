module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicVectorBounds
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.InvariantProjection
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.VectorQuasiStates

/-!
# Irreducibility of a cyclic representation of a pure state

This separates the pure-state extremality argument from construction of the cyclic GNS
representation. It applies to any cyclic realization of the state.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- Given [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π),
[a pure state](hyp:f,hpure), and [a vector realizing that state's vector
functional](hyp:v,hvector) [with dense orbit span](hyp:hcyclic), [the representation
is irreducible](goal).

A closed invariant subspace is reducing, because the image is closed under adjoints.
Its orthogonal projection splits the cyclic vector into orthogonal components.
Their positive vector functionals give a convex decomposition of the pure state;
extremality and cyclicity force one subspace to be zero. Nonzeroness of the state
excludes the zero representation. Dispatch only after the cyclic GNS layer is closed.
-/
theorem HilbertRepresentation.isIrreducible_of_isPureState {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (f : WeakDual ℂ A)
    (v : π.H) (hpure : IsPureState f)
    (hvector : ∀ a : A, inner ℂ v (π.hom a v) = f a)
    (hcyclic : Dense
      (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H)) :
    π.IsIrreducible := by
  classical
  have hf : f ∈ quasiStateSpace A := hpure.2.1
  have hvnorm := π.norm_cyclicVector_le_one f v hf hvector hcyclic
  constructor
  · by_contra! hz
    apply hpure.1
    apply DFunLike.ext
    intro a
    change f a = 0
    simpa only [hz a, zero_apply, inner_zero_right] using
      (hvector a).symm
  · intro V hV
    let K := V.toSubmodule
    let p := K.starProjection v
    let q := v - p
    have hp : p ∈ K := K.starProjection_apply_mem v
    have hq : q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
    have hpq : p + q = v := add_sub_cancel _ _
    have hcomm (a : A) (x : π.H) :
        K.starProjection (π.hom a x) = π.hom a (K.starProjection x) :=
      π.starProjection_commutes K hV a x
    by_cases hpzero : p = 0
    · left
      have hz : K.starProjection = 0 := by
        apply ContinuousLinearMap.ext_on hcyclic
        rintro _ ⟨a, rfl⟩
        change K.starProjection (π.hom a v) = 0
        rw [hcomm]
        change π.hom a p = 0
        rw [hpzero, map_zero]
      apply bot_unique
      intro x hx
      change x = 0
      rw [← K.starProjection_eq_self_iff.mpr hx, hz]
      rfl
    · right
      have htop (hqzero : q = 0) : V = ⊤ := by
        apply π.eq_top_of_mem_cyclicVector V hV v _ hcyclic
        have h : v = p := sub_eq_zero.mp hqzero
        exact h ▸ hp
      by_cases hqzero : q = 0
      · exact htop hqzero
      · have hnorm : ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ 1 := by
          have he := K.norm_sq_eq_add_norm_sq_starProjection v
          rw [Submodule.starProjection_orthogonal_val] at he
          change ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 at he
          nlinarith [norm_nonneg v]
        let r := ‖p‖ ^ 2
        have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hpzero)
        have hs : 0 < 1 - r := by
          have hqpos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqzero)
          dsimp [r]
          linarith
        obtain ⟨g, hg, hgeval⟩ := π.exists_vectorQuasiState p r hr (le_refl _)
        obtain ⟨h, hh, hheval⟩ := π.exists_vectorQuasiState q (1 - r) hs (by
          dsimp [r]
          linarith)
        have hcross₁ (a : A) : inner ℂ p (π.hom a q) = 0 :=
          π.orthogonal_invariant K hV a q hq p hp
        have hcross₂ (a : A) : inner ℂ q (π.hom a p) = 0 :=
          inner_eq_zero_symm.mp (hq _ (hV a p hp))
        have hsplit (a : A) :
            inner ℂ p (π.hom a p) + inner ℂ q (π.hom a q) = f a := by
          calc
            _ = inner ℂ (p + q) (π.hom a (p + q)) := by
              simp only [map_add, inner_add_left, inner_add_right, hcross₁, hcross₂,
                add_zero, zero_add]
            _ = f a := by rw [hpq, hvector]
        have hdecomp : r • g + (1 - r) • h = f := by
          apply DFunLike.ext
          intro a
          change r • g a + (1 - r) • h a = f a
          rw [hgeval, hheval, hsplit]
        have hgf : g = f := hpure.2.2 hg hh
          ⟨r, 1 - r, hr, hs, by ring, hdecomp⟩
        have hin (a : A) : inner ℂ p (π.hom a v) = r • f a := by
          calc
            _ = inner ℂ p (π.hom a (p + q)) := by rw [hpq]
            _ = inner ℂ p (π.hom a p) := by
              rw [map_add, inner_add_right, hcross₁, add_zero]
            _ = r • f a := by rw [← hgeval, hgf]
        have heq : innerSL ℂ p = innerSL ℂ (r • v) := by
          apply ContinuousLinearMap.ext_on hcyclic
          rintro _ ⟨a, rfl⟩
          change inner ℂ p (π.hom a v) = inner ℂ (r • v) (π.hom a v)
          rw [hin, inner_smul_left_eq_smul, hvector]
        have hpv : p = r • v := by
          apply ext_inner_right ℂ
          intro x
          exact congrArg (fun T : π.H →L[ℂ] ℂ ↦ T x) heq
        have hvV : v ∈ V := by
          have hm : r⁻¹ • p ∈ K := K.smul_mem (r⁻¹ : ℝ) hp
          change v ∈ K
          simpa only [hpv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hm
        exact π.eq_top_of_mem_cyclicVector V hV v hvV hcyclic

end Toolkit.Tricks.Analysis.Normed
