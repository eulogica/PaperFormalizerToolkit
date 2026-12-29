module

public import Mathlib.Algebra.Central.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Tensor products with a central simple algebra

Let N be a simple complex algebra whose centre consists of the scalars, and let W be a vector space.
A subspace of N ⊗ W that is invariant under the left and right multiplications by elements of N and
that contains no nonzero element 1 ⊗ w is zero. The proof takes a relation of least length. The
hypothesis on the centre holds for each simple unital C*-algebra. -/

@[expose] public section

namespace Toolkit.Staging.NuclearTensorPowers

open scoped TensorProduct

/-- [The centre of a simple unital C*-algebra consists of the scalars](goal). -/
theorem isCentral_of_isSimpleRing (N : Type*) [CStarAlgebra N] [IsSimpleRing N] :
    Algebra.IsCentral ℂ N where
  out := by
    intro c hc
    obtain ⟨z, hz⟩ := spectrum.nonempty c
    refine Algebra.mem_bot.mpr ⟨z, ?_⟩
    by_contra h
    refine hz ?_
    have h1 : algebraMap ℂ N z - c ≠ 0 := sub_ne_zero.mpr h
    have h2 : algebraMap ℂ N z - c ∈ Subring.center N :=
      sub_mem (Subring.mem_center_iff.mpr fun x ↦ (Algebra.commutes z x).symm)
        (Subring.mem_center_iff.mpr fun x ↦ (Subalgebra.mem_center_iff.mp hc x))
    obtain ⟨b, hb⟩ := (IsSimpleRing.isField_center N).mul_inv_cancel
      (a := ⟨_, h2⟩) fun h3 ↦ h1 (congrArg Subtype.val h3)
    have h4 : (algebraMap ℂ N z - c) * (b : N) = 1 := congrArg Subtype.val hb
    refine isUnit_iff_exists.mpr ⟨b, h4, ?_⟩
    rw [Subring.mem_center_iff.mp h2, h4]

variable {N : Type*} [Ring N] [Algebra ℂ N] [IsSimpleRing N] [Algebra.IsCentral ℂ N]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Let [K be a subspace of N ⊗ W that is invariant under multiplication by elements of N on both
sides](hyp:hl,hr) and contains [no nonzero element 1 ⊗ w](hyp:h1). Then [the coefficients of an
element Σ nᵢ ⊗ bᵢ of K](hyp:hz) with [independent bᵢ](hyp:hb) [are zero](goal). -/
theorem coefficient_eq_zero {K : Submodule ℂ (N ⊗[ℂ] W)}
    (hl : ∀ a, ∀ z ∈ K, (LinearMap.mulLeft ℂ a).rTensor W z ∈ K)
    (hr : ∀ a, ∀ z ∈ K, (LinearMap.mulRight ℂ a).rTensor W z ∈ K)
    (h1 : ∀ w, (1 : N) ⊗ₜ[ℂ] w ∈ K → w = 0) {κ : Type*} {b : κ → W}
    (hb : LinearIndependent ℂ b) (s : Finset κ) (n : κ → N)
    (hz : ∑ i ∈ s, n i ⊗ₜ[ℂ] b i ∈ K) : ∀ i ∈ s, n i = 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert k s hk ih =>
    by_cases h0 : n k = 0
    · rw [Finset.sum_insert hk, h0, TensorProduct.zero_tmul, zero_add] at hz
      intro i hi
      obtain rfl | hi := Finset.mem_insert.mp hi
      · exact h0
      · exact ih n hz i hi
    exfalso
    -- The first coefficients form an ideal, so there is a relation with first coefficient 1.
    let J : TwoSidedIdeal N := .mk'
      {m | ∃ m' : κ → N, m ⊗ₜ[ℂ] b k + ∑ i ∈ s, m' i ⊗ₜ[ℂ] b i ∈ K}
      ⟨0, by simp⟩
      (by
        rintro x y ⟨x', hx⟩ ⟨y', hy⟩
        refine ⟨x' + y', ?_⟩
        have h2 := add_mem hx hy
        rw [add_add_add_comm, ← TensorProduct.add_tmul, ← Finset.sum_add_distrib] at h2
        simpa only [← TensorProduct.add_tmul, Pi.add_apply] using h2)
      (by
        rintro x ⟨x', hx⟩
        refine ⟨-x', ?_⟩
        have h2 := neg_mem hx
        rw [neg_add, ← TensorProduct.neg_tmul, ← Finset.sum_neg_distrib] at h2
        simpa only [← TensorProduct.neg_tmul, Pi.neg_apply] using h2)
      (by
        rintro a x ⟨x', hx⟩
        refine ⟨fun i ↦ a * x' i, ?_⟩
        simpa only [map_add, map_sum, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply] using
          hl a _ hx)
      (by
        rintro x a ⟨x', hx⟩
        refine ⟨fun i ↦ x' i * a, ?_⟩
        simpa only [map_add, map_sum, LinearMap.rTensor_tmul, LinearMap.mulRight_apply] using
          hr a _ hx)
    have hJ : ∀ m, m ∈ J ↔ ∃ m' : κ → N, m ⊗ₜ[ℂ] b k + ∑ i ∈ s, m' i ⊗ₜ[ℂ] b i ∈ K := fun m ↦
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    have h2 : J = ⊤ := by
      refine (eq_bot_or_eq_top J).resolve_left fun h ↦ h0 ?_
      have h3 : n k ∈ J := (hJ _).mpr ⟨n, by rwa [Finset.sum_insert hk] at hz⟩
      rwa [h, TwoSidedIdeal.mem_bot] at h3
    obtain ⟨m, hm⟩ := (hJ 1).mp (h2 ▸ TwoSidedIdeal.mem_top N)
    -- Its other coefficients are central by minimality.
    have h3 : ∀ i ∈ s, ∃ c : ℂ, m i = algebraMap ℂ N c := by
      have h4 : ∀ a, ∀ i ∈ s, a * m i - m i * a = 0 := by
        intro a
        refine ih (fun i ↦ a * m i - m i * a) ?_
        have h5 := sub_mem (hl a _ hm) (hr a _ hm)
        simp only [map_add, map_sum, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, mul_one, one_mul] at h5
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h5
        simpa only [← TensorProduct.sub_tmul] using h5
      intro i hi
      have h5 : m i ∈ Subalgebra.center ℂ N :=
        Subalgebra.mem_center_iff.mpr fun a ↦ sub_eq_zero.mp (h4 a i hi)
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out h5)
      exact ⟨c, hc.symm⟩
    choose! c hc using h3
    have h4 : (1 : N) ⊗ₜ[ℂ] (b k + ∑ i ∈ s, c i • b i) ∈ K := by
      rw [TensorProduct.tmul_add, TensorProduct.tmul_sum]
      convert hm using 3 with i hi
      rw [hc i hi, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have h5 := h1 _ h4
    have h6 := (linearIndependent_iff'.mp hb) (insert k s) (fun i ↦ if i = k then 1 else c i) (by
      rw [Finset.sum_insert hk, if_pos rfl, one_smul, ← h5]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [if_neg (ne_of_mem_of_not_mem hi hk)]) k (Finset.mem_insert_self k s)
    rw [if_pos rfl] at h6
    exact one_ne_zero h6

/-- **Tensor products with a central simple algebra**: [a subspace of N ⊗ W that is invariant under
multiplication by elements of N on both sides](hyp:hl,hr) and contains [no nonzero element
1 ⊗ w](hyp:h1) [is zero](goal). -/
theorem eq_bot_of_invariant {K : Submodule ℂ (N ⊗[ℂ] W)}
    (hl : ∀ a, ∀ z ∈ K, (LinearMap.mulLeft ℂ a).rTensor W z ∈ K)
    (hr : ∀ a, ∀ z ∈ K, (LinearMap.mulRight ℂ a).rTensor W z ∈ K)
    (h1 : ∀ w, (1 : N) ⊗ₜ[ℂ] w ∈ K → w = 0) : K = ⊥ := by
  refine (Submodule.eq_bot_iff K).mpr fun z hz ↦ ?_
  let 𝓑 := Module.Basis.ofVectorSpace ℂ W
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right 𝓑 z
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  change c i ⊗ₜ[ℂ] 𝓑 i = 0
  rw [coefficient_eq_zero hl hr h1 𝓑.linearIndependent c.support c hz i hi,
    TensorProduct.zero_tmul]

end Toolkit.Staging.NuclearTensorPowers
