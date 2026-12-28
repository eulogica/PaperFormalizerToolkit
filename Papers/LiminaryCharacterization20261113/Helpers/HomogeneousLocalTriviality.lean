module

public import Papers.LiminaryCharacterization20261113.Helpers.LocalFrames
public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport
public import Papers.LiminaryCharacterization20261113.Helpers.IdealOpenSets
public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-! # Local triviality of homogeneous C*-algebras

Let A be a separable C*-algebra whose irreducible representations all have dimension n. Every
point of its spectrum has arbitrarily small open neighbourhoods V such that the ideal of A
belonging to V is isomorphic to the algebra of continuous functions from V to the n by n matrices
that vanish at infinity. This is a theorem of J. M. G. Fell. The isomorphism is given by the
matrices of a local frame; surjectivity follows from the Stone–Weierstrass theorem.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113.Helpers

open Set Filter Topology
open scoped InnerProductSpace CStarAlgebra ComplexOrder ZeroAtInfty

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [An element of the ideal belonging to V](hyp:ha) [vanishes in every irreducible representation
outside V](goal). -/
lemma out_eq_zero_of_mem_idealOfSet {V : Set (Spectrum A)} {a : A} (ha : a ∈ idealOfSet V)
    {t : Spectrum A} (ht : t ∉ V) : (Quotient.out t).ρ a = 0 := by
  have h1 := idealOfSet_le_algebraKernel_of_not_mem V ht ha
  rw [algebraKernel_eq_kernel_out] at h1
  exact h1

/-- [An element that vanishes in every irreducible representation outside V](hyp:h) [belongs to
the ideal of V](goal). -/
lemma mem_idealOfSet_of_forall {V : Set (Spectrum A)} {a : A}
    (h : ∀ t : Spectrum A, t ∉ V → (Quotient.out t).ρ a = 0) : a ∈ idealOfSet V := by
  rw [idealOfSet, TwoSidedIdeal.mem_iInf]
  rintro ⟨t, ht⟩
  have h1 : (spectrumKernelIdeal t : Set A) = algebraKernel t :=
    Classical.choose_spec (algebraKernel_isTwoSidedIdeal t)
  change a ∈ (spectrumKernelIdeal t : Set A)
  rw [h1, algebraKernel_eq_kernel_out]
  exact h t ht

/-- For [a complex function f on V vanishing at infinity](hyp:f) and two indices, [the matrix-valued
function with the single entry f](goal) is continuous and vanishes at infinity. -/
noncomputable def singleEntry {V : Type*} [TopologicalSpace V] {n : ℕ} (i j : Fin n)
    (f : C₀(V, ℂ)) : C₀(V, CStarMatrix (Fin n) (Fin n) ℂ) where
  toFun t := CStarMatrix.ofMatrix fun k l ↦ if k = i ∧ l = j then f t else 0
  continuous_toFun := by
    refine continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
    change Continuous fun t ↦ if k = i ∧ l = j then f t else 0
    by_cases h : k = i ∧ l = j
    · simp only [if_pos h]
      exact map_continuous f
    · simp only [if_neg h]
      exact continuous_const
  zero_at_infty' := by
    refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun l ↦ ?_
    change Tendsto (fun t ↦ if k = i ∧ l = j then f t else 0) (cocompact V) (𝓝 0)
    by_cases h : k = i ∧ l = j
    · simp only [if_pos h]
      exact zero_at_infty f
    · simp only [if_neg h]
      exact tendsto_const_nhds

/-- [The entries of a function with a single entry](goal). -/
lemma singleEntry_apply {V : Type*} [TopologicalSpace V] {n : ℕ} (i j : Fin n) (f : C₀(V, ℂ))
    (t : V) (k l : Fin n) :
    singleEntry i j f t k l = if k = i ∧ l = j then f t else 0 := rfl

/-- [Placing a function at one diagonal entry](goal) is a star homomorphism. -/
noncomputable def diagonalEntryHom {V : Type*} [TopologicalSpace V] {n : ℕ} (i : Fin n) :
    C₀(V, ℂ) →⋆ₙₐ[ℂ] C₀(V, CStarMatrix (Fin n) (Fin n) ℂ) where
  toFun := singleEntry i i
  map_smul' c f := by
    ext t k l
    change (if k = i ∧ l = i then c * f t else 0) = c * if k = i ∧ l = i then f t else 0
    split_ifs <;> simp
  map_zero' := by
    ext t k l
    change (if k = i ∧ l = i then (0 : ℂ) else 0) = 0
    split_ifs <;> rfl
  map_add' f g := by
    ext t k l
    change (if k = i ∧ l = i then f t + g t else 0) =
      (if k = i ∧ l = i then f t else 0) + if k = i ∧ l = i then g t else 0
    split_ifs <;> simp
  map_mul' f g := by
    ext t k l
    change (if k = i ∧ l = i then f t * g t else 0) =
      (singleEntry i i f t * singleEntry i i g t) k l
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
    · rw [singleEntry_apply, singleEntry_apply]
      by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl]
    · intro m _ hm
      rw [singleEntry_apply, if_neg (fun h ↦ hm h.2), zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  map_star' f := by
    ext t k l
    change (if k = i ∧ l = i then star (f t) else 0) = star (singleEntry i i f t) k l
    rw [CStarMatrix.star_apply, singleEntry_apply]
    by_cases hk : k = i <;> by_cases hl : l = i <;> simp [hk, hl]

/-- [The quotient of a function vanishing at infinity](goal) by [a continuous real
function](hyp:hg) with [values at least one](hyp:hg1) vanishes at infinity. -/
noncomputable def divideBy {V : Type*} [TopologicalSpace V] (f : C₀(V, ℂ)) (g : V → ℝ)
    (hg : Continuous g) (hg1 : ∀ t, 1 ≤ g t) : C₀(V, ℂ) where
  toFun t := f t / (g t : ℂ)
  continuous_toFun := (map_continuous f).div (Complex.continuous_ofReal.comp hg) fun t ↦
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hg1 t)).ne'
  zero_at_infty' := by
    have h1 : Tendsto (fun t ↦ ‖f t‖) (cocompact V) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f)
    refine squeeze_zero_norm (fun t ↦ ?_) h1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hg1 t))]
    exact div_le_self (norm_nonneg _) (hg1 t)

namespace LocalFrame

variable {n : ℕ} {V : Set (Spectrum A)} (F : LocalFrame n V)

/-- [If the spectrum is Hausdorff](hyp:hT), then [the matrices of an element of the ideal of V form
a continuous matrix-valued function on V vanishing at infinity, and this defines a star homomorphism
on the ideal](goal). -/
noncomputable def chart [hT : T2Space (Spectrum A)] :
    idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V) →⋆ₙₐ[ℂ]
      C₀(V, CStarMatrix (Fin n) (Fin n) ℂ) where
  toFun a :=
    { toFun := fun t ↦ F.matrix t a.1
      continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        F.continuous_matrix_apply a.1 i j
      zero_at_infty' := by
        have hlim : Tendsto (fun t : V ↦ ‖(Quotient.out t.1).ρ a.1‖) (cocompact V) (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hK := isCompact_norm_out_ge a.1 ε hε
          have hKV : {t : Spectrum A | ε ≤ ‖(Quotient.out t).ρ a.1‖} ⊆
              range (Subtype.val : V → _) := by
            intro t ht
            rw [Subtype.range_coe]
            by_contra hV
            have h1 : (Quotient.out t).ρ a.1 = 0 :=
              out_eq_zero_of_mem_idealOfSet (mem_idealSubalgebra.mp a.2) hV
            rw [mem_ofPred_eq, h1, norm_zero] at ht
            exact absurd hε (not_lt.mpr ht)
          have h2 : IsCompact ((Subtype.val : V → Spectrum A) ⁻¹'
              {t : Spectrum A | ε ≤ ‖(Quotient.out t).ρ a.1‖}) :=
            Topology.IsInducing.subtypeVal.isCompact_preimage' hK hKV
          filter_upwards [h2.compl_mem_cocompact] with t ht
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          exact not_le.mp ht
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        exact squeeze_zero_norm (fun t ↦ F.norm_matrix_apply_le t a.1 i j) hlim }
  map_smul' c a := by
    ext t : 1
    exact map_smul (F.matrix t) c a.1
  map_zero' := by
    ext t : 1
    exact map_zero (F.matrix t)
  map_add' a b := by
    ext t : 1
    exact map_add (F.matrix t) a.1 b.1
  map_mul' a b := by
    ext t : 1
    exact map_mul (F.matrix t) a.1 b.1
  map_star' a := by
    ext t : 1
    exact map_star (F.matrix t) a.1

/-- [The value of the chart at a point of V is the matrix of the element](goal). -/
lemma chart_apply [hT : T2Space (Spectrum A)]
    (a : idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V)) (t : V) :
    F.chart a t = F.matrix t a.1 := rfl

/-- [The chart of a local frame is injective](goal). -/
lemma chart_injective [hT : T2Space (Spectrum A)] : Function.Injective F.chart := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply Subtype.ext
  refine eq_zero_of_forall_out_eq_zero fun t ↦ ?_
  by_cases ht : t ∈ V
  · refine F.out_eq_zero_of_matrix_eq_zero ⟨t, ht⟩ ?_
    rw [← F.chart_apply a ⟨t, ht⟩, ha]
    rfl
  · exact out_eq_zero_of_mem_idealOfSet (mem_idealSubalgebra.mp a.2) ht

/-- If [W is an open set containing the point t of V](hyp:hW,ht), then [some element of the ideal
of W has a nonzero matrix coefficient at the unit vector of the frame at t](goal). -/
lemma exists_inner_ne_zero {W : Set (Spectrum A)} (hW : IsOpen W) (t : V) (ht : t.1 ∈ W) :
    ∃ a ∈ idealOfSet W, ⟪F.ξ t, (Quotient.out t.1).ρ a (F.ξ t)⟫_ℂ ≠ 0 := by
  have : FiniteDimensional ℂ (Quotient.out t.1).H :=
    (F.b t).toBasis.finiteDimensional_of_finite
  obtain ⟨c, hc, hct⟩ : ∃ c ∈ idealOfSet W, (Quotient.out t.1).ρ c ≠ 0 := by
    by_contra h
    push Not at h
    refine subset_idealOpenSet_idealOfSet hW ht fun a ha ↦ ?_
    rw [algebraKernel_eq_kernel_out]
    exact h a ha
  obtain ⟨u, hu⟩ : ∃ u, (Quotient.out t.1).ρ c u ≠ 0 := by
    by_contra h
    push Not at h
    exact hct (ContinuousLinearMap.ext h)
  obtain ⟨d, hd⟩ := finiteDimensional_representation_surjective (Quotient.out t.1)
    (InnerProductSpace.rankOne ℂ u (F.ξ t))
  have hdξ : (Quotient.out t.1).ρ d (F.ξ t) = u := by
    rw [hd, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, F.norm_ξ]
    simp
  refine ⟨star (c * d) * (c * d), ?_, ?_⟩
  · exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _ hc)
  · rw [map_mul, map_star]
    change ⟪F.ξ t, star ((Quotient.out t.1).ρ (c * d)) ((Quotient.out t.1).ρ (c * d) (F.ξ t))⟫_ℂ ≠ 0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_ne_zero, map_mul]
    change (Quotient.out t.1).ρ c ((Quotient.out t.1).ρ d (F.ξ t)) ≠ 0
    rw [hdξ]
    exact hu

/-- [If V is open](hyp:hV), then [the chart of a local frame maps the ideal of V onto the
matrix-valued functions vanishing at infinity](goal). -/
theorem chart_surjective [hT : T2Space (Spectrum A)] (hV : IsOpen V) :
    Function.Surjective F.chart := by
  classical
  have : LocallyCompactSpace (Spectrum A) := spectrum_locallyCompact
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let R : NonUnitalStarSubalgebra ℂ C₀(V, CStarMatrix (Fin n) (Fin n) ℂ) :=
    NonUnitalStarAlgHom.range F.chart
  have hRclosed : IsClosed (R : Set C₀(V, CStarMatrix (Fin n) (Fin n) ℂ)) := by
    have h1 : Isometry F.chart := NonUnitalStarAlgHom.isometry F.chart F.chart_injective
    have h2 : CompleteSpace (idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V)) :=
      inferInstance
    have h3 : (R : Set C₀(V, CStarMatrix (Fin n) (Fin n) ℂ)) = range F.chart := rfl
    rw [h3]
    exact h1.isClosedEmbedding.isClosed_range
  let N : Fin n → V → ℝ := fun k t ↦ ‖(Quotient.out t.1).ρ (F.y k)‖
  have hN (k : Fin n) : Continuous (N k) :=
    (continuous_norm_out (F.y k)).comp continuous_subtype_val
  have hN1 (k : Fin n) (t : V) : 1 < N k t := F.one_lt t k
  let ω : A → V → ℂ := fun a t ↦ ⟪F.ξ t, (Quotient.out t.1).ρ a (F.ξ t)⟫_ℂ
  -- The products of an element of the ideal with the elements of the frame.
  have hprod (a : A) (ha : a ∈ idealOfSet V) (i j : Fin n) :
      ∃ c : idealSubalgebra (idealOfSet V) (idealOfSet_isClosed V), ∀ t k l,
        F.chart c t k l = if k = i ∧ l = j then (N i t : ℂ) * N j t * ω a t else 0 := by
    refine ⟨⟨F.y i * a * star (F.y j), mem_idealSubalgebra.mpr
      (mem_idealOfSet_of_forall fun t ht ↦ ?_)⟩, fun t k l ↦ F.matrix_mul_mul_star t a i j k l⟩
    rw [map_mul, map_mul, out_eq_zero_of_mem_idealOfSet ha ht, mul_zero, zero_mul]
  -- Every scalar function is a matrix coefficient at the unit vectors of the frame.
  have hall (i : Fin n) (φ : C₀(V, ℂ)) : ∃ a ∈ idealOfSet V, ∀ t, ω a t = φ t := by
    let Z : NonUnitalStarSubalgebra ℂ C₀(V, ℂ) := R.comap (diagonalEntryHom i)
    have hZclosed : IsClosed (Z : Set C₀(V, ℂ)) :=
      hRclosed.preimage (map_continuous (diagonalEntryHom i))
    have hZmem (a : A) (ha : a ∈ idealOfSet V) :
        ∃ φ ∈ Z, ∀ t, φ t = (N i t : ℂ) * N i t * ω a t := by
      obtain ⟨c, hc⟩ := hprod a ha i i
      let φ : C₀(V, ℂ) :=
        { toFun := fun t ↦ F.chart c t i i
          continuous_toFun := (continuous_apply i).comp
            ((continuous_apply i).comp (map_continuous (F.chart c)))
          zero_at_infty' :=
            tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (zero_at_infty (F.chart c)) i) i }
      have hφ (t : V) : φ t = (N i t : ℂ) * N i t * ω a t := by
        change F.chart c t i i = _
        rw [hc, if_pos ⟨rfl, rfl⟩]
      refine ⟨φ, ⟨c, ?_⟩, hφ⟩
      ext t k l
      change F.chart c t k l = singleEntry i i φ t k l
      rw [hc, singleEntry_apply, hφ]
    have hNN (t : V) : (N i t : ℂ) * N i t ≠ 0 := by
      have h1 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (hN1 i t)).ne'
      exact mul_ne_zero h1 h1
    have hZ : Z = ⊤ := by
      refine eq_top_of_separates Z hZclosed (fun x y hxy ↦ ?_) fun x ↦ ?_
      · obtain ⟨a, ha, hax⟩ := F.exists_inner_ne_zero (hV.sdiff (isClosed_singleton (x := y.1))) x
          ⟨x.2, fun h ↦ hxy (Subtype.ext h)⟩
        obtain ⟨φ, hφ, hφa⟩ := hZmem a (idealOfSet_mono sdiff_subset ha)
        refine ⟨φ, hφ, ?_⟩
        have h1 : ω a y = 0 := by
          have h2 : (Quotient.out y.1).ρ a = 0 :=
            out_eq_zero_of_mem_idealOfSet ha fun h ↦ h.2 rfl
          change ⟪F.ξ y, (Quotient.out y.1).ρ a (F.ξ y)⟫_ℂ = 0
          rw [h2, zero_apply, inner_zero_right]
        rw [hφa, hφa, h1, mul_zero]
        exact mul_ne_zero (hNN x) hax
      · obtain ⟨a, ha, hax⟩ := F.exists_inner_ne_zero hV x x.2
        obtain ⟨φ, hφ, hφa⟩ := hZmem a ha
        exact ⟨φ, hφ, by rw [hφa]; exact mul_ne_zero (hNN x) hax⟩
    let ψ : C₀(V, ℂ) := divideBy φ (fun t ↦ N i t * N i t) ((hN i).mul (hN i)) fun t ↦
      one_le_mul_of_one_le_of_one_le (hN1 i t).le (hN1 i t).le
    have hψ : ψ ∈ Z := by rw [hZ]; exact NonUnitalStarAlgebra.mem_top
    obtain ⟨c, hc⟩ := hψ
    have hcV : c.1 ∈ idealOfSet V := mem_idealSubalgebra.mp c.2
    refine ⟨star (F.y i) * c.1 * F.y i, TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ hcV), fun t ↦ ?_⟩
    have h1 : ⟪F.b t i, (Quotient.out t.1).ρ c.1 (F.b t i)⟫_ℂ = ψ t := by
      have h2 : F.chart c t i i = singleEntry i i ψ t i i := by
        change F.chart c = singleEntry i i ψ at hc
        rw [hc]
      rw [singleEntry_apply, if_pos ⟨rfl, rfl⟩] at h2
      exact h2
    have hξξ : ⟪F.ξ t, F.ξ t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, F.norm_ξ]; simp
    change ⟪F.ξ t, (Quotient.out t.1).ρ (star (F.y i) * c.1 * F.y i) (F.ξ t)⟫_ℂ = φ t
    rw [map_mul, map_mul]
    change ⟪F.ξ t, (Quotient.out t.1).ρ (star (F.y i)) ((Quotient.out t.1).ρ c.1
      ((Quotient.out t.1).ρ (F.y i) (F.ξ t)))⟫_ℂ = φ t
    rw [F.y_apply, map_smul, F.star_y_apply, inner_smul_right, inner_smul_right, hξξ, h1]
    have h3 : ψ t = φ t / ((N i t * N i t : ℝ) : ℂ) := rfl
    rw [h3, Complex.ofReal_mul]
    change (N i t : ℂ) * ((N i t : ℂ) * 1 * (φ t / ((N i t : ℂ) * N i t))) * 1 = φ t
    rw [mul_one, mul_one, ← mul_assoc, mul_div_cancel₀ _ (hNN t)]
  have hsingle (i j : Fin n) (φ : C₀(V, ℂ)) : singleEntry i j φ ∈ R := by
    obtain ⟨a, ha, hψ⟩ := hall i (divideBy φ (fun t ↦ N i t * N j t) ((hN i).mul (hN j)) fun t ↦
      one_le_mul_of_one_le_of_one_le (hN1 i t).le (hN1 j t).le)
    obtain ⟨c, hc⟩ := hprod a ha i j
    refine ⟨c, ?_⟩
    ext t k l
    change F.chart c t k l = _
    rw [hc, singleEntry_apply, hψ]
    refine if_congr Iff.rfl ?_ rfl
    change (N i t : ℂ) * N j t * (φ t / ((N i t * N j t : ℝ) : ℂ)) = φ t
    rw [Complex.ofReal_mul]
    exact mul_div_cancel₀ _ (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (hN1 i t)).ne')
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (hN1 j t)).ne'))
  intro f
  -- Every matrix-valued function is the sum of its entries.
  let g : Fin n → Fin n → C₀(V, ℂ) := fun i j ↦
    { toFun := fun t ↦ f t i j
      continuous_toFun := (continuous_apply j).comp ((continuous_apply i).comp (map_continuous f))
      zero_at_infty' := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (zero_at_infty f) i) j) }
  have hf : f = ∑ i, ∑ j, singleEntry i j (g i j) := by
    ext t k l
    have hsum : (∑ i, ∑ j, singleEntry i j (g i j)) t k l =
        ∑ i, ∑ j, singleEntry i j (g i j) t k l := by
      let e : C₀(V, CStarMatrix (Fin n) (Fin n) ℂ) →+ ℂ :=
        { toFun := fun h ↦ h t k l
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      change e (∑ i, ∑ j, singleEntry i j (g i j)) = ∑ i, ∑ j, e (singleEntry i j (g i j))
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_sum e _ _
    rw [hsum, Finset.sum_eq_single k, Finset.sum_eq_single l]
    · rw [singleEntry_apply, if_pos ⟨rfl, rfl⟩]
      rfl
    · intro j _ hj
      rw [singleEntry_apply, if_neg fun h ↦ hj h.2.symm]
    · intro h
      exact (h (Finset.mem_univ l)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [singleEntry_apply, if_neg fun h ↦ hi h.1.symm]
    · intro h
      exact (h (Finset.mem_univ k)).elim
  have hfR : f ∈ R := by
    rw [hf]
    exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ hsingle i j (g i j)
  exact hfR

end LocalFrame

end Papers.LiminaryCharacterization20261113.Helpers

namespace Papers.LiminaryCharacterization20261113

open Helpers
open scoped ComplexOrder

universe u

/-- [Homogeneous C*-algebras are locally trivial](goal): J. M. G. Fell (1961), Theorem 3.2,
DOI 10.1007/BF02545788. -/
-- @node: lem:homogeneous-local-structure
theorem fellHomogeneousLocalTriviality : FellHomogeneousLocalTriviality.{u} := by
  intro B inst hSep n hn hhom t U hU ht
  have hT : T2Space (Spectrum B) := t2Space_of_isHomogeneous hSep hn hhom
  have hdim (s : Spectrum B) : FiniteDimensional ℂ (Quotient.out s).H ∧
      Module.finrank ℂ (Quotient.out s).H = n := by
    have h1 := hhom s
    rw [← Quotient.out_eq s] at h1
    change hilbertDimension (Quotient.out s).H = n at h1
    unfold hilbertDimension at h1
    split_ifs at h1 with h
    · exact ⟨h, by exact_mod_cast h1⟩
    · exact (ENat.natCast_ne_top n h1.symm).elim
  obtain ⟨V, hV, htV, hVU, ⟨F⟩⟩ := exists_localFrame hn hdim hU ht
  exact ⟨V, hV, htV, hVU,
    ⟨StarAlgEquiv.ofBijective F.chart ⟨F.chart_injective, F.chart_surjective hV⟩⟩⟩

end Papers.LiminaryCharacterization20261113
