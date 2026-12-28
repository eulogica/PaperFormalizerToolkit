module

public import Papers.PedersenFellMooreRanks.Helpers.AlternatingOperatorProducts
public import Papers.PedersenFellMooreRanks.Helpers.CharacterTwist
public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryIntertwiners

/-!
# The dimension on the dual of a compact-by-abelian group is locally constant

Let K be a compact normal subgroup of a locally compact group G such that G/K is abelian. If a
nonzero operator intertwines the restrictions to K of two irreducible unitary representations of G,
then these have the same dimension, finite or infinite. For a given irreducible representation σ
the classes of the irreducible representations τ for which there is such an operator form a
neighbourhood of the class of σ. So the dimension is a locally constant function on the unitary
dual of G (Pahor, The structure of certain group C*-algebras, 1993).

If σ has finite dimension, then the alternating sum of products of N operators vanishes on the
operators of σ for some N. The operators of τ satisfy the same identity, because the commutators of
G act in the same way through σ and τ on the range of the intertwiner, and so τ has finite
dimension.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Set CoefficientApproximation
open scoped InnerProductSpace

section Dimension

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- [A product of operators of a unitary representation is the operator of the product](goal). -/
lemma prod_ofFn_op (σ : GroupUnitaryRepresentation G) {N : ℕ} (h : Fin N → G) :
    (List.ofFn fun i ↦ σ.op (h i)).prod = σ.op (List.ofFn h).prod := by
  let f : G →* (σ.H →L[ℂ] σ.H) := ⟨⟨σ.op, σ.map_one⟩, σ.map_mul⟩
  have h1 := map_list_prod f (List.ofFn h)
  rw [List.map_ofFn] at h1
  exact h1.symm

omit [TopologicalSpace G] in
/-- [If a normal subgroup contains all commutators](hyp:hK), [permuting the factors changes a
product by an element of the subgroup](goal). -/
lemma prod_ofFn_perm_mem {K : Subgroup G} [K.Normal] (hK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K)
    {N : ℕ} (h : Fin N → G) (π : Equiv.Perm (Fin N)) :
    (List.ofFn h).prod⁻¹ * (List.ofFn fun i ↦ h (π i)).prod ∈ K := by
  let : CommGroup (G ⧸ K) :=
    { (inferInstance : Group (G ⧸ K)) with
      mul_comm := fun a b ↦ by
        induction a using QuotientGroup.induction_on with
        | H x =>
          induction b using QuotientGroup.induction_on with
          | H y =>
            refine QuotientGroup.eq.mpr ?_
            have h1 := hK y⁻¹ x⁻¹
            simpa [mul_assoc] using h1 }
  rw [← QuotientGroup.eq]
  have h1 (g : Fin N → G) : ((List.ofFn g).prod : G ⧸ K) = ∏ i, (g i : G ⧸ K) := by
    have h2 := map_list_prod (QuotientGroup.mk' K) (List.ofFn g)
    rw [List.map_ofFn, List.prod_ofFn] at h2
    exact h2
  rw [h1, h1, Equiv.prod_comp π fun i ↦ (h i : G ⧸ K)]

/-- Let K be [a normal subgroup that contains all commutators](hyp:hK). [If a nonzero operator from
the space of a finite-dimensional representation σ to that of an irreducible representation
τ](hyp:hτ,hT) [intertwines the restrictions to K](hyp:hTK), then [τ is finite
dimensional](goal). -/
theorem finiteDimensional_of_restriction_intertwiner {K : Subgroup G} [K.Normal]
    (hK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K) (σ τ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ σ.H] (hτ : τ.IsIrreducible) {T : σ.H →L[ℂ] τ.H} (hT : T ≠ 0)
    (hTK : ∀ k ∈ K, ∀ v, T (σ.op k v) = τ.op k (T v)) : FiniteDimensional ℂ τ.H := by
  have := hτ.1
  let N := Module.finrank ℂ (σ.H →L[ℂ] σ.H) + 1
  have hσ (h : Fin N → G) : alternatingProduct N _ (fun i ↦ σ.op (h i)) = 0 :=
    alternatingProduct_eq_zero_of_finrank_lt (Nat.lt_succ_self _) _
  -- The identity holds for the operators of τ on the range of T.
  have hT0 (h : Fin N → G) (g : G) (v : σ.H) :
      alternatingProduct N _ (fun i ↦ τ.op (h i)) (τ.op g (T v)) = 0 := by
    let p := (List.ofFn h).prod * g
    let R : σ.H →L[ℂ] τ.H := τ.op p ∘L T ∘L σ.op p⁻¹
    have h1 (π : Equiv.Perm (Fin N)) :
        τ.op (List.ofFn fun i ↦ h (π i)).prod (τ.op g (T v)) =
          R (σ.op (List.ofFn fun i ↦ h (π i)).prod (σ.op g v)) := by
      let k := p⁻¹ * ((List.ofFn fun i ↦ h (π i)).prod * g)
      have hk : k ∈ K := by
        have h2 := (inferInstance : K.Normal).conj_mem _ (prod_ofFn_perm_mem hK h π) g⁻¹
        have h3 : k = g⁻¹ * ((List.ofFn h).prod⁻¹ * (List.ofFn fun i ↦ h (π i)).prod) * g⁻¹⁻¹ := by
          simp only [k, p]
          group
        rw [h3]
        exact h2
      have h4 : (List.ofFn fun i ↦ h (π i)).prod * g = p * k := (mul_inv_cancel_left p _).symm
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← τ.map_mul, ← σ.map_mul, h4, τ.map_mul,
        mul_apply_eq_comp, ← hTK k hk]
      change _ = τ.op p (T (σ.op p⁻¹ (σ.op (p * k) v)))
      rw [← mul_apply_eq_comp (σ.op p⁻¹), ← σ.map_mul, inv_mul_cancel_left]
    have h2 := congrArg (fun S : σ.H →L[ℂ] σ.H ↦ R (S (σ.op g v))) (hσ h)
    simp only [alternatingProduct_apply, prod_ofFn_op, sum_apply, zero_apply, map_zero,
      map_sum] at h2 ⊢
    refine Eq.trans (Finset.sum_congr rfl fun π _ ↦ ?_) h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, Units.neg_smul, one_smul, one_smul, neg_apply, neg_apply, map_neg, h1]
  -- The vectors on which the identity holds together with all their translates.
  let W : Submodule ℂ τ.H := ⨅ (h : Fin N → G) (g : G),
    (alternatingProduct N _ (fun i ↦ τ.op (h i)) ∘L τ.op g).ker
  have hW (ζ : τ.H) : ζ ∈ W ↔
      ∀ (h : Fin N → G) (g : G), alternatingProduct N _ (fun i ↦ τ.op (h i)) (τ.op g ζ) = 0 := by
    simp only [W, Submodule.mem_iInf]
    rfl
  have hWc : IsClosed (W : Set τ.H) := by
    simp only [W, Submodule.coe_iInf]
    exact isClosed_iInter fun h ↦ isClosed_iInter fun g ↦ ContinuousLinearMap.isClosed_ker _
  have hWtop : W = ⊤ := by
    refine (hτ.2 W hWc fun g ζ hζ ↦ (hW _).mpr fun h g' ↦ ?_).resolve_left fun h0 ↦ hT ?_
    · rw [← mul_apply_eq_comp (τ.op g'), ← τ.map_mul]
      exact (hW ζ).mp hζ h _
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 : T v ∈ W := (hW _).mpr fun h g ↦ hT0 h g v
      rw [h0] at h1
      exact h1
  refine finiteDimensional_of_alternatingProduct (M := Set.range τ.op) ⟨1, τ.map_one⟩ ?_ ?_ ?_ N ?_
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact ⟨g * g', τ.map_mul g g'⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (unitaryOperator_adjoint τ g).symm⟩
  · exact fun V hV hinv ↦ hτ.2 V hV fun g ξ hξ ↦ hinv _ ⟨g, rfl⟩ ξ hξ
  · intro x hx
    choose h hh using hx
    refine ContinuousLinearMap.ext fun ζ ↦ ?_
    have h1 := (hW ζ).mp (hWtop ▸ Submodule.mem_top) h 1
    rw [τ.map_one, funext hh] at h1
    exact h1

variable [IsTopologicalGroup G]

/-- Let K be [a closed normal subgroup](hyp:hKc) [that contains all commutators](hyp:hK). [If a
nonzero operator](hyp:hT) [intertwines the restrictions to K](hyp:hTK) [of two irreducible
representations](hyp:hσ,hτ), then [these have the same dimension, finite or infinite](goal). -/
theorem hilbertDimension_eq_of_restriction_intertwiner {K : Subgroup G} [K.Normal]
    (hKc : IsClosed (K : Set G)) (hK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K)
    {σ τ : GroupUnitaryRepresentation G} (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    {T : σ.H →L[ℂ] τ.H} (hT : T ≠ 0) (hTK : ∀ k ∈ K, ∀ v, T (σ.op k v) = τ.op k (T v)) :
    HilbertRepresentation.hilbertDimension σ.H = HilbertRepresentation.hilbertDimension τ.H := by
  by_cases hfd : FiniteDimensional ℂ σ.H
  · have := finiteDimensional_of_restriction_intertwiner hK σ τ hτ hT hTK
    have hcomm : (commutator G).topologicalClosure ≤ K := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr fun x _ y _ ↦ ?_) hKc
      exact hK x y
    obtain ⟨χ, S, hS, hSi⟩ := exists_twist_intertwiner σ τ hT fun k hk ↦ hTK k (hcomm hk)
    have : FiniteDimensional ℂ (twistUnitary σ χ).H := hfd
    obtain ⟨U, -⟩ := groupUnitaryEquivalent_of_nonzero_intertwiner (twistUnitary σ χ) τ
      (twistUnitary_isIrreducible hσ χ) hτ S hS fun g (ξ : σ.H) ↦
        (map_smul S (χ g : ℂ) (σ.op g ξ)).trans (hSi g ξ)
    exact hilbertDimension_eq_of_linearEquiv U.toLinearEquiv
  · have hfd' : ¬ FiniteDimensional ℂ τ.H := fun h ↦ hfd (by
      refine finiteDimensional_of_restriction_intertwiner hK τ σ hσ (T := T.adjoint)
        (fun h0 ↦ hT ?_) fun k hk w ↦ ?_
      · rw [← ContinuousLinearMap.adjoint_adjoint T, h0, map_zero]
      · refine ext_inner_right ℂ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
          unitaryOperator_adjoint, ← hTK _ (inv_mem hk), ← ContinuousLinearMap.adjoint_inner_left,
          ← unitaryOperator_adjoint, ContinuousLinearMap.adjoint_inner_right])
    simp only [HilbertRepresentation.hilbertDimension, if_neg hfd, if_neg hfd']

end Dimension

section Neighbourhood

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Let K be [a compact subgroup](hyp:hKc) and σ [a unitary representation on a nonzero
space](hyp:hσ). [There is an element a of the group C*-algebra that is not annihilated by σ, such
that for every unitary representation τ that does not annihilate a some nonzero operator
intertwines the restrictions of σ and τ to K](goal). -/
theorem exists_element_restriction_intertwiner {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (σ : GroupUnitaryRepresentation G) (hσ : Nontrivial σ.H) :
    ∃ a : GroupAlgebra G, (groupIntegratedRepresentation G σ).ρ a ≠ 0 ∧
      ∀ τ : GroupUnitaryRepresentation G, (groupIntegratedRepresentation G τ).ρ a ≠ 0 →
        ∃ T : σ.H →L[ℂ] τ.H, T ≠ 0 ∧ ∀ k ∈ K, ∀ v, T (σ.op k v) = τ.op k (T v) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let μ : Measure K := Measure.haar
  -- A vector η in the range of the integrated form of σ.
  obtain ⟨f, ζ, hη⟩ : ∃ (f : HaarL1 G) (ζ : σ.H), integratedForm G σ (canonical G f) ζ ≠ 0 := by
    obtain ⟨ζ, hζ⟩ := exists_ne (0 : σ.H)
    have h1 := σ.isContractiveRepresentation.tendsto_approximateUnit
      (μ := Measure.haar (G := G)) ζ
    obtain ⟨U, hU⟩ := (h1.eventually_ne hζ).exists
    refine ⟨HaarConvolution.approximateUnit Measure.haar U, ζ, ?_⟩
    have h2 : integratedForm G σ (canonical G (HaarConvolution.approximateUnit Measure.haar U)) =
      σ.isContractiveRepresentation.integratedForm _ _ := integratedForm_canonical G σ _
    rw [h2]
    exact hU
  let η := integratedForm G σ (canonical G f) ζ
  let c (k : K) : FullGroupCStarAlgebra G :=
    canonical G (HaarConvolution.leftTranslation Measure.haar (k : G) f)
  have hc : Continuous c := (continuous_canonical G).comp
    ((HaarConvolution.isContractiveRepresentation_leftTranslation.continuous f).comp
      continuous_subtype_val)
  have horb (τ : GroupUnitaryRepresentation G) (w : τ.H) : Continuous fun k : K ↦ τ.op k w :=
    (τ.stronglyContinuous w).comp continuous_subtype_val
  have hint {F : Type u} [NormedAddCommGroup F] {g : K → F} (hg : Continuous g) :
      Integrable g μ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let φ (k : K) : ℂ := ⟪σ.op k η, η⟫_ℂ
  have hφ : Continuous φ := (horb σ η).inner continuous_const
  let a : FullGroupCStarAlgebra G := ∫ k, φ k • c k ∂μ
  have ha (τ : GroupUnitaryRepresentation G) (w : τ.H) : integratedForm G τ a w =
      ∫ k : K, φ k • τ.op k (integratedForm G τ (canonical G f) w) ∂μ := by
    let e : FullGroupCStarAlgebra G →L[ℂ] τ.H :=
      ⟨{ toFun := fun b ↦ integratedForm G τ b w
         map_add' := fun b b' ↦ by rw [map_add, add_apply]
         map_smul' := fun z b ↦ by rw [map_smul, smul_apply, RingHom.id_apply] },
        (ContinuousLinearMap.apply ℂ τ.H w).continuous.comp
          (AddMonoidHomClass.continuous_of_bound (integratedForm G τ) 1 fun b ↦ by
            rw [one_mul]
            exact NonUnitalStarAlgHom.norm_apply_le _ b)⟩
    refine (e.integral_comp_comm (hint (hφ.smul hc))).symm.trans (integral_congr_ae
      (.of_forall fun k ↦ ?_))
    change e (φ k • c k) = _
    rw [map_smul]
    exact congrArg (φ k • ·) (integratedForm_canonical_translate τ k f w)
  refine ⟨a, fun h0 ↦ ?_, fun τ hτ ↦ ?_⟩
  · -- The inner product of η and σ(a)ζ is the integral of the square of a coefficient.
    have h1 : integratedForm G σ a ζ = 0 := congrArg (fun S : σ.H →L[ℂ] σ.H ↦ S ζ) h0
    rw [ha] at h1
    have h2 : ∫ k : K, ‖⟪η, σ.op k η⟫_ℂ‖ ^ 2 ∂μ = 0 := by
      have h3 : ∫ k : K, ⟪η, φ k • σ.op k η⟫_ℂ ∂μ = 0 := by
        have h4 := (innerSL ℂ η).integral_comp_comm (hint (hφ.smul (horb σ η)))
        exact h4.trans ((congrArg (innerSL ℂ η) h1).trans (map_zero _))
      have h5 (k : K) : ⟪η, φ k • σ.op k η⟫_ℂ = ((‖⟪η, σ.op k η⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, mul_comm]
        simp only [φ]
        rw [← inner_conj_symm (σ.op k η) η, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [h5] at h3
      rw [integral_complex_ofReal] at h3
      exact_mod_cast h3
    have h6 : Continuous fun k : K ↦ ‖⟪η, σ.op k η⟫_ℂ‖ ^ 2 :=
      (continuous_const.inner (horb σ η)).norm.pow 2
    have h7 := h6.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ)
      (HasCompactSupport.of_compactSpace _) (fun k ↦ by positivity) (x := 1) (by
        have h8 : ⟪η, σ.op (1 : K) η⟫_ℂ ≠ 0 := by
          rw [Subgroup.coe_one, σ.map_one]
          exact inner_self_ne_zero.mpr hη
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h8))
    exact h7.ne' h2
  · obtain ⟨w, hw⟩ : ∃ w, integratedForm G τ a w ≠ 0 := by
      by_contra h
      push Not at h
      exact hτ (ContinuousLinearMap.ext h)
    let ω := integratedForm G τ (canonical G f) w
    let g (k : K) : σ.H →L[ℂ] τ.H := (innerSL ℂ (σ.op k η)).smulRight (τ.op k ω)
    have hg : Continuous g := by
      have h1 : Continuous fun k : K ↦ innerSL ℂ (σ.op k η) := (innerSL ℂ).continuous.comp
        (horb σ η)
      exact ((ContinuousLinearMap.smulRightL ℂ σ.H τ.H).continuous.comp h1).clm_apply (horb τ ω)
    have hT (v : σ.H) : (∫ k, g k ∂μ) v = ∫ k : K, ⟪σ.op k η, v⟫_ℂ • τ.op k ω ∂μ :=
      ContinuousLinearMap.integral_apply (hint hg) v
    refine ⟨∫ k, g k ∂μ, fun h0 ↦ hw ?_, fun k hk v ↦ ?_⟩
    · rw [ha, ← hT, h0, zero_apply]
    · rw [hT, hT]
      have h1 : Continuous fun j : K ↦ ⟪σ.op j η, v⟫_ℂ • τ.op j ω :=
        ((horb σ η).inner continuous_const).smul (horb τ ω)
      rw [← (τ.op k).integral_comp_comm (hint h1),
        ← integral_mul_left_eq_self (μ := μ)
          (fun j : K ↦ ⟪σ.op j η, σ.op k v⟫_ℂ • τ.op j ω) ⟨k, hk⟩]
      refine integral_congr_ae (.of_forall fun j ↦ ?_)
      change ⟪σ.op (k * j) η, σ.op k v⟫_ℂ • τ.op (k * j) ω = τ.op k (⟪σ.op j η, v⟫_ℂ • τ.op j ω)
      rw [map_smul, σ.map_mul, τ.map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right, unitaryOperator_adjoint,
        ← mul_apply_eq_comp (σ.op k⁻¹), ← σ.map_mul, inv_mul_cancel, σ.map_one]
      rfl

/-- Pahor 1993, Corollary 4. [If K is a compact normal subgroup](hyp:hKc) [that contains all
commutators](hyp:hK), then [the irreducible representations of any given dimension, finite or
infinite, form an open subset of the unitary dual](goal). -/
theorem isOpen_groupDimension_fiber {K : Subgroup G} [K.Normal] (hKc : IsCompact (K : Set G))
    (hK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K) (d : ℕ∞) :
    IsOpen {t : UnitaryDual G | groupDimension G t = d} := by
  refine isOpen_iff_mem_nhds.mpr fun t ht ↦ ?_
  obtain ⟨a, ha, hint⟩ := exists_element_restriction_intertwiner hKc (Quotient.out t).1
    (Quotient.out t).2.1
  refine Filter.mem_of_superset (IsOpen.mem_nhds
    (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩) ha) fun q hq ↦ ?_
  obtain ⟨T, hT, hTK⟩ := hint _ hq
  exact (hilbertDimension_eq_of_restriction_intertwiner hKc.isClosed hK (Quotient.out t).2
    (Quotient.out q).2 hT hTK).symm.trans ht

end Neighbourhood

end Papers.PedersenFellMooreRanks
