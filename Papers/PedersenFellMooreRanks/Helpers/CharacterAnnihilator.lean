module

public import Papers.PedersenFellMooreRanks.Helpers.AbelianUnitaryDual
public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.HaarUnitarySeparation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.PartitionOfUnity

/-!
# Subsets of an abelian group annihilated by a neighbourhood in the dual group

Let B be a locally compact Hausdorff abelian group and let D be a subset of B on which all
characters in some neighbourhood of the trivial character are equal to 1. Then D has compact
closure.

The proof uses the regular representation λ on L²(B). A partition of unity on the dual group gives
an element a of C*(B) with λ(a) ≠ 0 whose Fourier transform is supported in a translate χ₀W of the
neighbourhood W. For x in D the operator λ(x) multiplies the range of λ(a) by a scalar of modulus
one, so |⟨λ(x)η, η⟩| = ‖η‖² for some nonzero η in L²(B). These coefficients vanish at infinity.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Measure Set Filter Topology
open scoped InnerProductSpace ZeroAtInfty ENNReal Pointwise

/-- Let X be a locally compact Hausdorff space, Φ [a nonzero continuous linear map on
C₀(X)](hyp:hΦ), and U(x) [a neighbourhood of each point x](hyp:hU). [Then Φ(f) ≠ 0 for some f that
vanishes outside one of the sets U(x)](goal). -/
theorem exists_localized_ne_zero {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : C₀(X, ℂ) →L[ℂ] E)
    (hΦ : Φ ≠ 0) (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (x : X) (f : C₀(X, ℂ)), (∀ y, y ∉ U x → f y = 0) ∧ Φ f ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- The product of a compactly supported real function and a function vanishing at infinity.
  let cut (g : C(X, ℝ)) (hg : HasCompactSupport g) (f : C₀(X, ℂ)) : C₀(X, ℂ) :=
    ⟨⟨fun x ↦ (g x : ℂ) * f x, by fun_prop⟩, by
      refine HasCompactSupport.is_zero_at_infty ?_
      exact (hg.comp_left (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero).mul_right⟩
  have hcut (g : C(X, ℝ)) (hg : HasCompactSupport g) (f : C₀(X, ℂ)) (x : X) :
      cut g hg f x = (g x : ℂ) * f x := rfl
  have h1 (f : C₀(X, ℂ)) (hf : HasCompactSupport f) : Φ f = 0 := by
    obtain ⟨t, -, ht⟩ := hf.elim_nhds_subcover (fun x ↦ interior (U x))
      fun x _ ↦ interior_mem_nhds.mpr (hU x)
    let e := t.equivFin
    obtain ⟨g, hg1, hg2, -, hg3⟩ := exists_continuous_sum_one_of_isOpen_isCompact
      (s := fun i ↦ interior (U (e.symm i))) (fun i ↦ isOpen_interior) hf (by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
        exact mem_iUnion.mpr ⟨e ⟨y, hy⟩, by simpa using hxy⟩)
    have h2 : f = ∑ i, cut (g i) (hg3 i) f := by
      ext x
      have h3 : (∑ i, cut (g i) (hg3 i) f) x = ∑ i, (g i x : ℂ) * f x := by
        have h4 := map_sum (⟨⟨fun f : C₀(X, ℂ) ↦ f x, rfl⟩, fun _ _ ↦ rfl⟩ : C₀(X, ℂ) →+ ℂ)
          (fun i ↦ cut (g i) (hg3 i) f) Finset.univ
        exact h4
      rw [h3, ← Finset.sum_mul]
      by_cases hx : x ∈ tsupport f
      · have h5 := hg2 hx
        simp only [Finset.sum_apply, Pi.one_apply] at h5
        rw [← Complex.ofReal_sum, h5, Complex.ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [h2, _root_.map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ hcon (e.symm i) _ fun y hy ↦ ?_
    rw [hcut _ (hg3 i), image_eq_zero_of_notMem_tsupport fun h ↦ hy (interior_subset (hg1 i h)),
      Complex.ofReal_zero, zero_mul]
  refine hΦ (ContinuousLinearMap.ext fun f ↦ ?_)
  rw [zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (‖Φ‖ + 1)
  have hδ : 0 < δ := by positivity
  have h2 : IsCompact {x | δ ≤ ‖f x‖} := by
    have h3 := (tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty').eventually_lt_const hδ
    obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp h3
    refine hK.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun x hx ↦ ?_
    by_contra hxK
    exact absurd (show ‖f x‖ < δ from hK' hxK) (not_lt.mpr hx)
  obtain ⟨g, hg1, -, hg2, hg3⟩ := exists_continuous_one_zero_of_isCompact h2 isClosed_empty
    (disjoint_empty _)
  have h3 : Φ (cut g hg2 f) = 0 := h1 _ <|
    (hg2.comp_left (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero).mul_right
  have h4 : ‖f - cut g hg2 f‖ ≤ δ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun x ↦ ?_
    change ‖f x - (g x : ℂ) * f x‖ ≤ δ
    have h5 : f x - (g x : ℂ) * f x = ((1 - g x : ℝ) : ℂ) * f x := by push_cast; ring
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hg3 x).2])]
    by_cases hx : δ ≤ ‖f x‖
    · rw [hg1 hx, Pi.one_apply, sub_self, zero_mul]
      exact hδ.le
    · nlinarith [(hg3 x).1, norm_nonneg (f x)]
  calc ‖Φ f‖ = ‖Φ (f - cut g hg2 f)‖ := by rw [map_sub, h3, sub_zero]
    _ ≤ ‖Φ‖ * δ := (Φ.le_opNorm _).trans (by gcongr)
    _ ≤ 0 + ε := by
      rw [zero_add]
      calc ‖Φ‖ * δ ≤ (‖Φ‖ + 1) * δ := by gcongr; linarith
        _ = ε := by simp only [δ]; field_simp

/-- [A square-integrable function on a locally compact group](hyp:hf) [is approximated in L² by
square-integrable functions vanishing outside compact sets](goal), to any [positive error](hyp:hε).
No normality of the group is used. -/
lemma exists_memLp_two_isCompact {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ} (hf : MemLp f 2 (haar : Measure G)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (φ : G → ℂ) (Q : Set G), eLpNorm (f - φ) 2 (haar : Measure G) ≤ ε ∧
      MemLp φ 2 (haar : Measure G) ∧ IsCompact Q ∧ ∀ x ∉ Q, φ x = 0 := by
  let P (φ : G → ℂ) : Prop := MemLp φ 2 (haar : Measure G) ∧
    ∃ Q : Set G, IsCompact Q ∧ ∀ x ∉ Q, φ x = 0
  have hP1 (c : ℂ) ⦃s : Set G⦄ (hs : MeasurableSet s) (hμs : (haar : Measure G) s < ⊤) {ε : ℝ≥0∞}
      (hε : ε ≠ 0) :
      ∃ φ : G → ℂ, eLpNorm (φ - s.indicator fun _ ↦ c) 2 (haar : Measure G) ≤ ε ∧ P φ := by
    by_cases hc : c = 0
    · exact ⟨0, by simp [hc], MemLp.zero, ∅, isCompact_empty, fun _ _ ↦ rfl⟩
    have hc' : ‖c‖ₑ ≠ 0 := by simpa using hc
    obtain ⟨K, hKs, hK, hμK⟩ := hs.exists_isCompact_sdiff_lt hμs.ne (ε := (ε / ‖c‖ₑ) ^ 2)
      (pow_ne_zero 2 (ENNReal.div_ne_zero.mpr ⟨hε, enorm_ne_top⟩))
    refine ⟨K.indicator fun _ ↦ c, ?_, ?_, K, hK, fun x hx ↦ indicator_of_notMem hx _⟩
    · have h1 : (K.indicator fun _ ↦ c) - (s.indicator fun _ ↦ c) =
          -((s \ K).indicator fun _ ↦ c) := by
        rw [indicator_sdiff hKs]
        abel
      rw [h1, eLpNorm_neg, eLpNorm_indicator_const (hs.diff hK.measurableSet) two_ne_zero
        ENNReal.ofNat_ne_top]
      calc ‖c‖ₑ * haar (s \ K) ^ (1 / (2 : ℝ≥0∞).toReal)
          ≤ ‖c‖ₑ * ((ε / ‖c‖ₑ) ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) := by gcongr
        _ = ‖c‖ₑ * (ε / ‖c‖ₑ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        _ ≤ ε := ENNReal.mul_div_le
    · exact memLp_indicator_const 2 hK.measurableSet c (.inr hK.measure_lt_top.ne)
  have hP2 (φ ψ : G → ℂ) : P φ → P ψ → P (φ + ψ) := by
    rintro ⟨h1, Q, hQ, h2⟩ ⟨h3, R, hR, h4⟩
    refine ⟨h1.add h3, Q ∪ R, hQ.union hR, fun x hx ↦ ?_⟩
    rw [Pi.add_apply, h2 x fun h ↦ hx (.inl h), h4 x fun h ↦ hx (.inr h), add_zero]
  obtain ⟨φ, h1, h2, Q, hQ, h3⟩ := hf.induction_dense ENNReal.ofNat_ne_top P hP1 hP2
    (fun φ h ↦ h.1.aestronglyMeasurable) hε
  exact ⟨φ, Q, h1, h2, hQ, h3⟩

/-- For [a nonzero square-integrable function η](hyp:hη), [the set of group elements x for which
|⟨λ(x)η, η⟩| = ‖η‖² has compact closure](goal): coefficients of the regular representation vanish at
infinity. -/
theorem isCompact_closure_regular_coefficient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {η : Lp ℂ 2 (haar : Measure G)} (hη : η ≠ 0) :
    IsCompact (closure {x : G |
      ‖η‖ ^ 2 ≤ ‖⟪Toolkit.Tricks.Topology.haarLeftRegular haar x η, η⟫_ℂ‖}) := by
  let L (x : G) := Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure G) x
  have hL (x : G) (f) : ‖L x f‖ = ‖f‖ := Toolkit.Tricks.Topology.haarLeftRegular_norm haar x f
  have hη0 : 0 < ‖η‖ := norm_pos_iff.mpr hη
  let δ : ℝ := min 1 (‖η‖ ^ 2 / (4 * (‖η‖ + 1)))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (4 * (‖η‖ + 1)) ≤ ‖η‖ ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨g, Q, hg2, hg4, hQ0, hg1⟩ := exists_memLp_two_isCompact (Lp.memLp η)
    (ε := ENNReal.ofReal δ) (by simpa using hδ)
  let g' : Lp ℂ 2 (haar : Measure G) := hg4.toLp g
  have hgη : ‖η - g'‖ ≤ δ := by
    have h1 : η - g' = ((Lp.memLp η).sub hg4).toLp ((η : G → ℂ) - g) := by
      rw [MemLp.toLp_sub (Lp.memLp η) hg4, Lp.toLp_coeFn]
    rw [h1, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hg2
  have hg'le : ‖g'‖ ≤ ‖η‖ + 1 := by
    have h1 := norm_sub_norm_le g' η
    rw [norm_sub_rev] at h1
    linarith
  -- If x lies outside a compact set then the translate of g is orthogonal to g.
  have horth (x : G) (hx : x ∉ Q * Q⁻¹) : ⟪L x g', g'⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have h1 : (L x g' : G → ℂ) =ᵐ[haar] fun y ↦ g (x⁻¹ * y) := by
      have h2 := Lp.coeFn_compMeasurePreserving g' (measurePreserving_mul_left haar x⁻¹)
      refine h2.trans ?_
      exact (measurePreserving_mul_left haar x⁻¹).quasiMeasurePreserving.ae_eq_comp hg4.coeFn_toLp
    filter_upwards [h1, hg4.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]
    by_cases hy : y ∈ Q
    · have h3 : x⁻¹ * y ∉ Q := fun h ↦ hx
        ⟨y, hy, (x⁻¹ * y)⁻¹, Set.inv_mem_inv.mpr h, by group⟩
      rw [hg1 _ h3]
      simp
    · rw [hg1 _ hy]
      simp
  have hQ : IsCompact (Q * Q⁻¹) := hQ0.mul hQ0.inv
  refine hQ.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) hQ.isClosed)
  by_contra hxQ
  have h1 : ⟪L x η, η⟫_ℂ = ⟪L x (η - g'), η⟫_ℂ + ⟪L x g', η - g'⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right, horth x hxQ]
    ring
  have h2 : ‖⟪L x η, η⟫_ℂ‖ ≤ δ * ‖η‖ + (‖η‖ + 1) * δ := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hL]
      gcongr
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hL]
      gcongr
  have h3 : ‖η‖ ^ 2 ≤ ‖⟪L x η, η⟫_ℂ‖ := hx
  nlinarith

/-- For a locally compact Hausdorff abelian group B, let [W be a neighbourhood of the trivial
character](hyp:hW) and D a set of elements [on which all characters in W are equal to
1](hyp:hD). [Then D has compact closure](goal). -/
theorem isCompact_closure_of_characters_eq_one {B : Type u} [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] {W : Set (PontryaginDual B)}
    (hW : W ∈ 𝓝 1) {D : Set B} (hD : ∀ χ ∈ W, ∀ x ∈ D, χ x = 1) : IsCompact (closure D) := by
  classical
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact (Set.toFinite _).isCompact
  let R := Toolkit.Tricks.Topology.haarLeftRegular (haar : Measure B)
  let lam : GroupUnitaryRepresentation B :=
    { H := Lp ℂ 2 (haar : Measure B)
      op := R
      map_one := _root_.map_one R
      map_mul := _root_.map_mul R
      isUnitary := fun g ↦ Unitary.mem_iff.mp
        ((ContRepresentation.isUnitary_iff_mem_unitary R).mp
          ((ContRepresentation.isUnitary_iff_norm_map R).mpr
            (Toolkit.Tricks.Topology.haarLeftRegular_norm haar)) g)
      stronglyContinuous := Toolkit.Tricks.Topology.continuous_haarLeftRegular haar }
  let E : FullGroupCStarAlgebra B ≃⋆ₐ[ℂ] C₀(PontryaginDual B, ℂ) := abelianGroupFourierEquiv B
  let ι := CoefficientApproximation.canonical B
  -- The transform of a translate.
  have heig (a : FullGroupCStarAlgebra B) (χ : PontryaginDual B)
      (v : (AbelianUnitaryDual.characterRepresentation B χ).H) :
      integratedForm B (AbelianUnitaryDual.characterRepresentation B χ) a v = E a χ⁻¹ • v :=
    abelianGroupFourier_integrated_eigen B (AbelianUnitaryDual.characterRepresentation B χ) χ v
      (fun _ ↦ rfl) a
  have htrans (x : B) (f : HaarL1 B) (χ : PontryaginDual B) :
      E (ι (HaarConvolution.leftTranslation haar x f)) χ = (χ⁻¹ x : ℂ) * E (ι f) χ := by
    have := (AbelianUnitaryDual.characterRepresentation_irreducible B χ⁻¹).1
    obtain ⟨v, hv⟩ := exists_ne (0 : (AbelianUnitaryDual.characterRepresentation B χ⁻¹).H)
    have h1 := CoefficientApproximation.integratedForm_canonical_translate
      (AbelianUnitaryDual.characterRepresentation B χ⁻¹) x f v
    rw [heig, heig, inv_inv] at h1
    have h2 : E (ι (HaarConvolution.leftTranslation haar x f)) χ • v =
      ((χ⁻¹ x : ℂ) * E (ι f) χ) • v := by
      rw [mul_smul]
      exact h1
    exact smul_left_injective ℂ hv h2
  -- The regular representation in terms of functions on the dual group.
  let Ψ : C₀(PontryaginDual B, ℂ) →⋆ₙₐ[ℂ] (lam.H →L[ℂ] lam.H) :=
    (integratedForm B lam).comp (E.symm : C₀(PontryaginDual B, ℂ) →⋆ₙₐ[ℂ] FullGroupCStarAlgebra B)
  have hΨ (a : FullGroupCStarAlgebra B) : Ψ (E a) = integratedForm B lam a := by
    change integratedForm B lam (E.symm (E a)) = _
    rw [E.symm_apply_apply]
  let Φ : C₀(PontryaginDual B, ℂ) →L[ℂ] (lam.H →L[ℂ] lam.H) :=
    LinearMap.mkContinuous ⟨⟨Ψ, map_add Ψ⟩, map_smul Ψ⟩ 1 fun f ↦ by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le Ψ f
  have happrox (v : lam.H) : ∃ U : Filter (HaarL1 B), U.NeBot ∧
      Tendsto (fun f ↦ integratedForm B lam (ι f) v) U (𝓝 v) := by
    have h1 := lam.isContractiveRepresentation.tendsto_approximateUnit (μ := haar) v
    refine ⟨(HaarConvolution.unitFilter B).map (HaarConvolution.approximateUnit haar), ?_,
      tendsto_map'_iff.mpr (h1.congr fun U ↦ ?_)⟩
    · infer_instance
    · exact (DFunLike.congr_fun (integratedForm_canonical B lam _) v).symm
  have hΦ0 : Φ ≠ 0 := fun h0 ↦ by
    obtain ⟨g, hg⟩ := exists_ne (1 : B)
    obtain ⟨v, hv⟩ := Toolkit.Tricks.Topology.exists_haarLeftRegular_moved (haar : Measure B) g hg
    have hall (w : lam.H) : w = 0 := by
      obtain ⟨U, hU, hlim⟩ := happrox w
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun f ↦ ?_)
      have h1 : integratedForm B lam (ι f) = Φ (E (ι f)) := (hΨ _).symm
      rw [h1, h0]
      rfl
    exact hv ((hall _).trans (hall _).symm)
  obtain ⟨χ₀, f, hf, hΦf⟩ := exists_localized_ne_zero Φ hΦ0 (fun χ₀ ↦ {χ | χ * χ₀⁻¹ ∈ W})
    fun χ₀ ↦ (continuous_mul_const χ₀⁻¹).continuousAt.preimage_mem_nhds
      (by simpa only [mul_inv_cancel] using hW)
  obtain ⟨v, hv⟩ : ∃ v, Φ f v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hΦf (ContinuousLinearMap.ext hcon)
  let η : lam.H := Φ f v
  have hη (x : B) (hx : x ∈ D) : lam.op x η = (χ₀⁻¹ x : ℂ) • η := by
    have h1 (h : HaarL1 B) : lam.op x (integratedForm B lam (ι h) η) =
        (χ₀⁻¹ x : ℂ) • integratedForm B lam (ι h) η := by
      rw [← CoefficientApproximation.integratedForm_canonical_translate, ← hΨ, ← hΨ]
      have h2 (a : C₀(PontryaginDual B, ℂ)) : Ψ a η = Ψ (a * f) v := by
        rw [map_mul Ψ]
        rfl
      rw [h2, h2]
      have h3 : E (ι (HaarConvolution.leftTranslation haar x h)) * f =
          (χ₀⁻¹ x : ℂ) • (E (ι h) * f) := by
        ext χ
        change E (ι (HaarConvolution.leftTranslation haar x h)) χ * f χ =
          (χ₀⁻¹ x : ℂ) * (E (ι h) χ * f χ)
        by_cases hχ : χ * χ₀⁻¹ ∈ W
        · have h4 : χ⁻¹ x = χ₀⁻¹ x := by
            have h5 : χ x * χ₀⁻¹ x = 1 := hD _ hχ x hx
            have h6 : χ⁻¹ x * χ x = 1 := by
              change (χ⁻¹ * χ) x = 1
              rw [inv_mul_cancel]
              rfl
            calc χ⁻¹ x = χ⁻¹ x * (χ x * χ₀⁻¹ x) := by rw [h5, mul_one]
              _ = χ₀⁻¹ x := by rw [← mul_assoc, h6, one_mul]
          rw [htrans, h4, mul_assoc]
        · rw [hf χ hχ]
          simp
      rw [h3, map_smul]
      rfl
    obtain ⟨U, hU, hlim⟩ := happrox η
    refine tendsto_nhds_unique (((lam.op x).continuous.tendsto η).comp hlim)
      ((hlim.const_smul (χ₀⁻¹ x : ℂ)).congr fun h ↦ (h1 h).symm)
  refine (isCompact_closure_regular_coefficient (η := η) hv).of_isClosed_subset isClosed_closure
    (closure_mono fun x hx ↦ ?_)
  change ‖η‖ ^ 2 ≤ ‖⟪lam.op x η, η⟫_ℂ‖
  rw [hη x hx, inner_smul_left, norm_mul, inner_self_eq_norm_sq_to_K, RCLike.norm_conj,
    Circle.norm_coe, one_mul, norm_pow, RCLike.norm_ofReal, abs_norm]

end Papers.PedersenFellMooreRanks
