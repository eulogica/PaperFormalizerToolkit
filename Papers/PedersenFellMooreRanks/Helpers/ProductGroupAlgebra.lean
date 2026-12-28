module
public import Papers.PedersenFellMooreRanks.Helpers.HaarInversion
public import Papers.PedersenFellMooreRanks.Helpers.HaarProductIntegral
public import Papers.PedersenFellMooreRanks.Helpers.MaximalTensorFactorization
public import Papers.PedersenFellMooreRanks.Helpers.ProductRepresentations

/-!
# The group C*-algebra of a product of two groups

For locally compact groups G and L, the full group C*-algebra of G × L is the maximal tensor
product of the full group C*-algebras of G and L. A unitary representation of G × L is the same as
a pair of commuting unitary representations of G and L, and Fubini's theorem compares the
integrated forms. The two groups are arbitrary locally compact Hausdorff groups; no countability is
assumed.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open MeasureTheory MeasureTheory.Measure Topology Set Filter
open scoped InnerProductSpace CStarAlgebra

set_option linter.unusedSectionVars false

/-! ### Continuous functions with compact support in the group C*-algebra -/

section Compact

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

/-- The [canonical linear map](goal) from the integrable functions to the full group C*-algebra. -/
noncomputable def l1ToGroupAlgebra : HaarL1 P →ₗ[ℂ] FullGroupCStarAlgebra P :=
  (fullGroupCStarCompletionMap P).comp
    (Submodule.mkQ (fullGroupCStarConstruction P).completion.nullSubmodule)

/-- The [element of the full group C*-algebra](goal) given by [a continuous function](hyp:hf) [with
compact support](hyp:hfc). -/
noncomputable def compactElement (f : P → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    FullGroupCStarAlgebra P :=
  l1ToGroupAlgebra ((hf.integrable_of_hasCompactSupport (μ := haar) hfc).toL1 f)

/-- [In a unitary representation π, the element given by a continuous function f with compact
support acts by ξ ↦ ∫ f(x) π(x)ξ dx](goal). -/
lemma integratedForm_compactElement (π : StronglyContinuousUnitaryRepresentation.{u, u} P)
    (f : P → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (ξ : π.H) :
    integratedForm P π (compactElement f hf hfc) ξ = ∫ x, f x • π.op x ξ ∂haar := by
  have h1 := integratedForm_canonical P π
    ((hf.integrable_of_hasCompactSupport (μ := haar) hfc).toL1 f)
  refine (congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) h1).trans ?_
  rw [HaarConvolution.IsContractiveRepresentation.integratedForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [(hf.integrable_of_hasCompactSupport (μ := haar) hfc).coeFn_toL1] with x hx
  rw [hx]

/-- [The element of a sum of two functions is the sum of the elements](goal). -/
lemma compactElement_add (f g : P → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    compactElement (f + g) (hf.add hg) (hfc.add hgc) =
      compactElement f hf hfc + compactElement g hg hgc := by
  unfold compactElement
  rw [← map_add]
  rfl

/-- [The norm of the element of a function that is bounded by C and vanishes outside a compact set
K is at most C times the measure of K](goal). -/
lemma norm_compactElement_sub_le (f g : P → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) {K : Set P} (hK : IsCompact K) {C : ℝ}
    (hC : ∀ x, ‖f x - g x‖ ≤ C) (h0 : ∀ x ∉ K, f x - g x = 0) :
    ‖compactElement f hf hfc - compactElement g hg hgc‖ ≤
      C * (haar : Measure P).real K := by
  have hfi := hf.integrable_of_hasCompactSupport (μ := (haar : Measure P)) hfc
  have hgi := hg.integrable_of_hasCompactSupport (μ := (haar : Measure P)) hgc
  have h1 : compactElement f hf hfc - compactElement g hg hgc =
      l1ToGroupAlgebra ((hfi.sub hgi).toL1 (f - g)) := by
    unfold compactElement
    rw [← map_sub]
    rfl
  rw [h1]
  refine (norm_fullGroupCStarCompletionMap_le P _).trans ?_
  rw [L1.norm_of_fun_eq_integral_norm]
  have h2 : ∫ x, ‖(f - g) x‖ ∂(haar : Measure P) = ∫ x in K, ‖(f - g) x‖ ∂haar :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [Pi.sub_apply, h0 x hx, norm_zero]).symm
  rw [h2]
  refine (Real.le_norm_self _).trans ?_
  exact norm_setIntegral_le_of_norm_le_const (f := fun x ↦ ‖(f - g) x‖) hK.measure_lt_top
    fun x _ ↦ by
      rw [norm_norm]
      exact hC x

/-- [Continuous functions with compact support give a dense subset of the full group
C*-algebra](goal). -/
lemma dense_compactElement :
    Dense {a : FullGroupCStarAlgebra P | ∃ f hf hfc, a = compactElement f hf hfc} := by
  refine Metric.dense_iff.mpr fun a ε hε ↦ ?_
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.mp (fullGroupCStarL1_denseRange P) a (ε / 2)
    (by positivity)
  obtain ⟨g, h1, hg, hgi, hgc⟩ := HaarInversion.exists_compactSupport_lintegral_sub_le
    (L1.integrable_coeFn F) (ε := ENNReal.ofReal (ε / 4)) (by simpa using hε)
  refine ⟨compactElement g hg hgc, ?_, g, hg, hgc, rfl⟩
  rw [Metric.mem_ball, dist_comm]
  have h2 : ‖F - hgi.toL1 g‖ ≤ ε / 4 := by
    have h3 : F - hgi.toL1 g = ((L1.integrable_coeFn F).sub hgi).toL1 ((F : P → ℂ) - g) := by
      rw [Integrable.toL1_sub _ _ (L1.integrable_coeFn F) hgi, Integrable.toL1_coeFn]
    rw [h3, Integrable.norm_toL1_eq_lintegral_enorm, ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have h4 : dist (l1ToGroupAlgebra F) (compactElement g hg hgc) ≤ ε / 4 := by
    unfold compactElement
    rw [dist_eq_norm, ← map_sub]
    exact (norm_fullGroupCStarCompletionMap_le P _).trans h2
  calc dist a (compactElement g hg hgc) ≤ dist a (l1ToGroupAlgebra F) +
        dist (l1ToGroupAlgebra F) (compactElement g hg hgc) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hF (h4.trans (by linarith))
    _ = ε := by ring

end Compact

/-! ### Approximation by products -/

section Approximation

variable {G L : Type u} [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
  [TopologicalSpace L] [T2Space L]

/-- [A continuous function F on a product](hyp:hF) [with compact support](hyp:hFc) [is a uniform
limit of finite sums of products f(x)h(y) of continuous functions with compact support, all
supported in one compact set](goal). -/
lemma exists_sum_products_near (F : G × L → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∃ K : Set (G × L), IsCompact K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (t : Finset G) (f : t → G → ℂ) (h : t → L → ℂ),
        (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) ∧
        (∀ i, Continuous (h i) ∧ HasCompactSupport (h i)) ∧
        (∀ p, ‖F p - ∑ i, f i p.1 * h i p.2‖ ≤ ε) ∧
        ∀ p ∉ K, F p - ∑ i, f i p.1 * h i p.2 = 0 := by
  let S : Set G := Prod.fst '' tsupport F
  let M : Set L := Prod.snd '' tsupport F
  have hS : IsCompact S := hFc.isCompact.image continuous_fst
  have hM : IsCompact M := hFc.isCompact.image continuous_snd
  have h0 (x : G) (y : L) (h : F (x, y) ≠ 0) : x ∈ S ∧ y ∈ M :=
    ⟨⟨_, subset_tsupport _ h, rfl⟩, ⟨_, subset_tsupport _ h, rfl⟩⟩
  obtain ⟨S', hS', hSS⟩ := exists_compact_superset hS
  refine ⟨S' ×ˢ M, hS'.prod hM, fun ε hε ↦ ?_⟩
  -- Near x the slices of F are uniformly close to the slice at x.
  have h1 (x : G) : ∀ᶠ x' in 𝓝 x, ∀ y ∈ M, ‖F (x', y) - F (x, y)‖ < ε := by
    refine hM.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h2 : Continuous fun p : G × L ↦ ‖F (p.1, p.2) - F (x, p.2)‖ := by fun_prop
    have h3 : ‖F (x, y) - F (x, y)‖ < ε := by simpa using hε
    exact h2.continuousAt.eventually (gt_mem_nhds h3)
  have h1' (x : G) : ∀ᶠ x' in 𝓝 x, ∀ y, ‖F (x', y) - F (x, y)‖ < ε := by
    filter_upwards [h1 x] with x' hx' y
    by_cases hy : y ∈ M
    · exact hx' y hy
    · have h2 : F (x', y) = 0 := by
        by_contra h
        exact hy (h0 _ _ h).2
      have h3 : F (x, y) = 0 := by
        by_contra h
        exact hy (h0 _ _ h).2
      rw [h2, h3, sub_zero, norm_zero]
      exact hε
  choose U hU hUo hxU using fun x ↦ eventually_nhds_iff.mp (h1' x)
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun x ↦ U x ∩ interior S') fun x hx ↦
    ((hUo x).inter isOpen_interior).mem_nhds ⟨hxU x, hSS hx⟩
  obtain ⟨f, hfs, hfc⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hS
    (fun i : t ↦ U i ∩ interior S') (fun i ↦ (hUo i).inter isOpen_interior)
    (locallyFinite_of_finite _) (fun x hx ↦ by
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩)
  have hsupp (i : t) (x : G) (h : f i x ≠ 0) : x ∈ U i ∩ interior S' :=
    hfs i (subset_tsupport _ h)
  have hsum (x : G) (hx : x ∈ S) : ∑ i, f i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one hx
  have hsum' (x : G) : ∑ i, f i x ≤ 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_le_one x
  refine ⟨t, fun i x ↦ (f i x : ℂ), fun i y ↦ F (i, y), fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩,
    fun p ↦ ?_, fun p hp ↦ ?_⟩
  · exact Complex.continuous_ofReal.comp (f i).continuous
  · exact (hfc i).comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
  · fun_prop
  · refine HasCompactSupport.of_support_subset_isCompact hM fun y hy ↦ (h0 _ _ hy).2
  · obtain ⟨x, y⟩ := p
    have h2 : F (x, y) - ∑ i, (f i x : ℂ) * F (i, y) =
        ∑ i, (f i x : ℂ) * (F (x, y) - F (i, y)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      by_cases hx : x ∈ S
      · rw [← Complex.ofReal_sum, hsum x hx, Complex.ofReal_one, one_mul]
      · have h3 : F (x, y) = 0 := by
          by_contra h
          exact hx (h0 _ _ h).1
        rw [h3, mul_zero]
    rw [h2]
    calc ‖∑ i, (f i x : ℂ) * (F (x, y) - F (i, y))‖ ≤ ∑ i, f i x * ε := by
          refine norm_sum_le_of_le _ fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (f.nonneg i x)]
          by_cases hi : f i x = 0
          · rw [hi, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hU i x (hsupp i x hi).1 y).le (f.nonneg i x)
      _ = (∑ i, f i x) * ε := by rw [Finset.sum_mul]
      _ ≤ ε := mul_le_of_le_one_left hε.le (hsum' x)
  · obtain ⟨x, y⟩ := p
    have h2 : F (x, y) = 0 := by
      by_contra h
      exact hp ⟨interior_subset (hSS (h0 _ _ h).1), (h0 _ _ h).2⟩
    have h3 : ∑ i, (f i x : ℂ) * F (i, y) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_contra h
      have h4 := left_ne_zero_of_mul h
      have h5 := right_ne_zero_of_mul h
      exact hp ⟨interior_subset (hsupp i x (by exact_mod_cast h4)).2, (h0 _ _ h5).2⟩
    rw [h2, h3, sub_zero]

end Approximation

section Product

variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L]
  [BorelSpace L] [MeasurableSpace (G × L)] [BorelSpace (G × L)]

variable {G L} in
/-- [The product f(x)h(y) of two functions with compact support has compact support](goal). -/
lemma hasCompactSupport_product {f : G → ℂ} {h : L → ℂ} (hf : HasCompactSupport f)
    (hh : HasCompactSupport h) : HasCompactSupport fun p : G × L ↦ f p.1 * h p.2 := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hh.isCompact)
    fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩

variable {G L} in
/-- For [a unitary representation R of G × L](hyp:R), the [integrated form of the restriction of R
to G](goal), acting on the space of R. -/
noncomputable def leftForm (R : GroupUnitaryRepresentation (G × L)) :
    FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (R.H →L[ℂ] R.H) :=
  integratedForm G (productLeftRepresentation G L R)

variable {G L} in
/-- For [a unitary representation R of G × L](hyp:R), the [integrated form of the restriction of R
to L](goal), acting on the space of R. -/
noncomputable def rightForm (R : GroupUnitaryRepresentation (G × L)) :
    FullGroupCStarAlgebra L →⋆ₙₐ[ℂ] (R.H →L[ℂ] R.H) :=
  integratedForm L (productRightRepresentation G L R)

variable {G L} in
/-- [In the restriction of R to G, the element given by f acts by ξ ↦ ∫ f(g) R(g, 1)ξ dg](goal). -/
lemma leftForm_compactElement (R : GroupUnitaryRepresentation (G × L)) (f : G → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (ξ : R.H) :
    leftForm R (compactElement f hf hfc) ξ = ∫ g, f g • R.op (g, 1) ξ ∂haar :=
  integratedForm_compactElement (productLeftRepresentation G L R) f hf hfc ξ

variable {G L} in
/-- [In the restriction of R to L, the element given by h acts by ξ ↦ ∫ h(l) R(1, l)ξ dl](goal). -/
lemma rightForm_compactElement (R : GroupUnitaryRepresentation (G × L)) (h : L → ℂ)
    (hh : Continuous h) (hhc : HasCompactSupport h) (ξ : R.H) :
    rightForm R (compactElement h hh hhc) ξ = ∫ l, h l • R.op (1, l) ξ ∂haar :=
  integratedForm_compactElement (productRightRepresentation G L R) h hh hhc ξ

/-- [For some positive number c, and for all continuous functions f and h with compact support, the
product of the integrated forms of f and h in a unitary representation of the product group is c
times the integrated form of f(x)h(y)](goal). -/
theorem exists_integratedForm_mul : ∃ c : ℝ, 0 < c ∧
    ∀ (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (h : L → ℂ) (hh : Continuous h)
      (hhc : HasCompactSupport h) (R : GroupUnitaryRepresentation (G × L)),
      leftForm R (compactElement f hf hfc) *
          rightForm R (compactElement h hh hhc) =
        integratedForm (G × L) R ((c : ℂ) • compactElement (fun p : G × L ↦ f p.1 * h p.2)
          (by fun_prop) (hasCompactSupport_product hfc hhc)) := by
  obtain ⟨c, hc0, hc⟩ := HaarProduct.exists_iterated_eq (ContinuousMulEquiv.refl (G × L))
  refine ⟨c, hc0, fun f hf hfc h hh hhc R ↦ ?_⟩
  ext ξ
  refine ext_inner_left ℂ fun η ↦ ?_
  let F : G × L → ℂ := fun p ↦ f p.1 * h p.2
  have hFc : HasCompactSupport F := hasCompactSupport_product hfc hhc
  let Φ : G × L → ℂ := fun p ↦ ⟪η, F p • R.op p ξ⟫_ℂ
  have hR : Continuous fun p ↦ R.op p ξ := R.stronglyContinuous ξ
  have hΦ : Continuous Φ := continuous_const.inner ((by fun_prop : Continuous F).smul hR)
  have hFR : HasCompactSupport fun p ↦ F p • R.op p ξ := hFc.smul_right
  have hΦc : HasCompactSupport Φ := hFR.comp_left (g := fun v ↦ ⟪η, v⟫_ℂ) (inner_zero_right _)
  have h1 := hc Φ hΦ hΦc
  -- The left-hand side is the iterated integral.
  let v : R.H := ∫ l, h l • R.op (1, l) ξ ∂haar
  have hv : Integrable (fun l ↦ h l • R.op (1, l) ξ) (haar : Measure L) :=
    (hh.smul (hR.comp (by fun_prop : Continuous fun l : L ↦ ((1 : G), l)))
      ).integrable_of_hasCompactSupport hhc.smul_right
  have h2 (g : G) : ⟪η, f g • R.op (g, 1) v⟫_ℂ = ∫ l, Φ (g, l) ∂haar := by
    let T : R.H →L[ℂ] ℂ := (innerSL ℂ η).comp (f g • R.op (g, 1))
    have h3 : T v = ∫ l, T (h l • R.op (1, l) ξ) ∂haar := (T.integral_comp_comm hv).symm
    refine h3.trans (integral_congr_ae (.of_forall fun l ↦ ?_))
    change ⟪η, f g • R.op (g, 1) (h l • R.op (1, l) ξ)⟫_ℂ = ⟪η, (f g * h l) • R.op (g, l) ξ⟫_ℂ
    have h4 : R.op (g, l) = R.op (g, 1) * R.op (1, l) := by
      rw [← R.map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [h4, map_smul, smul_smul, mul_apply_eq_comp]
  have hu : Integrable (fun g ↦ f g • R.op (g, 1) v) (haar : Measure G) :=
    (hf.smul ((R.stronglyContinuous v).comp (by fun_prop : Continuous fun g : G ↦ (g, (1 : L))))
      ).integrable_of_hasCompactSupport hfc.smul_right
  have h5 : ⟪η, (leftForm R (compactElement f hf hfc) *
      rightForm R (compactElement h hh hhc)) ξ⟫_ℂ = ∫ g, ∫ l, Φ (g, l) ∂haar ∂haar := by
    rw [mul_apply_eq_comp, rightForm_compactElement, leftForm_compactElement]
    exact (integral_inner hu η).symm.trans (integral_congr_ae (.of_forall h2))
  refine h5.trans (h1.trans ?_)
  have hF : Integrable (fun p ↦ F p • R.op p ξ) (haar : Measure (G × L)) :=
    ((by fun_prop : Continuous F).smul hR).integrable_of_hasCompactSupport hFR
  rw [map_smul, _root_.smul_apply, integratedForm_compactElement, inner_smul_right]
  exact congrArg (fun z ↦ (c : ℂ) * z) (integral_inner hF η)

/-- [There is a *-homomorphism J from the maximal tensor product of the group C*-algebras to the
group C*-algebra of the product, such that in every unitary representation of the product group
J(a ⊗ b) acts as the product of the integrated forms of a and b](goal). -/
theorem exists_tensor_to_product :
    ∃ J : MaximalCStarTensorProduct (A := FullGroupCStarAlgebra G) (B := FullGroupCStarAlgebra L)
        →⋆ₙₐ[ℂ] FullGroupCStarAlgebra (G × L),
      ∀ (R : GroupUnitaryRepresentation (G × L)) (a : FullGroupCStarAlgebra G)
        (b : FullGroupCStarAlgebra L),
        integratedForm (G × L) R (J (maximalCStarTensorProductElementary a b)) =
          leftForm R a *
            rightForm R b := by
  obtain ⟨c, -, hc⟩ := exists_integratedForm_mul G L
  -- The representation of the tensor product given by a representation of the product group.
  have hcomm (R : GroupUnitaryRepresentation (G × L)) (a : FullGroupCStarAlgebra G)
      (b : FullGroupCStarAlgebra L) :
      leftForm R a *
          rightForm R b =
        rightForm R b *
          leftForm R a := by
    have hgroup (g : G) (l : L) : R.op (g, 1) * R.op (1, l) = R.op (1, l) * R.op (g, 1) := by
      rw [← R.map_mul, ← R.map_mul]
      simp only [Prod.mk_mul_mk, mul_one, one_mul]
    refine integratedForm_commutes L (productRightRepresentation G L R)
      (leftForm R a) (fun l ↦ ?_) b
    exact (integratedForm_commutes G (productLeftRepresentation G L R) (R.op (1, l))
      (fun g ↦ (hgroup g l).symm) a).symm
  refine exists_starHom_of_commuting_family (fun R ↦ integratedForm (G × L) R) leftForm rightForm
    (fun b C hC h ↦ norm_le_of_forall_irreducible (G × L) hC fun π ↦ h π.1) hcomm
    (dense_compactElement (P := G)) (dense_compactElement (P := L)) ?_
  rintro _ ⟨f, hf, hfc, rfl⟩ _ ⟨h, hh, hhc, rfl⟩
  exact ⟨_, fun R ↦ (hc f hf hfc h hh hhc R).symm⟩

/-- [Two commuting unitary representations of G and L on one Hilbert space](hyp:h) [are the
restrictions of a unitary representation of G × L](goal). -/
theorem exists_product_representation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {α : G → H →L[ℂ] H} (hα : HaarConvolution.IsContractiveRepresentation α)
    {β : L → H →L[ℂ] H} (hβ : HaarConvolution.IsContractiveRepresentation β)
    (h : ∀ g l, α g * β l = β l * α g) :
    HaarConvolution.IsContractiveRepresentation fun p : G × L ↦ α p.1 * β p.2 where
  map_one := by rw [Prod.fst_one, Prod.snd_one, hα.map_one, hβ.map_one, one_mul]
  map_mul p q := by
    rw [Prod.fst_mul, Prod.snd_mul, hα.map_mul, hβ.map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (α q.1), h, mul_assoc]
  norm_le p ξ := (hα.norm_le p.1 _).trans (hβ.norm_le p.2 ξ)
  continuous ξ := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun q : G × L ↦ ‖β q.2 ξ - β p.2 ξ‖ +
        ‖α q.1 (β p.2 ξ) - α p.1 (β p.2 ξ)‖) (𝓝 p) (𝓝 0) := by
      have h2 : Continuous fun q : G × L ↦ ‖β q.2 ξ - β p.2 ξ‖ +
          ‖α q.1 (β p.2 ξ) - α p.1 (β p.2 ξ)‖ :=
        (((hβ.continuous ξ).comp continuous_snd).sub continuous_const).norm.add
          (((hα.continuous _).comp continuous_fst).sub continuous_const).norm
      have h3 := h2.tendsto p
      simpa only [sub_self, norm_zero, add_zero] using h3
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) h1
    change ‖α q.1 (β q.2 ξ) - α p.1 (β p.2 ξ)‖ ≤ _
    calc ‖α q.1 (β q.2 ξ) - α p.1 (β p.2 ξ)‖ =
          ‖α q.1 (β q.2 ξ - β p.2 ξ) + (α q.1 (β p.2 ξ) - α p.1 (β p.2 ξ))‖ := by
            rw [map_sub, sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (hα.norm_le _ _) _)

/-- [Two nondegenerate representations φ of C*(G) and ψ of C*(L) on one Hilbert space](hyp:hφ) [with
commuting ranges](hyp:hcomm) [are the integrated forms of the two restrictions of a unitary
representation of G × L](goal). -/
theorem exists_product_of_commuting {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ψ : FullGroupCStarAlgebra L →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a)
    (hφ : (⨆ a, LinearMap.range (φ a).toLinearMap).topologicalClosure = ⊤)
    (hψ : (⨆ b, LinearMap.range (ψ b).toLinearMap).topologicalClosure = ⊤) :
    ∃ (ρ : G × L → H →L[ℂ] H) (hρ : HaarConvolution.IsContractiveRepresentation ρ),
      (∀ a, leftForm (unitaryOfContractive hρ) a = φ a) ∧
        ∀ b, rightForm (unitaryOfContractive hρ) b = ψ b := by
  obtain ⟨α, hα, h1⟩ := exists_group_representation G ⟨H, φ, hφ⟩
  obtain ⟨β, hβ, h2⟩ := exists_group_representation L ⟨H, ψ, hψ⟩
  have h1' (a : FullGroupCStarAlgebra G) (ξ : H) :
      integratedForm G (unitaryOfContractive hα) a ξ = φ a ξ :=
    congrArg (fun T : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (H →L[ℂ] H) ↦ T a ξ) h1
  have h2' (b : FullGroupCStarAlgebra L) (ξ : H) :
      integratedForm L (unitaryOfContractive hβ) b ξ = ψ b ξ :=
    congrArg (fun T : FullGroupCStarAlgebra L →⋆ₙₐ[ℂ] (H →L[ℂ] H) ↦ T b ξ) h2
  have h3 (g : G) (b : FullGroupCStarAlgebra L) (ξ : H) : ψ b (α g ξ) = α g (ψ b ξ) := by
    refine (integratedForm_intertwines_iff G (unitaryOfContractive hα) (unitaryOfContractive hα)
      (ψ b)).mpr (fun a ξ ↦ ?_) g ξ
    exact (congrArg (ψ b) (h1' a ξ)).trans
      ((congrArg (fun T : H →L[ℂ] H ↦ T ξ) (hcomm a b).symm).trans (h1' a (ψ b ξ)).symm)
  have h4 (g : G) (l : L) (ξ : H) : α g (β l ξ) = β l (α g ξ) := by
    refine (integratedForm_intertwines_iff L (unitaryOfContractive hβ) (unitaryOfContractive hβ)
      (α g)).mpr (fun b ξ ↦ ?_) l ξ
    exact (congrArg (α g) (h2' b ξ)).trans ((h3 g b ξ).symm.trans (h2' b (α g ξ)).symm)
  have hρ := exists_product_representation G L hα hβ fun g l ↦
    ContinuousLinearMap.ext fun ξ ↦ h4 g l ξ
  refine ⟨_, hρ, fun a ↦ ContinuousLinearMap.ext fun ξ ↦ ?_,
    fun b ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  · refine ((integratedForm_intertwines_iff G
      (productLeftRepresentation G L (unitaryOfContractive hρ)) (unitaryOfContractive hα)
        (ContinuousLinearMap.id ℂ H)).mp (fun g ξ ↦ ?_) a ξ).trans (h1' a ξ)
    change α g (β 1 ξ) = α g ξ
    exact congrArg (fun T : H →L[ℂ] H ↦ α g (T ξ)) hβ.map_one
  · refine ((integratedForm_intertwines_iff L
      (productRightRepresentation G L (unitaryOfContractive hρ)) (unitaryOfContractive hβ)
        (ContinuousLinearMap.id ℂ H)).mp (fun l ξ ↦ ?_) b ξ).trans (h2' b ξ)
    change α 1 (β l ξ) = β l ξ
    exact congrArg (fun T : H →L[ℂ] H ↦ T (β l ξ)) hα.map_one

/-- [Every irreducible representation of the maximal tensor product of the group C*-algebras comes
from a unitary representation R of the product group: its value at a ⊗ b is the product of the
integrated forms of a and b in the restrictions of R](goal). -/
theorem exists_group_representation_of_tensor
    (τ : IrreducibleHilbertRepresentation.{u, u} (MaximalCStarTensorProduct
      (A := FullGroupCStarAlgebra G) (B := FullGroupCStarAlgebra L))) :
    ∃ (ρ : G × L → τ.1.H →L[ℂ] τ.1.H) (hρ : HaarConvolution.IsContractiveRepresentation ρ),
      ∀ a b, τ.1.ρ (maximalCStarTensorProductElementary a b) =
        leftForm (unitaryOfContractive hρ) a * rightForm (unitaryOfContractive hρ) b := by
  obtain ⟨φ, ψ, hcomm, hτ, hφ, hψ⟩ := exists_commuting_factors τ
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_product_of_commuting G L φ ψ hcomm hφ hψ
  refine ⟨ρ, hρ, fun a b ↦ (hτ a b).trans ?_⟩
  exact congrArg₂ (fun S T : τ.1.H →L[ℂ] τ.1.H ↦ S * T) (h1 a).symm (h2 b).symm

/-- [The full group C*-algebra of a product of two locally compact groups is the maximal tensor
product of their full group C*-algebras; in every unitary representation of the product group the
elementary tensor a ⊗ b acts as the product of the integrated forms of a and b](goal). -/
theorem exists_productGroupAlgebra_equiv :
    ∃ e : FullGroupCStarAlgebra (G × L) ≃⋆ₐ[ℂ] MaximalCStarTensorProduct
        (A := FullGroupCStarAlgebra G) (B := FullGroupCStarAlgebra L),
      ∀ (R : GroupUnitaryRepresentation (G × L)) (a : FullGroupCStarAlgebra G)
        (b : FullGroupCStarAlgebra L),
        integratedForm (G × L) R (e.symm (maximalCStarTensorProductElementary a b)) =
          leftForm R a *
            rightForm R b := by
  obtain ⟨J, hJ⟩ := exists_tensor_to_product G L
  obtain ⟨c, hc0, hc⟩ := exists_integratedForm_mul G L
  have hinj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).mpr fun m hm ↦ ?_
    by_contra hm0
    obtain ⟨τ, hτ⟩ := exists_irreducible_norm_eq hm0
    obtain ⟨ρ, hρ, h1⟩ := exists_group_representation_of_tensor G L τ
    have h2 : τ.1.ρ = (integratedForm (G × L) (unitaryOfContractive hρ)).comp J :=
      NonUnitalTensorModel.hom_ext _ _ fun a b ↦ (h1 a b).trans (hJ _ a b).symm
    have h3 : τ.1.ρ m = 0 := by
      rw [h2]
      change integratedForm (G × L) (unitaryOfContractive hρ) (J m) = 0
      rw [hm, map_zero]
    rw [h3, norm_zero] at hτ
    exact hm0 (norm_eq_zero.mp hτ.symm)
  have hiso : Isometry J := NonUnitalStarAlgHom.isometry J hinj
  let V : Submodule ℂ (FullGroupCStarAlgebra (G × L)) := LinearMap.range
    (J : MaximalCStarTensorProduct (A := FullGroupCStarAlgebra G)
      (B := FullGroupCStarAlgebra L) →ₗ[ℂ] FullGroupCStarAlgebra (G × L))
  have hV : IsClosed (V : Set (FullGroupCStarAlgebra (G × L))) := by
    have h1 : (V : Set (FullGroupCStarAlgebra (G × L))) = Set.range J := rfl
    rw [h1]
    exact hiso.isClosedEmbedding.isClosed_range
  -- The range contains the products of functions, and therefore everything.
  have h1 (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (h : L → ℂ)
      (hh : Continuous h) (hhc : HasCompactSupport h) :
      compactElement (fun p : G × L ↦ f p.1 * h p.2) (by fun_prop)
        (hasCompactSupport_product hfc hhc) ∈ V := by
    have h2 : J (maximalCStarTensorProductElementary (compactElement f hf hfc)
        (compactElement h hh hhc)) = (c : ℂ) • compactElement (fun p : G × L ↦ f p.1 * h p.2)
          (by fun_prop) (hasCompactSupport_product hfc hhc) := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      refine norm_le_of_forall_irreducible (G × L) le_rfl fun π ↦ ?_
      rw [map_sub, hJ, hc, sub_self, norm_zero]
    have h3 : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    refine (V.smul_mem_iff h3).mp ?_
    rw [← h2]
    exact ⟨_, rfl⟩
  have h2 (F : G × L → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F) :
      compactElement F hF hFc ∈ V := by
    obtain ⟨K, hK, h3⟩ := exists_sum_products_near F hF hFc
    refine hV.closure_subset (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    have hm : 0 ≤ (haar : Measure (G × L)).real K := measureReal_nonneg
    obtain ⟨t, f, h, hf, hh, h4, h5⟩ :=
      h3 (ε / (2 * ((haar : Measure (G × L)).real K + 1))) (by positivity)
    have h6 : ∃ (hs : Continuous (∑ i, fun p : G × L ↦ f i p.1 * h i p.2))
        (hsc : HasCompactSupport (∑ i, fun p : G × L ↦ f i p.1 * h i p.2)),
        compactElement _ hs hsc ∈ V := by
      refine Finset.sum_induction _ (fun F : G × L → ℂ ↦ ∃ (hs : Continuous F)
        (hsc : HasCompactSupport F), compactElement F hs hsc ∈ V) ?_ ?_ fun i _ ↦ ?_
      · rintro F F' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
        refine ⟨h1.add h1', h2.add h2', ?_⟩
        rw [compactElement_add F F' h1 h2 h1' h2']
        exact V.add_mem h3 h3'
      · refine ⟨continuous_zero, HasCompactSupport.zero, ?_⟩
        have h7 : compactElement (0 : G × L → ℂ) continuous_zero HasCompactSupport.zero = 0 := by
          have h8 := compactElement_add (0 : G × L → ℂ) 0 continuous_zero HasCompactSupport.zero
            continuous_zero HasCompactSupport.zero
          simp only [add_zero] at h8
          exact left_eq_add.mp h8
        rw [h7]
        exact V.zero_mem
      · have h7 := (hf i).1
        have h8 := (hh i).1
        exact ⟨by fun_prop, hasCompactSupport_product (hf i).2 (hh i).2,
          h1 _ (hf i).1 (hf i).2 _ (hh i).1 (hh i).2⟩
    obtain ⟨hs, hsc, h7⟩ := h6
    refine ⟨_, h7, ?_⟩
    rw [dist_eq_norm]
    refine (norm_compactElement_sub_le F _ hF hFc hs hsc hK
      (C := ε / (2 * ((haar : Measure (G × L)).real K + 1))) (fun p ↦ ?_) fun p hp ↦ ?_).trans_lt ?_
    · rw [Finset.sum_apply]
      exact h4 p
    · rw [Finset.sum_apply]
      exact h5 p hp
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hsurj : Function.Surjective J := fun x ↦ by
    have h3 : x ∈ V := hV.closure_subset
      (closure_mono (by rintro _ ⟨F, hF, hFc, rfl⟩; exact h2 F hF hFc) (dense_compactElement x))
    exact h3
  refine ⟨(StarAlgEquiv.ofBijective J ⟨hinj, hsurj⟩).symm, fun R a b ↦ ?_⟩
  rw [StarAlgEquiv.symm_symm]
  exact hJ R a b

end Product

end Papers.PedersenFellMooreRanks
