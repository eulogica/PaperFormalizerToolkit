module

public import Papers.PedersenFellMooreRanks.Helpers.CharacterTwist
public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation
public import Papers.PedersenFellMooreRanks.Helpers.NormalRestrictionCliffordOrbit
public import Papers.PedersenFellMooreRanks.Helpers.OpenFiniteIndexHilbertInduction
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Representations induced from twists by characters

Let N be an open normal subgroup of finite index in a locally compact group G and let σ be a
finite-dimensional unitary representation of N. The representations of G induced from the twists
σ ⊗ χ act on the same Hilbert space. Their operators, for elements of G in a compact set and for
elements of the group C*-algebra, converge in norm as the character χ converges to the trivial
character. If σ is irreducible and not equivalent to its conjugates by the representatives of the
nontrivial cosets, then the induced representation is irreducible.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology MeasureTheory Measure
open scoped InnerProductSpace

section Irreducible

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hOpen : IsOpen (N : Set G))
  (σ : GroupUnitaryRepresentation N) [FiniteDimensional ℂ σ.H]

omit [TopologicalSpace G] [IsTopologicalGroup G] [N.FiniteIndex] in
/-- [Right translation by an element of a normal subgroup fixes the right cosets](goal). -/
lemma mk_out_mul_of_normal (q : openInductionRightCosets N) (h : N) :
    (Quotient.mk _ (q.out * h.1) : openInductionRightCosets N) = q := by
  conv_rhs => rw [← Quotient.out_eq q]
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  have h1 := (inferInstance : N.Normal).conj_mem h.1⁻¹ (N.inv_mem h.2) q.out
  simpa [mul_assoc] using h1

/-- [The elements of N act on the coordinate at a right coset q through conjugation by the
representative of q](goal). -/
lemma openFiniteIndexHilbertAction_normal (h : N) (v : openFiniteIndexHilbertSpace N σ)
    (q : openInductionRightCosets N) :
    openFiniteIndexHilbertAction N hOpen σ h.1 v q =
      σ.op (normalSubgroupConjugationHom N q.out⁻¹ h) (v q) := by
  have h1 : openInductionCoefficient N (q.out * h.1) =
      normalSubgroupConjugationHom N q.out⁻¹ h := by
    apply Subtype.ext
    change q.out * h.1 * (Quotient.mk (QuotientGroup.rightRel N) (q.out * h.1)).out⁻¹ =
      q.out⁻¹⁻¹ * h.1 * q.out⁻¹
    rw [mk_out_mul_of_normal, inv_inv]
  rw [openFiniteIndexHilbertAction_apply, h1, mk_out_mul_of_normal]

omit [N.Normal] in
/-- [The element q⁻¹q' formed with coset representatives moves the coordinate at q' to the
coordinate at q](goal). -/
lemma openFiniteIndexHilbertAction_transport (v : openFiniteIndexHilbertSpace N σ)
    (q q' : openInductionRightCosets N) :
    openFiniteIndexHilbertAction N hOpen σ (q.out⁻¹ * q'.out) v q = v q' := by
  rw [openFiniteIndexHilbertAction_apply, mul_inv_cancel_left, Quotient.out_eq,
    openInductionCoefficient_out, σ.map_one]
  rfl

/-- **Mackey's criterion.** [Let σ be irreducible](hyp:hσ). [If no nonzero operator intertwines σ
and its conjugate by q'q⁻¹ for distinct right cosets q and q' with chosen representatives](hyp:hne),
then [the induced representation is irreducible](goal). -/
theorem openFiniteIndexHilbertInduction_isIrreducible (hσ : σ.IsIrreducible)
    (hne : ∀ q q' : openInductionRightCosets N, q ≠ q' → ∀ S : σ.H →L[ℂ] σ.H,
      (∀ h v, S (σ.op h v) = σ.op (normalSubgroupConjugationHom N (q'.out * q.out⁻¹) h) (S v)) →
      S = 0) :
    (openFiniteIndexHilbertInduction N hOpen σ).IsIrreducible := by
  classical
  let E := openFiniteIndexHilbertSpace N σ
  let T := openFiniteIndexHilbertAction N hOpen σ
  have := hσ.1
  have : Nontrivial E := by
    obtain ⟨x, hx⟩ := exists_ne (0 : σ.H)
    refine ⟨WithLp.toLp 2 fun _ ↦ x, 0, fun h ↦ hx ?_⟩
    exact congrFun (congrArg (WithLp.ofLp) h) (Quotient.mk _ 1)
  have hTinner (g : G) (x y : E) : ⟪T g x, y⟫_ℂ = ⟪x, T g⁻¹ y⟫_ℂ := by
    have h1 := openFiniteIndexHilbertAction_inner N hOpen σ g x (T g⁻¹ y)
    have h2 : T g (T g⁻¹ y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← h1]
    exact congrArg (fun z ↦ ⟪T g x, z⟫_ℂ) h2.symm
  refine ⟨this, fun V _ hV ↦ ?_⟩
  let V : Submodule ℂ E := V
  have hV (g : G) (x : E) (hx : x ∈ V) : T g x ∈ V := hV g x hx
  have : V.HasOrthogonalProjection := inferInstance
  let P : E →L[ℂ] E := V.starProjection
  have hPT (g : G) (x : E) : P (T g x) = T g (P x) := by
    refine V.eq_starProjection_of_mem_of_inner_eq_zero
      (hV g _ (V.starProjection_apply_mem x)) fun w hw ↦ ?_
    rw [← map_sub, hTinner]
    exact V.starProjection_inner_eq_zero x _ (hV g⁻¹ w hw)
  -- The matrix entries of the projection.
  let e (q : openInductionRightCosets N) : σ.H →L[ℂ] E :=
    LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun _ : openInductionRightCosets N ↦ σ.H) q)
  have he (q q' : openInductionRightCosets N) (w : σ.H) :
      e q' w q = if q = q' then w else 0 := by
    change (Pi.single q' w : openInductionRightCosets N → σ.H) q = _
    rw [Pi.single_apply]
  let p (q : openInductionRightCosets N) : E →L[ℂ] σ.H := PiLp.proj 2 _ q
  let B (q q' : openInductionRightCosets N) : σ.H →L[ℂ] σ.H := (p q).comp (P.comp (e q'))
  have hB (q q') (w : σ.H) : B q q' w = P (e q' w) q := rfl
  have hsum (x : E) : x = ∑ q', e q' (x q') := by
    ext q
    have h1 : (∑ q', e q' (x q')) q = ∑ q', e q' (x q') q := by
      exact map_sum (p q) (fun q' ↦ e q' (x q')) Finset.univ
    rw [h1]
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hTe (h : N) (q' : openInductionRightCosets N) (w : σ.H) :
      T h.1 (e q' w) = e q' (σ.op (normalSubgroupConjugationHom N q'.out⁻¹ h) w) := by
    ext q
    refine (openFiniteIndexHilbertAction_normal N hOpen σ h _ q).trans ?_
    rw [he, he]
    split_ifs with hq
    · rw [hq]
    · rw [map_zero]
  have hBcomm (q q' : openInductionRightCosets N) (h : N) (w : σ.H) :
      B q q' (σ.op (normalSubgroupConjugationHom N q'.out⁻¹ h) w) =
        σ.op (normalSubgroupConjugationHom N q.out⁻¹ h) (B q q' w) := by
    rw [hB, hB, ← hTe, hPT]
    exact openFiniteIndexHilbertAction_normal N hOpen σ h _ q
  have hBcomm' (q q' : openInductionRightCosets N) (k : N) (w : σ.H) :
      B q q' (σ.op k w) =
        σ.op (normalSubgroupConjugationHom N (q'.out * q.out⁻¹) k) (B q q' w) := by
    have h1 := hBcomm q q' (normalSubgroupConjugationHom N q'.out k) w
    have h2 : normalSubgroupConjugationHom N q'.out⁻¹ (normalSubgroupConjugationHom N q'.out k) =
        k := by
      apply Subtype.ext
      change q'.out⁻¹⁻¹ * (q'.out⁻¹ * k.1 * q'.out) * q'.out⁻¹ = k.1
      group
    have h3 : normalSubgroupConjugationHom N q.out⁻¹ (normalSubgroupConjugationHom N q'.out k) =
        normalSubgroupConjugationHom N (q'.out * q.out⁻¹) k := by
      apply Subtype.ext
      change q.out⁻¹⁻¹ * (q'.out⁻¹ * k.1 * q'.out) * q.out⁻¹ =
        (q'.out * q.out⁻¹)⁻¹ * k.1 * (q'.out * q.out⁻¹)
      group
    rwa [h2, h3] at h1
  have hoff (q q' : openInductionRightCosets N) (hq : q ≠ q') : B q q' = 0 :=
    hne q q' hq _ (hBcomm' q q')
  have hdiag (q : openInductionRightCosets N) : ∃ c : ℂ, ∀ w, B q q w = c • w := by
    refine hσ.exists_eq_smul_one _ fun k w ↦ ?_
    have h1 := hBcomm' q q k w
    rw [mul_inv_cancel] at h1
    have h2 : normalSubgroupConjugationHom N 1 k = k := by
      apply Subtype.ext
      change (1 : G)⁻¹ * k.1 * 1 = k.1
      group
    rwa [h2] at h1
  choose c hc using hdiag
  have hPq (x : E) (q : openInductionRightCosets N) : P x q = c q • x q := by
    have h1 : P x q = ∑ q', B q q' (x q') := by
      conv_lhs => rw [hsum x]
      exact map_sum ((p q).comp P) (fun q' ↦ e q' (x q')) Finset.univ
    rw [h1, Finset.sum_eq_single q (fun q' _ hq' ↦ by rw [hoff q q' hq'.symm]; rfl)
      (fun h ↦ absurd (Finset.mem_univ q) h), hc]
  let q₀ : openInductionRightCosets N := Quotient.mk _ 1
  have hceq (q : openInductionRightCosets N) : c q = c q₀ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : σ.H)
    let x : E := e q w
    have hx : x q = w := by rw [he, if_pos rfl]
    have h1 : P (T (q₀.out⁻¹ * q.out) x) q₀ = c q₀ • w := by
      rw [hPq, openFiniteIndexHilbertAction_transport, hx]
    have h2 : P (T (q₀.out⁻¹ * q.out) x) q₀ = c q • w := by
      rw [hPT, openFiniteIndexHilbertAction_transport, hPq, hx]
    exact smul_left_injective ℂ hw (h2.symm.trans h1)
  have hPc (x : E) : P x = c q₀ • x := by
    ext q
    rw [hPq, hceq]
    rfl
  by_cases h0 : c q₀ = 0
  · refine .inl ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have h1 : P x = x := V.starProjection_eq_self_iff.mpr hx
    rw [← h1, hPc, h0, zero_smul]
  · refine .inr ((Submodule.eq_top_iff').mpr fun x ↦ ?_)
    have h1 : c q₀ • x ∈ V := by
      rw [← hPc]
      exact V.starProjection_apply_mem x
    exact (Submodule.smul_mem_iff V h0).mp h1

end Irreducible

section Continuity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Let J be [a linear isometry between the spaces of two unitary representations ρ and ρ'](hyp:J)
such that [the operators of the group elements in Q differ, through J, by at most δ](hyp:hQ). [If f
vanishes outside Q](hyp:hfQ) and [an element a of the group C*-algebra is within ε of
f](hyp:ha), [then the operators of a differ, through J, by at most 2ε + ‖f‖δ](goal). -/
theorem norm_integratedForm_sub_le (ρ ρ' : GroupUnitaryRepresentation G) (J : ρ.H →ₗᵢ[ℂ] ρ'.H)
    {Q : Set G} {δ ε : ℝ} (hQ : ∀ g ∈ Q, ∀ v, ‖J (ρ.op g v) - ρ'.op g (J v)‖ ≤ δ * ‖v‖)
    {f : HaarL1 G} (hfQ : ∀ᵐ x ∂(haar : Measure G), x ∉ Q → f x = 0) {a : FullGroupCStarAlgebra G}
    (ha : ‖a - CoefficientApproximation.canonical G f‖ ≤ ε) (v : ρ.H) :
    ‖J (integratedForm G ρ a v) - integratedForm G ρ' a (J v)‖ ≤ (2 * ε + ‖f‖ * δ) * ‖v‖ := by
  let b := CoefficientApproximation.canonical G f
  have h0 (σ : GroupUnitaryRepresentation G) (w : σ.H) :
      integratedForm G σ b w = ∫ x, f x • σ.op x w ∂haar :=
    DFunLike.congr_fun (integratedForm_canonical G σ f) w
  have hbound (σ : GroupUnitaryRepresentation G) (w : σ.H) :
      ‖integratedForm G σ (a - b) w‖ ≤ ε * ‖w‖ := by
    refine ((integratedForm G σ (a - b)).le_opNorm w).trans ?_
    gcongr
    exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans ha
  have h1 : ‖J (integratedForm G ρ b v) - integratedForm G ρ' b (J v)‖ ≤ ‖f‖ * δ * ‖v‖ := by
    have h2 := ρ.isContractiveRepresentation.integrable_smul (L1.integrable_coeFn f) v
    have h3 := ρ'.isContractiveRepresentation.integrable_smul (L1.integrable_coeFn f) (J v)
    have h4 : J (integratedForm G ρ b v) = ∫ x, J (f x • ρ.op x v) ∂haar := by
      rw [h0]
      exact (J.toContinuousLinearMap.integral_comp_comm h2).symm
    have h5 : Integrable (fun x ↦ J (f x • ρ.op x v)) (haar : Measure G) :=
      J.toContinuousLinearMap.integrable_comp h2
    rw [h4, h0, ← integral_sub h5 h3]
    calc _ ≤ ∫ x, ‖f x‖ * (δ * ‖v‖) ∂haar := by
          refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _) ?_
          filter_upwards [hfQ] with x hx
          rw [map_smul, ← smul_sub, norm_smul]
          by_cases hxQ : x ∈ Q
          · exact mul_le_mul_of_nonneg_left (hQ x hxQ v) (norm_nonneg _)
          · rw [hx hxQ, norm_zero, zero_mul, zero_mul]
      _ = ‖f‖ * δ * ‖v‖ := by rw [integral_mul_const, ← L1.norm_eq_integral_norm, mul_assoc]
  have h5 : J (integratedForm G ρ a v) - integratedForm G ρ' a (J v) =
      J (integratedForm G ρ (a - b) v) +
        (J (integratedForm G ρ b v) - integratedForm G ρ' b (J v)) -
          integratedForm G ρ' (a - b) (J v) := by
    rw [map_sub, map_sub, sub_apply, sub_apply, map_sub]
    abel
  rw [h5]
  have h6 := hbound ρ v
  have h7 := hbound ρ' (J v)
  rw [J.norm_map] at h7
  calc _ ≤ ‖J (integratedForm G ρ (a - b) v)‖ + ‖f‖ * δ * ‖v‖ + ε * ‖v‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right h1 _)) h7)
    _ ≤ ε * ‖v‖ + ‖f‖ * δ * ‖v‖ + ε * ‖v‖ := by
        rw [J.norm_map]
        gcongr
    _ = (2 * ε + ‖f‖ * δ) * ‖v‖ := by ring

variable (N : Subgroup G) [N.FiniteIndex] (hOpen : IsOpen (N : Set G))
  (σ : GroupUnitaryRepresentation N) [FiniteDimensional ℂ σ.H]

instance (χ : PontryaginDual N) : FiniteDimensional ℂ (twistUnitary σ χ).H :=
  inferInstanceAs (FiniteDimensional ℂ σ.H)

/-- [The identity between the spaces of the representations induced from σ and from its twist by a
character](goal). -/
noncomputable def inducedTwistEquiv (χ : PontryaginDual N) :
    (openFiniteIndexHilbertInduction N hOpen σ).H ≃ₗᵢ[ℂ]
      (openFiniteIndexHilbertInduction N hOpen (twistUnitary σ χ)).H :=
  LinearIsometryEquiv.refl ℂ (openFiniteIndexHilbertSpace N σ)

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- [If the values of the character χ at the coefficients of a group element g differ from 1 by at
most δ](hyp:h), [then the operators of g in the representations induced from σ and from σ ⊗ χ differ
by at most δ](goal). -/
lemma norm_inducedTwist_op_sub_le (χ : PontryaginDual N) {δ : ℝ} (hδ : 0 ≤ δ) (g : G)
    (h : ∀ q : openInductionRightCosets N,
      ‖(χ (openInductionCoefficient N (q.out * g)) : ℂ) - 1‖ ≤ δ)
    (w : (openFiniteIndexHilbertInduction N hOpen σ).H) :
    ‖inducedTwistEquiv N hOpen σ χ ((openFiniteIndexHilbertInduction N hOpen σ).op g w) -
      (openFiniteIndexHilbertInduction N hOpen (twistUnitary σ χ)).op g
        (inducedTwistEquiv N hOpen σ χ w)‖ ≤ δ * ‖w‖ := by
  let w' : openFiniteIndexHilbertSpace N σ := w
  let u : openFiniteIndexHilbertSpace N σ := openFiniteIndexHilbertAction N hOpen σ g w'
  let u' : openFiniteIndexHilbertSpace N σ :=
    openFiniteIndexHilbertAction N hOpen (twistUnitary σ χ) g w'
  have hu : ‖u‖ = ‖w‖ := (openFiniteIndexHilbertInduction N hOpen σ).norm_op g w
  have hu' (q : openInductionRightCosets N) :
      u' q = (χ (openInductionCoefficient N (q.out * g)) : ℂ) • u q := by
    change openFiniteIndexHilbertAction N hOpen (twistUnitary σ χ) g w' q =
      (χ (openInductionCoefficient N (q.out * g)) : ℂ) •
        openFiniteIndexHilbertAction N hOpen σ g w' q
    rw [openFiniteIndexHilbertAction_apply, openFiniteIndexHilbertAction_apply]
    rfl
  rw [← hu]
  change ‖u - u'‖ ≤ δ * ‖u‖
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← mul_pow]
  gcongr
  rw [PiLp.sub_apply, hu']
  have h1 : u q - (χ (openInductionCoefficient N (q.out * g)) : ℂ) • u q =
      -(((χ (openInductionCoefficient N (q.out * g)) : ℂ) - 1) • u q) := by
    rw [sub_smul, one_smul, neg_sub]
  rw [h1, norm_neg, norm_smul]
  gcongr
  exact h q

/-- [Every element a of the group C*-algebra acts in the representations induced from the twists
σ ⊗ χ by operators that converge in norm to its operator in the representation induced from σ, as χ
converges to the trivial character](goal). -/
theorem eventually_norm_inducedTwist_sub_le (a : FullGroupCStarAlgebra G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ χ in 𝓝 (1 : PontryaginDual N), ∀ v,
      ‖inducedTwistEquiv N hOpen σ χ
          (integratedForm G (openFiniteIndexHilbertInduction N hOpen σ) a v) -
        integratedForm G (openFiniteIndexHilbertInduction N hOpen (twistUnitary σ χ)) a
          (inducedTwistEquiv N hOpen σ χ v)‖ ≤ ε * ‖v‖ := by
  classical
  obtain ⟨f, Q, hQ, hfQ, hf⟩ :=
    CoefficientApproximation.exists_hasCompactSupport_canonical a (δ := ε / 4) (by positivity)
  have hclosed : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen N hOpen
  let C : Set N := Subtype.val ⁻¹' ⋃ q : openInductionRightCosets N,
    ⋃ q' : openInductionRightCosets N, (fun g ↦ q.out * g * q'.out⁻¹) '' Q
  have hC : IsCompact C := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_iUnion fun q ↦ isCompact_iUnion fun q' ↦ hQ.image (by fun_prop))
  let δ : ℝ := ε / (2 * (‖f‖ + 1))
  have hδ : 0 < δ := by positivity
  have hnhds : ∀ᶠ χ in 𝓝 (1 : PontryaginDual N), ∀ x ∈ C, ‖(χ x : ℂ) - 1‖ ≤ δ := by
    have h1 : Continuous fun χ : PontryaginDual N ↦ (χ : C(N, Circle)) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap N Circle).continuous
    have h2 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (h1.tendsto 1) C hC)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h2 δ hδ] with χ hχ x hx
    have h3 := (hχ x hx).le
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at h3
    simpa using h3
  filter_upwards [hnhds] with χ hχ v
  refine (norm_integratedForm_sub_le _ _ (inducedTwistEquiv N hOpen σ χ).toLinearIsometry
    (Q := Q) (δ := δ) (fun g hg w ↦ ?_) hfQ hf v).trans ?_
  · refine norm_inducedTwist_op_sub_le N hOpen σ χ hδ.le g (fun q ↦ hχ _ ?_) w
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨Quotient.mk _ (q.out * g), g, hg, rfl⟩⟩
  · gcongr
    have h2 : ‖f‖ * δ ≤ ε / 2 := by
      simp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg f]
    linarith

end Continuity

end Papers.PedersenFellMooreRanks
