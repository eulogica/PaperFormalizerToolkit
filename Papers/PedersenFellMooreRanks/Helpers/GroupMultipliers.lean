module

public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation
public import Papers.PedersenFellMooreRanks.Helpers.StarHomFamily

/-!
# Operators that multiply the group C*-algebra into itself

Let G be a locally compact group. The operators σ(g), for g in G, and σ(a), for a in the group
C*-algebra A, are defined in every unitary representation σ of G. We call a family of operators
(m_σ), one in every representation, a multiplier when for every a in A the operators m_σσ(a) are the
operators σ(b) of an element b of A. The families given by the elements of G and by those of A are
multipliers, and multipliers are closed under sums, products and scalar multiples. So an inequality
between norms of vectors m_σσ(a)v passes from a family of representations to every representation
whose kernel on A contains the joint kernel of the family.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Set Filter Topology CoefficientApproximation
open MeasureTheory.Measure (haar)
open scoped Pointwise

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

section Unitary

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [The operators of a unitary representation](hyp:σ) [preserve norms](goal). -/
lemma norm_op_apply (σ : GroupUnitaryRepresentation G) (g : G) (v : σ.H) : ‖σ.op g v‖ = ‖v‖ := by
  have h1 : ‖σ.op g v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h2 := congrArg (fun T : σ.H →L[ℂ] σ.H ↦ inner ℂ v (T v)) (σ.isUnitary g).1
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [The operator of a product in a unitary representation](hyp:σ) [is the product of the
operators](goal). -/
lemma op_mul_apply (σ : GroupUnitaryRepresentation G) (g h : G) (v : σ.H) :
    σ.op (g * h) v = σ.op g (σ.op h v) := by
  rw [σ.map_mul, mul_apply_eq_comp]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [In a unitary representation](hyp:σ), [σ(g)σ(g⁻¹)v = v](goal). -/
lemma op_op_inv_apply (σ : GroupUnitaryRepresentation G) (g : G) (v : σ.H) :
    σ.op g (σ.op g⁻¹ v) = v := by
  rw [← op_mul_apply, mul_inv_cancel, σ.map_one, one_apply_eq_self]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [In a unitary representation](hyp:σ), [σ(g⁻¹)σ(g)v = v](goal). -/
lemma op_inv_op_apply (σ : GroupUnitaryRepresentation G) (g : G) (v : σ.H) :
    σ.op g⁻¹ (σ.op g v) = v := by
  rw [← op_mul_apply, inv_mul_cancel, σ.map_one, one_apply_eq_self]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [In a unitary representation](hyp:σ), [⟨σ(g)v, w⟩ = ⟨v, σ(g⁻¹)w⟩](goal). -/
lemma inner_op_left (σ : GroupUnitaryRepresentation G) (g : G) (v w : σ.H) :
    inner ℂ (σ.op g v) w = inner ℂ v (σ.op g⁻¹ w) := by
  have h1 : inner ℂ (σ.op g v) (σ.op g (σ.op g⁻¹ w)) = inner ℂ v (σ.op g⁻¹ w) := by
    have h2 := congrArg (fun T : σ.H →L[ℂ] σ.H ↦ inner ℂ v (T (σ.op g⁻¹ w))) (σ.isUnitary g).1
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self] using h2
  rwa [op_op_inv_apply] at h1

end Unitary

variable [MeasurableSpace G] [BorelSpace G]

/-- [A family m of operators, one in every unitary representation σ of G](hyp:m), is a
[multiplier](goal) when for every element a of the group C*-algebra there is an element b with σ(b)
= m_σσ(a) for all σ. -/
def IsGroupMultiplier (m : ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H) : Prop :=
  ∀ a : FullGroupCStarAlgebra G, ∃ b : FullGroupCStarAlgebra G, ∀ σ (v : σ.H),
    integratedForm G σ b v = m σ (integratedForm G σ a v)

/-- [Every element of the group C*-algebra is a norm limit of images of integrable
functions](goal). -/
lemma exists_norm_sub_canonical_lt (a : FullGroupCStarAlgebra G) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : HaarL1 G, ‖a - canonical G f‖ < ε := by
  obtain ⟨f, hf⟩ := (fullGroupCStarL1_denseRange G).exists_dist_lt a hε
  exact ⟨f, by rw [← dist_eq_norm]; exact hf⟩

/-- [The integrated form of a representation does not increase norms](goal). -/
lemma norm_integratedForm_apply_le (σ : GroupUnitaryRepresentation G)
    (a : FullGroupCStarAlgebra G) (v : σ.H) : ‖integratedForm G σ a v‖ ≤ ‖a‖ * ‖v‖ :=
  ((integratedForm G σ a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ a) (norm_nonneg v))

namespace IsGroupMultiplier

variable {m m' : ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H}

/-- [Every element of the group C*-algebra](hyp:a) [defines a multiplier](goal). -/
lemma of_algebra (a : FullGroupCStarAlgebra G) :
    IsGroupMultiplier fun σ : GroupUnitaryRepresentation G ↦ integratedForm G σ a :=
  fun b ↦ ⟨a * b, fun σ v ↦ by rw [map_mul, mul_apply_eq_comp]⟩

/-- [Every element of the group](hyp:g) [defines a multiplier](goal). -/
lemma of_group (g : G) :
    IsGroupMultiplier fun σ : GroupUnitaryRepresentation G ↦ σ.op g := by
  intro a
  choose f hf using fun n : ℕ ↦ exists_norm_sub_canonical_lt a
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  let b (n : ℕ) : FullGroupCStarAlgebra G :=
    canonical G (HaarConvolution.leftTranslation haar g (f n))
  have hb (n) (σ : GroupUnitaryRepresentation G) (v : σ.H) :
      integratedForm G σ (b n) v = σ.op g (integratedForm G σ (canonical G (f n)) v) :=
    integratedForm_canonical_translate σ g (f n) v
  have hlim0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hf' : Tendsto (fun n ↦ canonical G (f n)) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
    rw [norm_sub_rev]
    exact (hf n).le
  have h1 (n k : ℕ) : ‖b n - b k‖ ≤ ‖canonical G (f n) - canonical G (f k)‖ := by
    refine norm_le_of_forall_irreducible G (norm_nonneg _) fun π ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [map_sub, sub_apply, hb, hb, ← map_sub, norm_op_apply, ← sub_apply, ← map_sub]
    exact norm_integratedForm_apply_le _ _ _
  have h2 : CauchySeq b := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf'.cauchySeq ε hε
    refine ⟨N, fun n hn k hk ↦ lt_of_le_of_lt ?_ (hN n hn k hk)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact h1 n k
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨c, fun σ v ↦ ?_⟩
  have h3 := ((continuous_starHom_apply (integratedForm G σ) v).tendsto c).comp hc
  have h4 := (((σ.op g).continuous.comp
    (continuous_starHom_apply (integratedForm G σ) v)).tendsto a).comp hf'
  exact tendsto_nhds_unique h3 (h4.congr fun n ↦ (hb n σ v).symm)

/-- [The zero operators form a multiplier](goal). -/
lemma zero : IsGroupMultiplier fun σ : GroupUnitaryRepresentation G ↦ (0 : σ.H →L[ℂ] σ.H) :=
  fun _ ↦ ⟨0, fun σ v ↦ by rw [map_zero, zero_apply, zero_apply]⟩

/-- [The identity operators form a multiplier](goal). -/
lemma one : IsGroupMultiplier fun σ : GroupUnitaryRepresentation G ↦ (1 : σ.H →L[ℂ] σ.H) :=
  fun a ↦ ⟨a, fun _ _ ↦ (one_apply_eq_self _).symm⟩

/-- [A sum of two multipliers](hyp:h,h') [is a multiplier](goal). -/
lemma add (h : IsGroupMultiplier m) (h' : IsGroupMultiplier m') :
    IsGroupMultiplier fun σ ↦ m σ + m' σ := fun a ↦ by
  obtain ⟨b, hb⟩ := h a
  obtain ⟨b', hb'⟩ := h' a
  exact ⟨b + b', fun σ v ↦ by
    rw [map_add, add_apply, hb, hb']
    exact (add_apply (m σ) (m' σ) _).symm⟩

/-- [A scalar multiple of a multiplier](hyp:h) [is a multiplier](goal). -/
lemma smul (h : IsGroupMultiplier m) (c : ℂ) : IsGroupMultiplier fun σ ↦ c • m σ := fun a ↦ by
  obtain ⟨b, hb⟩ := h a
  exact ⟨c • b, fun σ v ↦ by
    rw [map_smul, smul_apply, hb]
    exact (smul_apply (m σ) c _).symm⟩

/-- [A difference of two multipliers](hyp:h,h') [is a multiplier](goal). -/
lemma sub (h : IsGroupMultiplier m) (h' : IsGroupMultiplier m') :
    IsGroupMultiplier fun σ ↦ m σ - m' σ := fun a ↦ by
  obtain ⟨b, hb⟩ := h a
  obtain ⟨b', hb'⟩ := h' a
  exact ⟨b - b', fun σ v ↦ by
    rw [map_sub, sub_apply, hb, hb']
    exact (sub_apply (m σ) (m' σ) _).symm⟩

/-- [A product of two multipliers](hyp:h,h') [is a multiplier](goal). -/
lemma mul (h : IsGroupMultiplier m) (h' : IsGroupMultiplier m') :
    IsGroupMultiplier fun σ ↦ m σ * m' σ := fun a ↦ by
  obtain ⟨b', hb'⟩ := h' a
  obtain ⟨b, hb⟩ := h b'
  exact ⟨b, fun σ v ↦ by rw [hb, hb', mul_apply_eq_comp]⟩

/-- [A finite sum of multipliers](hyp:h) [is a multiplier](goal). -/
lemma sum {ι : Type*} (s : Finset ι)
    {m : ι → ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H}
    (h : ∀ i, IsGroupMultiplier (m i)) : IsGroupMultiplier fun σ ↦ ∑ i ∈ s, m i σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end IsGroupMultiplier

/-- [For an element a of the group C*-algebra](hyp:a) and [ε > 0](hyp:hε), [every group element g
near 1 moves the vectors σ(a)v by at most ε‖v‖, in all unitary representations σ](goal). -/
lemma eventually_norm_op_sub_le (a : FullGroupCStarAlgebra G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ (σ : GroupUnitaryRepresentation G) (v : σ.H),
      ‖σ.op g (integratedForm G σ a v) - integratedForm G σ a v‖ ≤ ε * ‖v‖ := by
  obtain ⟨f, hf⟩ := exists_norm_sub_canonical_lt a (show 0 < ε / 3 by positivity)
  let c (g : G) : FullGroupCStarAlgebra G :=
    canonical G (HaarConvolution.leftTranslation haar g f)
  have hc : Continuous c := (continuous_canonical G).comp
    (HaarConvolution.isContractiveRepresentation_leftTranslation.continuous f)
  have hc1 : c 1 = canonical G f := by
    simp only [c, HaarConvolution.isContractiveRepresentation_leftTranslation.map_one,
      one_apply_eq_self]
  have h1 := (Metric.tendsto_nhds.mp (hc.tendsto 1)) (ε / 3) (by positivity)
  filter_upwards [h1] with g hg σ v
  rw [dist_eq_norm, hc1] at hg
  have h2 : ‖σ.op g (integratedForm G σ (canonical G f) v) -
      integratedForm G σ (canonical G f) v‖ ≤ ε / 3 * ‖v‖ := by
    rw [← integratedForm_canonical_translate σ g f v, ← sub_apply, ← map_sub]
    exact (norm_integratedForm_apply_le _ _ _).trans
      (mul_le_mul_of_nonneg_right hg.le (norm_nonneg v))
  have h3 : ‖integratedForm G σ a v - integratedForm G σ (canonical G f) v‖ ≤ ε / 3 * ‖v‖ := by
    rw [← sub_apply, ← map_sub]
    exact (norm_integratedForm_apply_le _ _ _).trans
      (mul_le_mul_of_nonneg_right hf.le (norm_nonneg v))
  have h4 : σ.op g (integratedForm G σ a v) - integratedForm G σ a v =
      σ.op g (integratedForm G σ a v - integratedForm G σ (canonical G f) v) +
      (σ.op g (integratedForm G σ (canonical G f) v) - integratedForm G σ (canonical G f) v) -
      (integratedForm G σ a v - integratedForm G σ (canonical G f) v) := by
    rw [map_sub]
    abel
  rw [h4]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_op_apply]
  linarith

/-- [For an element a of the group C*-algebra](hyp:a), [a compact set Q](hyp:hQ) and [ε >
0](hyp:hε), [there are finitely many group elements such that each element of Q acts on the vectors
σ(a)v like one of them up to an error ε‖v‖, in all unitary representations σ](goal). -/
lemma exists_finset_norm_op_sub_le (a : FullGroupCStarAlgebra G) {Q : Set G} (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ t : Finset G, ∀ q ∈ Q, ∃ g ∈ t,
      ∀ (σ : GroupUnitaryRepresentation G) (v : σ.H),
        ‖σ.op q (integratedForm G σ a v) - σ.op g (integratedForm G σ a v)‖ ≤ ε * ‖v‖ := by
  let V : Set G := {g | ∀ (σ : GroupUnitaryRepresentation G) (v : σ.H),
    ‖σ.op g (integratedForm G σ a v) - integratedForm G σ a v‖ ≤ ε * ‖v‖}
  have hV : V ∈ 𝓝 (1 : G) := eventually_norm_op_sub_le a hε
  obtain ⟨t, -, ht⟩ := hQ.elim_nhds_subcover (fun x ↦ x • V) fun x _ ↦ by
    simpa using smul_mem_nhds_smul x hV
  refine ⟨t, fun q hq ↦ ?_⟩
  obtain ⟨g, hg, v, hv, rfl⟩ := mem_iUnion₂.mp (ht hq)
  refine ⟨g, hg, fun σ w ↦ ?_⟩
  change ‖σ.op (g * v) _ - _‖ ≤ _
  rw [op_mul_apply, ← map_sub, norm_op_apply]
  exact hv σ w

end Papers.PedersenFellMooreRanks
