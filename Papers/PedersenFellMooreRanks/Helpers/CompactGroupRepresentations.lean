module
public import Papers.PedersenFellMooreRanks.Helpers.SchurLemma

/-!
# Unitary representations of compact groups

Averaging rank-one operators over a compact group shows that its irreducible unitary
representations are finite-dimensional, that matrix coefficients of inequivalent irreducible
representations are orthogonal, and that the unitary dual is discrete. The group is any compact
Hausdorff topological group; no countability is assumed.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace CompactAverage

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- For [two unitary representations of a compact group](hyp:π,σ) and [vectors v and w in their
spaces](hyp:v,w), the [average](goal) is the integral over the group of the rank-one operators
ξ ↦ ⟨σ(x)w, ξ⟩ π(x)v. -/
noncomputable def average (π σ : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (v : π.H) (w : σ.H) : σ.H →L[ℂ] π.H :=
  ∫ x, rankOne ℂ (π.op x v) (σ.op x w) ∂Measure.haar

variable (π σ : StronglyContinuousUnitaryRepresentation.{u, v} G) (v : π.H) (w : σ.H)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- [The rank-one operators being averaged depend continuously on the group element](goal). -/
lemma continuous_integrand : Continuous fun x ↦ rankOne ℂ (π.op x v) (σ.op x w) :=
  ((ContinuousLinearMap.smulRightL ℂ σ.H π.H).continuous.comp
    ((innerSL ℂ).continuous.comp (σ.stronglyContinuous w))).clm_apply (π.stronglyContinuous v)

/-- [The rank-one operators being averaged are integrable](goal). -/
lemma integrable_integrand :
    Integrable (fun x ↦ rankOne ℂ (π.op x v) (σ.op x w)) (Measure.haar : Measure G) := by
  have h := (continuous_integrand π σ v w).integrable_of_hasCompactSupport
    (μ := (Measure.haar : Measure G)) (HasCompactSupport.of_compactSpace _)
  exact h

/-- [The average applied to a vector is the average of the values](goal). -/
lemma average_apply (ξ : σ.H) :
    average π σ v w ξ = ∫ x, ⟪σ.op x w, ξ⟫_ℂ • π.op x v ∂Measure.haar := by
  rw [average, ContinuousLinearMap.integral_apply (integrable_integrand π σ v w)]
  rfl

/-- [The average intertwines the two representations](goal). -/
lemma average_op (y : G) (ξ : σ.H) :
    average π σ v w (σ.op y ξ) = π.op y (average π σ v w ξ) := by
  have h1 : Integrable (fun x ↦ ⟪σ.op x w, ξ⟫_ℂ • π.op x v) (Measure.haar : Measure G) :=
    (integrable_integrand π σ v w).apply_continuousLinearMap ξ
  rw [average_apply, average_apply, ← (π.op y).integral_comp_comm h1,
    ← integral_mul_left_eq_self _ y]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ⟪σ.op (y * x) w, σ.op y ξ⟫_ℂ • π.op (y * x) v = π.op y (⟪σ.op x w, ξ⟫_ℂ • π.op x v)
  rw [σ.map_mul, π.map_mul, mul_apply_eq_comp, mul_apply_eq_comp, σ.inner_op_op, map_smul]

/-- [Matrix coefficients of the average are integrals of products of matrix
coefficients](goal). -/
lemma inner_average (ξ : π.H) (η : σ.H) :
    ⟪ξ, average π σ v w η⟫_ℂ =
      ∫ x, ⟪σ.op x w, η⟫_ℂ * ⟪ξ, π.op x v⟫_ℂ ∂Measure.haar := by
  have h1 : Integrable (fun x ↦ ⟪σ.op x w, η⟫_ℂ • π.op x v) (Measure.haar : Measure G) :=
    (integrable_integrand π σ v w).apply_continuousLinearMap η
  rw [average_apply, ← integral_inner h1]
  exact integral_congr_ae (.of_forall fun x ↦ inner_smul_right _ _ _)

/-- [The average of the rank-one projections onto the orbit of a vector v, compared at a vector ξ,
is the integral of |⟨ξ, π(x)v⟩|²](goal). -/
lemma inner_average_self (ξ : π.H) :
    ⟪ξ, average π π v v ξ⟫_ℂ = ((∫ x, ‖⟪ξ, π.op x v⟫_ℂ‖ ^ 2 ∂Measure.haar : ℝ) : ℂ) := by
  rw [inner_average, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ⟪π.op x v, ξ⟫_ℂ * ⟪ξ, π.op x v⟫_ℂ = ((‖⟪ξ, π.op x v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
  rw [← inner_conj_symm (π.op x v) ξ, RCLike.conj_mul]
  norm_cast

/-- [For a nonzero vector v](hyp:hv), [the integral of |⟨v, π(x)v⟩|² is positive](goal). -/
lemma integral_norm_inner_sq_pos {v : π.H} (hv : v ≠ 0) :
    0 < ∫ x, ‖⟪v, π.op x v⟫_ℂ‖ ^ 2 ∂(Measure.haar : Measure G) := by
  have h1 : Continuous fun x ↦ ‖⟪v, π.op x v⟫_ℂ‖ ^ 2 :=
    ((continuous_const.inner (π.stronglyContinuous v)).norm).pow 2
  refine h1.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x ↦ by positivity) (x := 1) ?_
  rw [π.map_one]
  change ‖⟪v, v⟫_ℂ‖ ^ 2 ≠ 0
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inner_self_ne_zero.mpr hv))

/-- [Every irreducible unitary representation of a compact group](hyp:hπ) [is
finite-dimensional](goal). -/
theorem finiteDimensional {π : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hπ : π.IsIrreducible) : FiniteDimensional ℂ π.H := by
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.H)
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (average π π v v) (average_op π π v v)
  let I (ξ : π.H) : ℝ := ∫ x, ‖⟪ξ, π.op x v⟫_ℂ‖ ^ 2 ∂(Measure.haar : Measure G)
  have hI (ξ : π.H) : (I ξ : ℂ) = c * ‖ξ‖ ^ 2 := by
    rw [← inner_average_self, hc, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rfl
  let d : ℝ := I v / ‖v‖ ^ 2
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hd : 0 < d := div_pos (integral_norm_inner_sq_pos π hv) hv2
  have hcd : c = d := by
    have h1 : (‖v‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hv2.ne'
    simp only [d, Complex.ofReal_div, Complex.ofReal_pow]
    rw [eq_div_iff h1, hI]
  have hI2 (ξ : π.H) : I ξ = d * ‖ξ‖ ^ 2 := by
    have h1 := hI ξ
    rw [hcd] at h1
    exact_mod_cast h1
  have hint (ξ : π.H) : Integrable (fun x ↦ ‖⟪ξ, π.op x v⟫_ℂ‖ ^ 2) (Measure.haar : Measure G) :=
    (((continuous_const.inner (π.stronglyContinuous v)).norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let M : ℝ := (Measure.haar : Measure G).real Set.univ * ‖v‖ ^ 2
  have hbound (n : ℕ) (e : Fin n → π.H) (he : Orthonormal ℂ e) : n * d ≤ M := by
    calc (n : ℝ) * d = ∑ i, I (e i) := by simp [hI2, he.1]
      _ = ∫ x, ∑ i, ‖⟪e i, π.op x v⟫_ℂ‖ ^ 2 ∂(Measure.haar : Measure G) :=
        (integral_finsetSum _ fun i _ ↦ hint (e i)).symm
      _ ≤ ∫ _, ‖v‖ ^ 2 ∂(Measure.haar : Measure G) := by
        refine integral_mono (integrable_finsetSum _ fun i _ ↦ hint (e i))
          (integrable_const _) fun x ↦ ?_
        rw [← π.norm_op x v]
        exact he.sum_inner_products_le _
      _ = M := by rw [integral_const, smul_eq_mul]
  by_contra hfin
  obtain ⟨n, hn⟩ := exists_nat_gt (M / d)
  have hrank : (n : Cardinal) ≤ Module.rank ℂ π.H :=
    (Cardinal.natCast_lt_aleph0.le).trans (not_lt.mp fun h ↦ hfin (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hrank
  have h1 := hbound n _ (InnerProductSpace.gramSchmidtNormed_orthonormal hf)
  rw [div_lt_iff₀ hd] at hn
  exact absurd h1 (not_le.mpr hn)

/-- [Matrix coefficients of inequivalent irreducible unitary representations of a compact group are
orthogonal](goal), stated through [the inequivalence](hyp:hne) [of two irreducible
representations](hyp:hπ,hσ). -/
theorem average_eq_zero {π σ : StronglyContinuousUnitaryRepresentation.{u, v} G}
    (hπ : π.IsIrreducible) (hσ : σ.IsIrreducible)
    (hne : ¬ GroupRepresentationUnitaryEquivalent G σ π) (v : π.H) (w : σ.H) :
    average π σ v w = 0 := by
  by_contra h
  exact hne (hσ.unitaryEquivalent hπ _ (average_op π σ v w) h)

/-- For [a unitary representation π](hyp:π) and [a vector v](hyp:v), the [coefficient
element](goal) of the Haar L¹ space is the function x ↦ ⟨π(x)v, v⟩. -/
noncomputable def coefficientL1 : HaarL1 G :=
  ((Continuous.inner (π.stronglyContinuous v) continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace fun x ↦ ⟪π.op x v, v⟫_ℂ)).toL1 _

/-- [The integrated form at the coefficient element of π is the value at v of an averaged
operator](goal). -/
lemma integratedForm_coefficientL1 [T2Space G] :
    σ.isContractiveRepresentation.integratedForm Measure.haar (coefficientL1 π v) w =
      average σ π w v v := by
  rw [HaarConvolution.IsContractiveRepresentation.integratedForm_apply, average_apply]
  refine integral_congr_ae ?_
  filter_upwards [Integrable.coeFn_toL1 ((Continuous.inner (π.stronglyContinuous v)
    continuous_const).integrable_of_hasCompactSupport (μ := (Measure.haar : Measure G))
    (HasCompactSupport.of_compactSpace fun x ↦ ⟪π.op x v, v⟫_ℂ))] with x hx
  rw [coefficientL1, hx]

end CompactAverage

open CompactAverage in
/-- [The unitary dual of a compact group is discrete](goal): the coefficient of an irreducible
representation π at a unit vector is annihilated by every irreducible representation that is not
equivalent to π, and not by π. -/
theorem compactGroup_discreteTopology_unitaryDual (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [CompactSpace G] :
    DiscreteTopology (UnitaryDual G) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  refine discreteTopology_iff_isOpen_singleton.mpr fun q ↦ ?_
  let π := Quotient.out q
  have := π.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.1.H)
  let a : GroupAlgebra G := fullGroupCStarCompletionMap G
    (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule (coefficientL1 π.1 v))
  have h1 (σ : GroupUnitaryRepresentation G) (w : σ.H) :
      (groupIntegratedRepresentation G σ).ρ a w = average σ π.1 w v v := by
    rw [← integratedForm_coefficientL1 π.1 σ v w]
    exact congrArg (fun A : σ.H →L[ℂ] σ.H ↦ A w) (integratedForm_canonical G σ _)
  have h2 : ({q} : Set (UnitaryDual G)) =
      {r | (groupIntegratedRepresentation G (Quotient.out r).1).ρ a ≠ 0} := by
    ext r
    rw [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl h
      have h3 : ⟪v, (groupIntegratedRepresentation G (Quotient.out r).1).ρ a v⟫_ℂ = 0 := by
        rw [h]
        exact inner_zero_right v
      rw [h1, inner_average_self] at h3
      exact (integral_norm_inner_sq_pos (Quotient.out r).1 hv).ne' (by exact_mod_cast h3)
    · intro h
      by_contra hne
      refine h (ContinuousLinearMap.ext fun w ↦ ?_)
      have h3 : ¬ GroupRepresentationUnitaryEquivalent G π.1 (Quotient.out r).1 := fun h4 ↦ by
        refine hne ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq r]
        exact (Quotient.sound (s := irreducibleGroupRepresentationSetoid G) h4).symm
      exact (h1 _ w).trans (congrArg (fun A : π.1.H →L[ℂ] (Quotient.out r).1.H ↦ A v)
        (average_eq_zero (Quotient.out r).2 π.2 h3 w v))
  rw [h2]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

end Papers.PedersenFellMooreRanks
