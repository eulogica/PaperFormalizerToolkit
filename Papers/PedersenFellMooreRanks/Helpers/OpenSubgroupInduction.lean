module
public import Papers.PedersenFellMooreRanks.Helpers.SchurLemma
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Induction of unitary representations from an open subgroup

For an open subgroup B of a topological group G and a strongly continuous unitary representation σ
of B, the induced representation of G acts on the square-summable families indexed by G/B with
values in the space of σ. The restriction of the induced representation to B contains σ, by
evaluation at the trivial coset. The index of B is arbitrary.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Filter Set Topology
open scoped InnerProductSpace ENNReal lp

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- [Contractions of a normed space, multiplicative on a topological group](hyp:h1,hmul,hle),
[whose orbit maps are continuous at the unit on a set with dense span](hyp:hD,hc), [form a strongly
continuous representation](goal). -/
theorem isContractiveRepresentation_of_dense [IsTopologicalGroup G] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : G → E →L[ℂ] E} (h1 : ρ 1 = 1)
    (hmul : ∀ x y, ρ (x * y) = ρ x * ρ y) (hle : ∀ x ξ, ‖ρ x ξ‖ ≤ ‖ξ‖) {D : Set E}
    (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (hc : ∀ ξ ∈ D, Tendsto (fun x ↦ ρ x ξ) (𝓝 1) (𝓝 ξ)) :
    HaarConvolution.IsContractiveRepresentation ρ := by
  have h2 (ξ : E) (hξ : ξ ∈ Submodule.span ℂ D) : Tendsto (fun x ↦ ρ x ξ) (𝓝 1) (𝓝 ξ) := by
    induction hξ using Submodule.span_induction with
    | mem ξ h => exact hc ξ h
    | zero => simp
    | add ξ η _ _ h3 h4 => simpa only [map_add] using h3.add h4
    | smul c ξ _ h3 => simpa only [map_smul] using h3.const_smul c
  have h3 (ξ : E) : Tendsto (fun x ↦ ρ x ξ) (𝓝 1) (𝓝 ξ) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hξ : ξ ∈ closure (Submodule.span ℂ D : Set E) := by
      rw [← Submodule.topologicalClosure_coe, hD]
      trivial
    obtain ⟨m, hm, hd⟩ := Metric.mem_closure_iff.mp hξ (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (h2 m hm) (ε / 3) (by positivity)] with x hx
    have h4 : dist (ρ x ξ) (ρ x m) ≤ dist ξ m := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hle x _
    have h5 := dist_triangle4 (ρ x ξ) (ρ x m) m ξ
    rw [dist_comm m ξ] at h5
    linarith
  refine ⟨h1, hmul, hle, fun ξ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  have h4 : Tendsto (fun y ↦ x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have h5 : Continuous fun y : G ↦ x⁻¹ * y := by fun_prop
    simpa using h5.tendsto x
  have h5 := ((ρ x).continuous.tendsto ξ).comp ((h3 ξ).comp h4)
  refine h5.congr fun y ↦ ?_
  change ρ x (ρ (x⁻¹ * y) ξ) = ρ y ξ
  rw [← mul_apply_eq_comp, ← hmul, mul_inv_cancel_left]

section Induction

variable (B : Subgroup G)

/-- For [a subgroup B](hyp:B), [a group element g](hyp:g) and [a coset x](hyp:x), the [coset
cocycle](goal) is the element s(x)⁻¹ g s(g⁻¹x) of B, where s chooses a representative of each
coset. -/
noncomputable def cosetCocycle (g : G) (x : G ⧸ B) : B :=
  ⟨x.out⁻¹ * (g * (g⁻¹ • x).out), by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out,
      smul_inv_smul]⟩

omit [TopologicalSpace G] in
/-- [The coset cocycle is multiplicative](goal). -/
lemma cosetCocycle_mul (g h : G) (x : G ⧸ B) :
    cosetCocycle B (g * h) x = cosetCocycle B g x * cosetCocycle B h (g⁻¹ • x) := by
  apply Subtype.ext
  have h1 : (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x := by rw [mul_inv_rev, mul_smul]
  simp only [cosetCocycle, Subgroup.coe_mul, h1]
  group

omit [TopologicalSpace G] in
/-- [The coset cocycle at the unit is trivial](goal). -/
lemma cosetCocycle_one (x : G ⧸ B) : cosetCocycle B 1 x = 1 := by
  apply Subtype.ext
  simp [cosetCocycle]

variable (σ : StronglyContinuousUnitaryRepresentation.{u, v} B)

/-- For [a unitary representation σ of a subgroup B](hyp:σ), the [space of the induced
representation](goal) consists of the square-summable families of vectors of σ indexed by the
cosets of B. -/
abbrev InducedSpace := lp (fun _ : G ⧸ B ↦ σ.H) 2

/-- [Twisting a square-summable family by the coset cocycle keeps it square-summable](goal). -/
lemma memℓp_induced (g : G) (f : InducedSpace B σ) :
    Memℓp (fun x : G ⧸ B ↦ σ.op (cosetCocycle B g x) (f (g⁻¹ • x))) 2 := by
  refine (memℓp_gen_iff (by norm_num)).mpr ?_
  have h1 := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp f)
  have h2 : (fun x : G ⧸ B ↦ ‖σ.op (cosetCocycle B g x) (f (g⁻¹ • x))‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal) ∘ fun x ↦ g⁻¹ • x := by
    funext x
    rw [σ.norm_op]
    rfl
  rw [h2]
  exact h1.comp_injective (MulAction.injective (g⁻¹ : G) (β := G ⧸ B))

/-- For [a unitary representation σ of a subgroup B](hyp:σ) and [a group element g](hyp:g), the
[operator of g in the induced representation](goal) sends f to x ↦ σ(c(g, x)) f(g⁻¹x), where c is
the coset cocycle. -/
noncomputable def inducedOperator (g : G) : InducedSpace B σ →L[ℂ] InducedSpace B σ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ σ.op (cosetCocycle B g x) (f (g⁻¹ • x)), memℓp_induced B σ g f⟩
      map_add' := fun f h ↦ by
        ext x
        exact map_add _ _ _
      map_smul' := fun c f ↦ by
        ext x
        exact map_smul _ _ _ } 1 fun f ↦ by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) (le_of_eq ?_)
    rw [lp.norm_rpow_eq_tsum (by norm_num) f]
    conv_rhs => rw [← (MulAction.toPerm (g⁻¹ : G)).tsum_eq]
    exact tsum_congr fun x ↦ by
      change ‖σ.op (cosetCocycle B g x) (f (g⁻¹ • x))‖ ^ _ = _
      rw [σ.norm_op]
      rfl

/-- [The operator of g in the induced representation sends f to x ↦ σ(c(g, x)) f(g⁻¹x)](goal). -/
lemma inducedOperator_apply (g : G) (f : InducedSpace B σ) (x : G ⧸ B) :
    inducedOperator B σ g f x = σ.op (cosetCocycle B g x) (f (g⁻¹ • x)) := rfl

/-- [The operator of g in the induced representation does not increase norms](goal). -/
lemma norm_inducedOperator_le (g : G) (f : InducedSpace B σ) : ‖inducedOperator B σ g f‖ ≤ ‖f‖ := by
  refine ((inducedOperator B σ g).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- [The operators of the induced representation are multiplicative](goal). -/
lemma inducedOperator_mul (g h : G) :
    inducedOperator B σ (g * h) = inducedOperator B σ g * inducedOperator B σ h := by
  ext f x
  rw [mul_apply_eq_comp, inducedOperator_apply, inducedOperator_apply, inducedOperator_apply,
    cosetCocycle_mul, σ.map_mul, mul_apply_eq_comp, mul_inv_rev, mul_smul]

/-- [The operator of the unit in the induced representation is the identity](goal). -/
lemma inducedOperator_one : inducedOperator B σ 1 = 1 := by
  ext f x
  rw [inducedOperator_apply, cosetCocycle_one, σ.map_one, inv_one, one_smul]
  rfl

open Classical in
/-- [When g fixes the coset x](hyp:hg), [the operator of g in the induced representation acts on the
families supported at x through σ](goal). -/
lemma inducedOperator_single {g : G} {x : G ⧸ B} (hg : g⁻¹ • x = x) (v : σ.H) :
    inducedOperator B σ g (lp.single 2 x v) = lp.single 2 x (σ.op (cosetCocycle B g x) v) := by
  ext y
  rw [inducedOperator_apply]
  by_cases h : y = x
  · subst h
    rw [hg, lp.single_apply_self, lp.single_apply_self]
  · have h1 : g⁻¹ • y ≠ x := fun h2 ↦ h (MulAction.injective g⁻¹ (h2.trans hg.symm))
    rw [lp.single_apply_ne _ _ _ h1, lp.single_apply_ne _ _ _ h, map_zero]

open Classical in
/-- [The induced representation of an open subgroup](hyp:hB) [is strongly continuous](goal). -/
theorem isContractiveRepresentation_induced [IsTopologicalGroup G] (hB : IsOpen (B : Set G)) :
    HaarConvolution.IsContractiveRepresentation (inducedOperator B σ) := by
  refine isContractiveRepresentation_of_dense (inducedOperator_one B σ) (inducedOperator_mul B σ)
    (norm_inducedOperator_le B σ) (D := {f | ∃ x v, f = lp.single 2 x v}) ?_ ?_
  · refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
    have h1 := lp.hasSum_single (p := 2) (by norm_num) f
    refine mem_closure_of_tendsto h1 (.of_forall fun s ↦ Submodule.sum_mem _ fun x _ ↦ ?_)
    exact Submodule.subset_span ⟨x, f x, rfl⟩
  · rintro _ ⟨x, v, rfl⟩
    have h1 : Continuous fun g : G ↦ x.out⁻¹ * g * x.out := by fun_prop
    have h2 : ∀ᶠ g in 𝓝 (1 : G), x.out⁻¹ * g * x.out ∈ B := by
      refine (hB.preimage h1).mem_nhds ?_
      simp [B.one_mem]
    have h3 (g : G) (hg : x.out⁻¹ * g * x.out ∈ B) : g⁻¹ • x = x := by
      rw [inv_smul_eq_iff]
      rw [← MulAction.Quotient.coe_smul_out, smul_eq_mul]
      refine (QuotientGroup.out_eq' x).symm.trans (QuotientGroup.eq.mpr ?_)
      rwa [← mul_assoc]
    let c (g : G) : B := if hg : x.out⁻¹ * g * x.out ∈ B then ⟨_, hg⟩ else 1
    have hc : Tendsto c (𝓝 1) (𝓝 1) := by
      rw [nhds_subtype_eq_comap, tendsto_comap_iff]
      have h4 : Tendsto (fun g : G ↦ x.out⁻¹ * g * x.out) (𝓝 1) (𝓝 1) := by
        simpa using h1.tendsto 1
      refine h4.congr' ?_
      filter_upwards [h2] with g hg
      simp only [Function.comp_apply, c, dif_pos hg]
    have h5 : Tendsto (fun g ↦ lp.single 2 x (σ.op (c g) v) : G → InducedSpace B σ) (𝓝 1)
        (𝓝 (lp.single 2 x v)) := by
      have h6 := ((σ.stronglyContinuous v).tendsto 1).comp hc
      rw [σ.map_one] at h6
      have h7 := (lp.isometry_single (E := fun _ : G ⧸ B ↦ σ.H) (p := 2) x).continuous
      exact (h7.tendsto _).comp h6
    refine h5.congr' ?_
    filter_upwards [h2] with g hg
    rw [inducedOperator_single B σ (h3 g hg)]
    congr 3
    apply Subtype.ext
    simp only [c, dif_pos hg]
    change _ = x.out⁻¹ * (g * (g⁻¹ • x).out)
    rw [h3 g hg, ← mul_assoc]

/-- For [an open subgroup B of G](hyp:hB) and [a unitary representation σ of B](hyp:σ), the
[induced representation](goal) of G. -/
noncomputable def inducedUnitary [IsTopologicalGroup G] (hB : IsOpen (B : Set G)) :
    StronglyContinuousUnitaryRepresentation.{u, max u v} G :=
  unitaryOfContractive (isContractiveRepresentation_induced B σ hB)

omit [TopologicalSpace G] in
/-- [The coset cocycle of an element b of B at the trivial coset is s⁻¹ b s, where s is the chosen
representative of that coset](goal). -/
lemma exists_cosetCocycle_one : ∃ s : B, ∀ b : B,
    (b : G)⁻¹ • (QuotientGroup.mk 1 : G ⧸ B) = QuotientGroup.mk 1 ∧
      cosetCocycle B (b : G) (QuotientGroup.mk 1) = s⁻¹ * (b * s) := by
  generalize hy : (QuotientGroup.mk 1 : G ⧸ B) = x
  have h1 : x.out ∈ B := by
    have h2 := hy.trans (QuotientGroup.out_eq' x).symm
    rw [QuotientGroup.eq] at h2
    simpa using h2
  refine ⟨⟨x.out, h1⟩, fun b ↦ ?_⟩
  have h2 : (b : G)⁻¹ • x = x := by
    rw [← hy, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp
  refine ⟨h2, Subtype.ext ?_⟩
  change x.out⁻¹ * ((b : G) * ((b : G)⁻¹ • x).out) = _
  rw [h2]
  rfl

open Classical in
/-- [A unitary representation σ of a subgroup B occurs in the restriction to B of the operators of
the induced representation](goal). -/
lemma exists_isometry_inducedOperator :
    ∃ V : σ.H →ₗᵢ[ℂ] InducedSpace B σ,
      ∀ (b : B) ξ, V (σ.op b ξ) = inducedOperator B σ b (V ξ) := by
  obtain ⟨s, hs⟩ := exists_cosetCocycle_one B
  let e (v : σ.H) : InducedSpace B σ := lp.single 2 (QuotientGroup.mk 1) v
  let V : σ.H →ₗᵢ[ℂ] InducedSpace B σ :=
    { toFun := fun ξ ↦ e (σ.op s⁻¹ ξ)
      map_add' := fun ξ η ↦ by rw [map_add]; exact lp.single_add _ _ _ _
      map_smul' := fun c ξ ↦ by rw [map_smul]; exact lp.single_smul _ _ _ _
      norm_map' := fun ξ ↦ (lp.norm_single (by norm_num) _ _).trans (σ.norm_op _ _) }
  refine ⟨V, fun b ξ ↦ ?_⟩
  change e (σ.op s⁻¹ (σ.op b ξ)) = inducedOperator B σ b (e (σ.op s⁻¹ ξ))
  rw [inducedOperator_single B σ (hs b).1, (hs b).2, σ.map_mul, σ.map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, σ.op_op_inv]

/-- [A unitary representation of an open subgroup B](hyp:hB) [occurs in the restriction to B of its
induced representation](goal). -/
theorem exists_isometry_inducedUnitary [IsTopologicalGroup G] (hB : IsOpen (B : Set G)) :
    ∃ V : σ.H →ₗᵢ[ℂ] (inducedUnitary B σ hB).H,
      ∀ (b : B) ξ, V (σ.op b ξ) = (inducedUnitary B σ hB).op b (V ξ) :=
  exists_isometry_inducedOperator B σ

end Induction

end Papers.PedersenFellMooreRanks
