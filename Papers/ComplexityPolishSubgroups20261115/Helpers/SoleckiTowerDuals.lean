module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTowerBanachSuccessor
public import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded

/-!
# The dual spaces of the stages of an operator range

Let `A` be an injective operator from a separable Banach space `E` to a separable Fréchet
space. The continuous functionals on a Solecki stage of its range, composed with `A`, form a
subspace of the dual of `E`. For a successor stage this subspace is the first weak-star
derived set of the preceding one, by the bipolar theorem, and for a limit stage it is the
union of the earlier ones. This is the statement on dual spaces in Saint-Raymond's Theorem 31.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SoleckiTower

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels Order
open scoped Ordinal Uniformity Pointwise

universe u

attribute [local instance]
  SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace

theorem model_isTopologicalAddGroup (X : SeparableFrechetSpace.{u}) :
    IsTopologicalAddGroup X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

theorem model_continuousSMul (X : SeparableFrechetSpace.{u}) :
    ContinuousSMul ℝ X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

theorem model_locallyConvexSpace (X : SeparableFrechetSpace.{u}) :
    LocallyConvexSpace ℝ X.Carrier := by
  rw [X.topology_eq_uniform]
  infer_instance

/-- A linear functional that is bounded on the trace of a neighbourhood of zero under an
injective linear map factors through a continuous linear functional. -/
theorem exists_functional_of_bounded_on_nhds (X : SeparableFrechetSpace.{u}) {E : Type u}
    [AddCommGroup E] [Module ℝ E] (r : E →ₗ[ℝ] X.Carrier) (hr : Function.Injective r)
    (φ : E →ₗ[ℝ] ℝ) {U : Set X.Carrier} (hU : U ∈ 𝓝 (0 : X.Carrier)) {M : ℝ}
    (hM : ∀ x, r x ∈ U → |φ x| ≤ M) : ∃ ψ : X.Carrier →L[ℝ] ℝ, ∀ x, ψ (r x) = φ x := by
  have := model_isTopologicalAddGroup X
  have := model_continuousSMul X
  have := model_locallyConvexSpace X
  have : PolynormableSpace ℝ X.Carrier := LocallyConvexSpace.toPolynormableSpace
  let R := LinearMap.range r
  let e : E ≃ₗ[ℝ] R := LinearEquiv.ofInjective r hr
  have he (y : R) : r (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
  let f₀ : R →ₗ[ℝ] ℝ := φ.comp e.symm.toLinearMap
  have hbounded : ∃ V ∈ 𝓝 (0 : R), Bornology.IsVonNBounded ℝ (f₀ '' V) := by
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    rw [NormedSpace.isVonNBounded_iff']
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM _ ((he y).symm ▸ hy)
  obtain ⟨ψ, hψ⟩ := StrongDual.exists_extension R (f₀.clmOfExistsBoundedImage hbounded)
  refine ⟨ψ, fun x ↦ (hψ (e x)).trans ?_⟩
  change φ (e.symm (e x)) = φ x
  rw [e.symm_apply_apply]

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BanachTree.FrechetSpace E] [SeparableSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [SeparableSpace F]

local instance polishMultiplicative'' : PolishSpace (Multiplicative F) :=
  polishSpace_of_separableFrechet F

variable (A : E →L[ℝ] F) (hA : Function.Injective A)

/-- The functionals on `E` that are continuous for the topology of a stage. -/
def dualRange (a : CountableOrdinal) : Submodule ℝ (StrongDual ℝ E) where
  carrier := {χ | ∃ ψ : ModelStrongDual (model A hA a), ∀ x, ψ (toModel A hA a x) = χ x}
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨ψ, hψ⟩ ⟨ψ', hψ'⟩
    exact ⟨ψ + ψ', fun x ↦ congrArg₂ (· + ·) (hψ x) (hψ' x)⟩
  smul_mem' := by
    rintro c _ ⟨ψ, hψ⟩
    exact ⟨c • ψ, fun x ↦ congrArg (c • ·) (hψ x)⟩

theorem mem_dualRange (a : CountableOrdinal) (χ : StrongDual ℝ E) :
    χ ∈ dualRange A hA a ↔
      ∃ ψ : ModelStrongDual (model A hA a), ∀ x, ψ (toModel A hA a x) = χ x := Iff.rfl

theorem weakSubspace_dualRange (a : CountableOrdinal) :
    pMWeakSubspace (dualRange A hA a) =
      ModelTransposeRange (model A hA a) (toModel A hA a) := rfl

/-- The bipolar theorem for the unit ball: a point outside the closure of a multiple of the
image of the unit ball is separated from it by a functional of the dual range. -/
theorem mem_closure_image_ball (a : CountableOrdinal) (x : E) {t : ℝ} (ht : 0 < t)
    (hx : pM (dualRange A hA a) x < t) :
    toModel A hA a x ∈ closure (toModel A hA a '' Metric.closedBall 0 t) := by
  let X := model A hA a
  have := model_isTopologicalAddGroup X
  have := model_continuousSMul X
  have := model_locallyConvexSpace X
  by_contra hnot
  have hconv : Convex ℝ (closure (toModel A hA a '' Metric.closedBall 0 t)) :=
    ((convex_closedBall (0 : E) t).linear_image (toModel A hA a).toLinearMap).closure
  obtain ⟨f, s, hs, hxs⟩ := geometric_hahn_banach_closed_point hconv isClosed_closure hnot
  let g : StrongDual ℝ E := f.comp (toModel A hA a)
  have hg (y : E) (hy : ‖y‖ ≤ t) : g y < s :=
    hs _ (subset_closure ⟨y, by simpa using hy, rfl⟩)
  have hs0 : 0 < s := by simpa using hg 0 (by simpa using ht.le)
  have hgabs (y : E) (hy : ‖y‖ ≤ t) : |g y| ≤ s := by
    refine abs_le.mpr ⟨?_, (hg y hy).le⟩
    have := hg (-y) (by simpa using hy)
    rw [map_neg] at this
    linarith
  have hnorm : ‖(t / s) • g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun y hy ↦ ?_
    have h := hgabs (t • y) (by rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos ht])
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos ht] at h
    rw [smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos ht hs0), div_mul_eq_mul_div]
    exact (div_le_one hs0).mpr h
  have hmem : (t / s) • g ∈ dualRange A hA a :=
    (dualRange A hA a).smul_mem _ ⟨f, fun _ ↦ rfl⟩
  have hle : |((t / s) • g) x| ≤ pM (dualRange A hA a) x := by
    refine le_csSup ⟨‖x‖, ?_⟩ ⟨⟨_, hmem⟩, hnorm, rfl⟩
    rintro _ ⟨φ, hφ, rfl⟩
    calc |(φ : StrongDual ℝ E) x| ≤ ‖(φ : StrongDual ℝ E)‖ * ‖x‖ :=
          (φ : StrongDual ℝ E).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hlt : t < |((t / s) • g) x| := by
    have hgx : s < g x := hxs
    rw [smul_apply, smul_eq_mul, abs_of_pos
      (mul_pos (div_pos ht hs0) (hs0.trans hgx)), div_mul_eq_mul_div, lt_div_iff₀ hs0]
    exact mul_lt_mul_of_pos_left hgx ht
  linarith

/-- The dual of a successor stage is the first derived set of the preceding one. -/
theorem transposeRange_succ (a : CountableOrdinal) :
    ModelTransposeRange (model A hA a.succ) (toModel A hA a.succ) =
      WeakStarDerivative.first
        (ModelTransposeRange (model A hA a) (toModel A hA a)) := by
  apply Set.Subset.antisymm
  · rintro φ ⟨ψ, hψ⟩
    have hV : {y : (model A hA a.succ).Carrier | |ψ y| < 1} ∈
        𝓝 (0 : (model A hA a.succ).Carrier) := by
      have hopen : IsOpen {y : (model A hA a.succ).Carrier | |ψ y| < 1} :=
        isOpen_lt (continuous_abs.comp ψ.continuous) continuous_const
      exact hopen.mem_nhds (by simp)
    obtain ⟨ρ, hρ, hsub⟩ := (nhds_zero_succ_hasBasis A hA a).mem_iff.mp hV
    have hbound (x : E) {t : ℝ} (ht : 0 < t) (hx : pM (dualRange A hA a) x < t) :
        |φ x| ≤ t / ρ := by
      have hmem := mem_closure_image_ball A hA a x ht hx
      have hmem' : toModel A hA a.succ x ∈ ballClosure A hA a t := hmem
      have hscale := ballClosure_mul A hA a (σ := ρ) (div_pos ht hρ)
      rw [div_mul_cancel₀ t hρ.ne'] at hscale
      rw [hscale] at hmem'
      obtain ⟨y, hy, hyx⟩ := hmem'
      have h1 : |ψ y| < 1 := hsub hy
      have h2 : φ x = (t / ρ) * ψ y := by
        have h3 : ψ (toModel A hA a.succ x) = φ x := hψ x
        rw [← h3, ← hyx]
        exact map_smul ψ _ _
      rw [h2, abs_mul, abs_of_pos (div_pos ht hρ)]
      exact mul_le_of_le_one_right (div_pos ht hρ).le h1.le
    rw [← weakSubspace_dualRange, first_eq_iUnion_integer_dilates_unitBallClosure]
    obtain ⟨n, hn⟩ := exists_nat_gt ρ⁻¹
    have hn' : ρ⁻¹ < ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine Set.mem_iUnion.mpr ⟨n, (((n + 1 : ℕ) : ℝ))⁻¹ • φ, ?_, by
      simp only [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]⟩
    rw [pMWeakUnitBall_closure_eq_dominated]
    intro x
    have hpM : 0 ≤ pM (dualRange A hA a) x := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨χ, _, rfl⟩
      exact abs_nonneg _
    have hle : |φ x| ≤ pM (dualRange A hA a) x / ρ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := hbound x (t := pM (dualRange A hA a) x + ε * ρ)
        (add_pos_of_nonneg_of_pos hpM (mul_pos hε hρ)) (lt_add_of_pos_right _ (mul_pos hε hρ))
      rwa [add_div, mul_div_cancel_right₀ _ hρ.ne'] at h
    change |(((n + 1 : ℕ) : ℝ))⁻¹ * φ x| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn0), inv_mul_le_iff₀ hn0]
    refine hle.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hn'.le hpM
  · intro φ hφ
    obtain ⟨n, hφn⟩ := Set.mem_iUnion.mp hφ
    have hbound (x : E) (hx : toModel A hA a.succ x ∈ ballClosure A hA a 1) :
        |φ x| ≤ ((n + 1 : ℕ) : ℝ) := by
      have hclosed : IsClosed {χ : WeakDual ℝ E | |χ x| ≤ ((n + 1 : ℕ) : ℝ)} :=
        isClosed_le (continuous_abs.comp (WeakDual.eval_continuous x)) continuous_const
      refine closure_minimal ?_ hclosed hφn
      rintro χ ⟨⟨ψ, hψ⟩, hχ⟩
      have hx' : toModel A hA a x ∈ closure (toModel A hA a '' Metric.closedBall 0 1) := hx
      have hcl : IsClosed {y : (model A hA a).Carrier | |ψ y| ≤ ((n + 1 : ℕ) : ℝ)} :=
        isClosed_le (continuous_abs.comp ψ.continuous) continuous_const
      have h := closure_minimal (s := toModel A hA a '' Metric.closedBall 0 1) (by
        rintro _ ⟨y, hy, rfl⟩
        change |ψ (toModel A hA a y)| ≤ _
        rw [hψ y]
        have hy1 : ‖y‖ ≤ 1 := by simpa using hy
        calc |WeakDual.toStrongDual χ y| ≤ ‖WeakDual.toStrongDual χ‖ * ‖y‖ :=
              (WeakDual.toStrongDual χ).le_opNorm y
          _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := mul_le_mul hχ hy1 (norm_nonneg _) (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) := mul_one _) hcl hx'
      change |ψ (toModel A hA a x)| ≤ _ at h
      rwa [hψ x] at h
    exact exists_functional_of_bounded_on_nhds (model A hA a.succ)
      (toModel A hA a.succ).toLinearMap (toModel_injective A hA a.succ)
      (WeakDual.toStrongDual φ).toLinearMap
      ((nhds_zero_succ_hasBasis A hA a).mem_of_mem one_pos) hbound

/-- Neighbourhoods of zero in a limit stage come from the earlier stages. -/
theorem nhds_zero_limit (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    𝓝 (0 : (model A hA a).Carrier) =
      ⨅ b : {b : CountableOrdinal // b.val < a.val},
        Filter.comap (transition A hA b.1 a b.2.le) (𝓝 (0 : (model A hA b.1).Carrier)) := by
  let H := PolishSubgroup.operatorRange A hA
  have htop := soleckiStage_limit_topology H a ha
  change @nhds (soleckiStage H a).subgroup (soleckiStage H a).topology 1 = _
  rw [htop]
  exact nhds_iInf.trans (iInf_congr fun b ↦
    @nhds_induced _ _ (soleckiCarrierStage H b.1).stage.topology _ _)

/-- The dual of a limit stage is the union of the duals of the earlier stages. -/
theorem transposeRange_limit (a : CountableOrdinal) (ha : IsSuccLimit a.val) :
    ModelTransposeRange (model A hA a) (toModel A hA a) =
      ⋃ b : {b : CountableOrdinal // b < a},
        ModelTransposeRange (model A hA b.1) (toModel A hA b.1) := by
  apply Set.Subset.antisymm
  · rintro φ ⟨ψ, hψ⟩
    have hV : {y : (model A hA a).Carrier | |ψ y| < 1} ∈ 𝓝 (0 : (model A hA a).Carrier) := by
      have hopen : IsOpen {y : (model A hA a).Carrier | |ψ y| < 1} :=
        isOpen_lt (continuous_abs.comp ψ.continuous) continuous_const
      exact hopen.mem_nhds (by simp)
    rw [nhds_zero_limit A hA a ha] at hV
    have : Nonempty {b : CountableOrdinal // b.val < a.val} :=
      ⟨⟨CountableOrdinal.zero, pos_iff_ne_zero.mpr fun h ↦ by
        rw [h] at ha
        exact Ordinal.not_isSuccLimit_zero ha⟩⟩
    have hdir : Directed (· ≥ ·) fun b : {b : CountableOrdinal // b.val < a.val} ↦
        Filter.comap (transition A hA b.1 a b.2.le) (𝓝 (0 : (model A hA b.1).Carrier)) := by
      have key (b c : {b : CountableOrdinal // b.val < a.val}) (hbc : b.1 ≤ c.1) :
          Filter.comap (transition A hA c.1 a c.2.le) (𝓝 (0 : (model A hA c.1).Carrier)) ≤
          Filter.comap (transition A hA b.1 a b.2.le) (𝓝 (0 : (model A hA b.1).Carrier)) := by
        have hcont : Filter.Tendsto (transition A hA b.1 c.1 hbc) (𝓝 0) (𝓝 0) := by
          have h := (transition A hA b.1 c.1 hbc).continuous.tendsto 0
          rwa [map_zero] at h
        refine (Filter.comap_mono hcont.le_comap).trans ?_
        rw [Filter.comap_comap]
        rfl
      intro b c
      rcases le_total b.1 c.1 with h | h
      · exact ⟨c, key b c h, le_rfl⟩
      · exact ⟨b, le_rfl, key c b h⟩
    obtain ⟨b, hb⟩ := (Filter.mem_iInf_of_directed hdir _).mp hV
    obtain ⟨U, hU, hUV⟩ := hb
    refine Set.mem_iUnion.mpr ⟨⟨b.1, b.2⟩, ?_⟩
    exact exists_functional_of_bounded_on_nhds (model A hA b.1)
      (toModel A hA b.1).toLinearMap (toModel_injective A hA b.1)
      (WeakDual.toStrongDual φ).toLinearMap hU (M := 1) fun x hx ↦ by
        have h : |ψ (toModel A hA a x)| < 1 := hUV hx
        rw [hψ x] at h
        exact h.le
  · intro φ hφ
    obtain ⟨b, ψ, hψ⟩ := Set.mem_iUnion.mp hφ
    exact ⟨ψ.comp (transition A hA b.1 a (le_of_lt b.2)), hψ⟩

/-- The duals of the stages are the derived sets of the dual of the zeroth stage. -/
theorem transposeRange_eq_transfinite (a : CountableOrdinal) :
    ModelTransposeRange (model A hA a) (toModel A hA a) =
      WeakStarDerivative.transfinite (ModelTransposeRange (model A hA CountableOrdinal.zero)
        (toModel A hA CountableOrdinal.zero)) a := by
  refine (@Ordinal.limitRecOn (fun o : Ordinal.{0} ↦ ∀ ho : o < ω₁,
    ModelTransposeRange (model A hA ⟨o, ho⟩) (toModel A hA ⟨o, ho⟩) =
      WeakStarDerivative.transfinite (ModelTransposeRange (model A hA CountableOrdinal.zero)
        (toModel A hA CountableOrdinal.zero)) ⟨o, ho⟩) a.val ?_ ?_ ?_) a.property
  · intro h0
    rw [WeakStarDerivative.transfinite_eq, if_pos rfl]
    rfl
  · intro b ih hb
    let c : CountableOrdinal := ⟨b, (lt_add_one b).trans hb⟩
    have h := transposeRange_succ A hA c
    rw [ih c.property] at h
    exact h.trans (WeakStarDerivative.transfinite_succ_eq_first _ c).symm
  · intro l hl ih hl1
    let c : CountableOrdinal := ⟨l, hl1⟩
    have hne : c.val ≠ 0 := fun h ↦ Ordinal.not_isSuccLimit_zero ((show l = 0 from h) ▸ hl)
    refine (transposeRange_limit A hA c hl).trans ?_
    rw [WeakStarDerivative.transfinite_limit_eq_iUnion _ c hne fun η hη ↦
      ⟨η.succ, lt_add_one η.val, hl.succ_lt hη⟩]
    exact Set.iUnion_congr fun b ↦ ih b.1.val b.2 b.1.property

end Papers.ComplexityPolishSubgroups20261115.SoleckiTower
