module
public import Papers.PedersenFellMooreRanks.Helpers.ProductDualFactorization
public import Toolkit.Foundations.Operator.PureStateExcision

/-!
# The dual of a product group

Let G and L be locally compact groups, one of which is a Moore group or is second countable and of
type I. The map ([π], [σ]) ↦ [π ⊗ σ] is a homeomorphism from the product of the duals of G and L
onto the dual of G × L.

The map is a bijection because every irreducible representation of G × L is a tensor product of
irreducible representations, which it determines up to equivalence. The inverse is continuous
because π(a) ≠ 0 if and only if (π ⊗ σ)(a ⊗ b) ≠ 0 for some b. For the continuity of the map itself,
let (π ⊗ σ)(x) ≠ 0. Some vector state of a pure tensor ξ ⊗ η of unit vectors does not vanish at x*x.
By excision, representations π' and σ' in suitable neighbourhoods of π and σ have unit vectors ξ'
and η' whose vector states are close to those of ξ and η on given finite sets. As the elementary
tensors span a dense subspace, the vector state of ξ' ⊗ η' is then close to that of ξ ⊗ η at x*x.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Topology Set Filter
open scoped TensorProduct InnerProductSpace CStarAlgebra

section Dual

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For [an element a of the group C*-algebra](hyp:a), [the set of the points of the unitary dual
at which a does not vanish](goal). -/
def dualNonvanishing (a : GroupAlgebra G) : Set (UnitaryDual G) :=
  {q | (groupIntegratedRepresentation G (Quotient.out q).1).ρ a ≠ 0}

/-- [The set of the points of the dual at which a does not vanish is open](goal). -/
lemma isOpen_dualNonvanishing (a : GroupAlgebra G) : IsOpen (dualNonvanishing a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- [The class of π is in the set of the points at which a does not vanish if and only if π(a) is
not zero](goal). -/
lemma mk_mem_dualNonvanishing (π : GroupIrreducibleRepresentation G) (a : GroupAlgebra G) :
    (Quotient.mk _ π : UnitaryDual G) ∈ dualNonvanishing a ↔
      (groupIntegratedRepresentation G π.1).ρ a ≠ 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨U, hU⟩ : GroupRepresentationUnitaryEquivalent G
      (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid G) π)).1 π.1 :=
    @Quotient.exact _ (irreducibleGroupRepresentationSetoid G) _ _ (Quotient.out_eq _)
  have h1 := (integratedForm_intertwines_iff G
    (Quotient.out (Quotient.mk (irreducibleGroupRepresentationSetoid G) π)).1 π.1
      U.toContinuousLinearEquiv.toContinuousLinearMap).mp hU a
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun ξ ↦ ?_
    obtain ⟨η, rfl⟩ := U.surjective ξ
    refine (h1 η).symm.trans ?_
    have h2 : integratedForm G _ a η = 0 := congrArg (fun T ↦ T η) h
    rw [h2]
    exact map_zero U
  · refine ContinuousLinearMap.ext fun ξ ↦ U.injective ?_
    refine (h1 ξ).trans ?_
    have h2 : integratedForm G π.1 a = 0 := h
    rw [h2]
    exact (map_zero U).symm

/-- [The integrated form of an irreducible representation is an irreducible action](goal). -/
lemma isIrreducibleAction_integrated (π : GroupIrreducibleRepresentation G) :
    Toolkit.Foundations.Operator.IsIrreducibleAction
      (groupIntegratedRepresentation G π.1).ρ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact isIrreducibleAction_of_irreducible
    ⟨groupIntegratedRepresentation G π.1, (isIrreducible_integrated_iff G π.1).mp π.2⟩

variable (G) in
/-- The [irreducible unitary representations of G with a chosen unit vector](goal). -/
abbrev PointedRepresentation :=
  Σ π : GroupIrreducibleRepresentation G, {ξ : π.1.H // ‖ξ‖ = 1}

/-- For [a representation with a unit vector](hyp:p), the [vector state](goal) on the group
C*-algebra. -/
noncomputable def pointedState (p : PointedRepresentation G) (a : GroupAlgebra G) : ℂ :=
  ⟪p.2.1, (show p.1.1.H →L[ℂ] p.1.1.H from (groupIntegratedRepresentation G p.1.1).ρ a) p.2.1⟫_ℂ

/-- The [neighbourhoods of a representation with a unit vector](goal) in the topology of pointwise
convergence of the vector states. -/
noncomputable def pointedNhds (p : PointedRepresentation G) : Filter (PointedRepresentation G) :=
  comap pointedState (𝓝 (pointedState p))

/-- [The vector state at a is continuous at p](goal) for the topology of pointwise convergence. -/
lemma tendsto_pointedState (p : PointedRepresentation G) (a : GroupAlgebra G) :
    Tendsto (fun q ↦ pointedState q a) (pointedNhds p) (𝓝 (pointedState p a)) := by
  have h : Tendsto pointedState (pointedNhds p) (𝓝 (pointedState p)) := tendsto_comap
  exact tendsto_pi_nhds.mp h a

/-- [For a neighbourhood S of a representation with a unit vector](hyp:hS), [the classes of the
representations in S form a neighbourhood in the unitary dual](goal). -/
theorem image_mem_nhds_of_mem_pointedNhds {p : PointedRepresentation G}
    {S : Set (PointedRepresentation G)} (hS : S ∈ pointedNhds p) :
    {t : UnitaryDual G | ∃ q ∈ S, Quotient.mk _ q.1 = t} ∈
      𝓝 (Quotient.mk _ p.1 : UnitaryDual G) := by
  obtain ⟨V, hV, hVS⟩ := hS
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, hIV⟩ := hV
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ I, Metric.ball (pointedState p a) ε ⊆ t a := by
    refine (Filter.eventually_all_finset I).mpr fun a _ ↦ ?_
    obtain ⟨e, he, h⟩ := Metric.mem_nhds_iff.mp (ht a)
    filter_upwards [Ioo_mem_nhdsGT he] with ε hε
    exact (Metric.ball_subset_ball hε.2.le).trans h
  obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, h2⟩ := (isIrreducibleAction_integrated p.1).exists_excision p.2.2 I hε0
  refine mem_of_superset ((isOpen_dualNonvanishing (star b * b)).mem_nhds
    ((mk_mem_dualNonvanishing p.1 _).mpr hb)) fun q hq ↦ ?_
  induction q using Quotient.inductionOn with
  | h σ =>
    have hσ := (mk_mem_dualNonvanishing σ _).mp hq
    let T : σ.1.H →L[ℂ] σ.1.H := (groupIntegratedRepresentation G σ.1).ρ (star b * b)
    obtain ⟨η, hη⟩ : ∃ η, T η ≠ 0 := by
      by_contra h
      push Not at h
      exact hσ (ContinuousLinearMap.ext h)
    let v : σ.1.H := T (((‖T η‖⁻¹ : ℝ) : ℂ) • η)
    have hv : ‖v‖ = 1 := by
      simp only [v]
      rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
    refine ⟨⟨σ, v, hv⟩, hVS (hIV fun a ha ↦ hε a ha ?_), rfl⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact h2 σ.1.H (groupIntegratedRepresentation G σ.1).ρ v hv
      (Submodule.le_topologicalClosure _ ⟨_, rfl⟩) a ha

end Dual

/-- Let kᵣ and k₀ be [linear functionals of norm at most 1](hyp:hb,hb₀). [If kᵣ tends to k₀ on a set
with dense linear span](hyp:hD,h), then [it tends to k₀ at every point](goal). -/
lemma tendsto_functional_of_dense {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter X} {k : X → E →ₗ[ℂ] ℂ} {k₀ : E →ₗ[ℂ] ℂ} (hb : ∀ r m, ‖k r m‖ ≤ ‖m‖)
    (hb₀ : ∀ m, ‖k₀ m‖ ≤ ‖m‖) {D : Set E} (hD : Dense (Submodule.span ℂ D : Set E))
    (h : ∀ d ∈ D, Tendsto (fun r ↦ k r d) l (𝓝 (k₀ d))) (m : E) :
    Tendsto (fun r ↦ k r m) l (𝓝 (k₀ m)) := by
  have h1 (d : E) (hd : d ∈ Submodule.span ℂ D) : Tendsto (fun r ↦ k r d) l (𝓝 (k₀ d)) := by
    induction hd using Submodule.span_induction with
    | mem d hd => exact h d hd
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul] using hx.const_smul c
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨d, hd, hmd⟩ := Metric.dense_iff.mp hD m (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
  filter_upwards [Metric.tendsto_nhds.mp (h1 d hmd) (ε / 3) (by positivity)] with r hr
  rw [dist_eq_norm] at hr ⊢
  have h2 : k r m - k₀ m = k r (m - d) + (k r d - k₀ d) - k₀ (m - d) := by
    rw [map_sub, map_sub]
    ring
  rw [h2]
  refine (norm_sub_le _ _).trans_lt ?_
  have h3 := norm_add_le (k r (m - d)) (k r d - k₀ d)
  have h4 := hb r (m - d)
  have h5 := hb₀ (m - d)
  linarith

section Product

variable {G L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

variable (G L) in
/-- [For all elements a and b of the group C*-algebras of G and L there is an element of the group
C*-algebra of G × L that acts as π(a) ⊗ σ(b) in every tensor product π ⊗ σ, and these elements span
a dense subspace](goal). -/
theorem exists_elementary : ∃ E : GroupAlgebra G → GroupAlgebra L → GroupAlgebra (G × L),
    Dense (Submodule.span ℂ (range fun p : GroupAlgebra G × GroupAlgebra L ↦ E p.1 p.2) :
      Set (GroupAlgebra (G × L))) ∧
    ∀ (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L) a b ξ η,
      (show TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ from
        (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π σ)).ρ (E a b))
          (pureTensor G L π σ ξ η) =
        pureTensor G L π σ
          ((show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ a) ξ)
          ((show σ.H →L[ℂ] σ.H from (groupIntegratedRepresentation L σ).ρ b) η) := by
  obtain ⟨e, he⟩ := choi_productGroupAlgebra_exists G L
  refine ⟨fun a b ↦ e.symm (maximalCStarTensorProductElementary a b), ?_, fun π σ a b ξ η ↦ ?_⟩
  · have h1 := (maximalCStarTensorProductData (A := GroupAlgebra G)
      (B := GroupAlgebra L)).dense_span
    have h2 : Continuous e.symm := map_continuous e.symm
    have h3 := e.symm.surjective.denseRange.dense_image h2 h1
    refine h3.mono ?_
    rintro _ ⟨m, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ ↦ e.symm m ∈ Submodule.span ℂ
      (range fun p : GroupAlgebra G × GroupAlgebra L ↦
        e.symm (maximalCStarTensorProductElementary p.1 p.2))) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  · rw [he π σ a b]
    exact ContinuousLinearMap.completion_apply_coe (TensorProduct.mapL
      (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ a)
      (show σ.H →L[ℂ] σ.H from (groupIntegratedRepresentation L σ).ρ b)) (ξ ⊗ₜ[ℂ] η)

variable (G L) in
/-- The [map ([π], [σ]) ↦ [π ⊗ σ]](goal) from the product of the unitary duals of G and L to the
unitary dual of G × L. -/
noncomputable def tensorDualMap : UnitaryDual G × UnitaryDual L → UnitaryDual (G × L) :=
  fun p ↦ Quotient.map₂
    (fun (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation L) ↦
      (⟨tensorGroupRepresentation G L π.1 σ.1,
        tensorGroupRepresentation_isIrreducible π.2 σ.2⟩ : GroupIrreducibleRepresentation (G × L)))
    (fun π π' h σ σ' k ↦ tensorGroupRepresentation_equivalent π.2 σ.2 π'.2 σ'.2 h k) p.1 p.2

/-- [The map sends the pair of the classes of π and σ to the class of π ⊗ σ](goal). -/
lemma tensorDualMap_mk (π : GroupIrreducibleRepresentation G)
    (σ : GroupIrreducibleRepresentation L) :
    tensorDualMap G L (Quotient.mk _ π, Quotient.mk _ σ) =
      Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1,
        tensorGroupRepresentation_isIrreducible π.2 σ.2⟩ := rfl

/-- [The map ([π], [σ]) ↦ [π ⊗ σ] is injective](goal). -/
theorem tensorDualMap_injective : Function.Injective (tensorDualMap G L) := by
  rintro ⟨q, r⟩ ⟨q', r'⟩ h
  induction q using Quotient.inductionOn with | h π => ?_
  induction r using Quotient.inductionOn with | h σ => ?_
  induction q' using Quotient.inductionOn with | h π' => ?_
  induction r' using Quotient.inductionOn with | h σ' => ?_
  have h1 := equivalent_of_tensor_equivalent π.2 σ.2 π'.2 σ'.2
    (@Quotient.exact _ (irreducibleGroupRepresentationSetoid (G × L)) _ _ h)
  exact Prod.ext (Quotient.sound h1.1) (Quotient.sound h1.2)

/-- [If one of the two groups is a Moore group or is second countable and of type I](hyp:h), then
[the map ([π], [σ]) ↦ [π ⊗ σ] is surjective](goal). -/
theorem tensorDualMap_surjective
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L) :
    Function.Surjective (tensorDualMap G L) := by
  intro t
  induction t using Quotient.inductionOn with
  | h R =>
    obtain ⟨π, σ, hπ, hσ, h1⟩ := exists_tensor_equivalent h R.2
    exact ⟨(Quotient.mk _ ⟨π, hπ⟩, Quotient.mk _ ⟨σ, hσ⟩), Quotient.sound h1⟩

/-- For [two representations π and σ with unit vectors ξ and η](hyp:r), the [vector state of ξ ⊗ η
in π ⊗ σ](goal), as a linear functional on the group C*-algebra of G × L. -/
noncomputable def tensorState (r : PointedRepresentation G × PointedRepresentation L) :
    GroupAlgebra (G × L) →ₗ[ℂ] ℂ where
  toFun x := ⟪pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1,
    (show TensorHilbert G L r.1.1.1 r.2.1.1 →L[ℂ] TensorHilbert G L r.1.1.1 r.2.1.1 from
      (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ x)
          (pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1)⟫_ℂ
  map_add' x y := by
    rw [map_add]
    exact inner_add_right _ _ _
  map_smul' c x := by
    rw [map_smul]
    exact inner_smul_right _ _ _

/-- [The vector state of ξ ⊗ η has norm at most 1](goal). -/
lemma norm_tensorState_le (r : PointedRepresentation G × PointedRepresentation L)
    (x : GroupAlgebra (G × L)) : ‖tensorState r x‖ ≤ ‖x‖ := by
  let T : TensorHilbert G L r.1.1.1 r.2.1.1 →L[ℂ] TensorHilbert G L r.1.1.1 r.2.1.1 :=
    (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ x
  have h1 : ‖pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1‖ = 1 := by
    have h2 := inner_tensorRightVector r.1.2.1 r.1.2.1 r.2.2.1 r.2.2.1
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      r.1.2.2, r.2.2.2] at h2
    have h3 : ‖tensorRightVector (E := r.1.1.1.H) r.2.2.1 r.1.2.1‖ ^ 2 = 1 := by
      have h4 := h2.trans (show ((1 : ℝ) : ℂ) ^ 2 * ((1 : ℝ) : ℂ) ^ 2 = 1 by simp)
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      exact h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  have h2 : ‖T‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le (groupIntegratedRepresentation (G × L)
    (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ x
  refine (norm_inner_le_norm (𝕜 := ℂ) _ (T _)).trans ?_
  rw [h1, one_mul]
  refine (T.le_opNorm _).trans ?_
  rw [h1, mul_one]
  exact h2

/-- [The vector states of ξ' ⊗ η' converge to that of ξ ⊗ η when those of ξ' and η' converge to
those of ξ and η](goal). -/
theorem tendsto_tensorState (p : PointedRepresentation G) (q : PointedRepresentation L)
    (x : GroupAlgebra (G × L)) :
    Tendsto (fun r ↦ tensorState r x) (pointedNhds p ×ˢ pointedNhds q)
      (𝓝 (tensorState (p, q) x)) := by
  obtain ⟨E, hE, hE'⟩ := exists_elementary G L
  refine tendsto_functional_of_dense (fun r m ↦ norm_tensorState_le r m)
    (norm_tensorState_le _) hE ?_ x
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have h1 (r : PointedRepresentation G × PointedRepresentation L) :
      tensorState r (E a b) = pointedState r.1 a * pointedState r.2 b := by
    refine (congrArg (inner ℂ (pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1))
      (hE' r.1.1.1 r.2.1.1 a b r.1.2.1 r.2.2.1)).trans ?_
    exact inner_tensorRightVector _ _ _ _
  simp only [h1]
  exact ((tendsto_pointedState p a).comp tendsto_fst).mul
    ((tendsto_pointedState q b).comp tendsto_snd)

/-- [The map ([π], [σ]) ↦ [π ⊗ σ] is continuous](goal). -/
theorem continuous_tensorDualMap : Continuous (tensorDualMap G L) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨t, s⟩ hts
  induction t using Quotient.inductionOn with | h π => ?_
  induction s using Quotient.inductionOn with | h σ => ?_
  have h1 := (mk_mem_dualNonvanishing (⟨tensorGroupRepresentation G L π.1 σ.1,
    tensorGroupRepresentation_isIrreducible π.2 σ.2⟩ : GroupIrreducibleRepresentation (G × L))
      x).mp hts
  -- Unit vectors ξ and η such that x does not vanish at ξ ⊗ η.
  let T : TensorHilbert G L π.1 σ.1 →L[ℂ] TensorHilbert G L π.1 σ.1 :=
    (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π.1 σ.1)).ρ x
  obtain ⟨ξ, η, hξη⟩ : ∃ ξ η, T (pureTensor G L π.1 σ.1 ξ η) ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (ext_pureTensor (S := T) (T := 0) h)
  have hξ : ξ ≠ 0 := fun h ↦ hξη (by
    have h2 : pureTensor G L π.1 σ.1 ξ η = 0 := by
      rw [h]
      exact map_zero (tensorRightVector (E := π.1.H) η)
    rw [h2, map_zero])
  have hη : η ≠ 0 := fun h ↦ hξη (by
    have h2 : pureTensor G L π.1 σ.1 ξ η = 0 := by
      rw [h]
      exact map_zero (tensorLeftVector (F := σ.1.H) ξ)
    rw [h2, map_zero])
  have hunit {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {v : K} (hv : v ≠ 0) :
      ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let p : PointedRepresentation G := ⟨π, _, hunit hξ⟩
  let q : PointedRepresentation L := ⟨σ, _, hunit hη⟩
  have h2 (r : PointedRepresentation G × PointedRepresentation L) :
      tensorState r (star x * x) = ((‖(show TensorHilbert G L r.1.1.1 r.2.1.1 →L[ℂ]
        TensorHilbert G L r.1.1.1 r.2.1.1 from (groupIntegratedRepresentation (G × L)
          (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ x)
            (pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1)‖ : ℝ) : ℂ) ^ 2 := by
    let S : TensorHilbert G L r.1.1.1 r.2.1.1 →L[ℂ] TensorHilbert G L r.1.1.1 r.2.1.1 :=
      (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ x
    have h3 : (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L r.1.1.1 r.2.1.1)).ρ (star x * x) = star S * S := by
      rw [map_mul, map_star]
      rfl
    refine (congrArg (fun A : TensorHilbert G L r.1.1.1 r.2.1.1 →L[ℂ]
      TensorHilbert G L r.1.1.1 r.2.1.1 ↦ ⟪pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1,
        A (pureTensor G L r.1.1.1 r.2.1.1 r.1.2.1 r.2.2.1)⟫_ℂ) h3).trans ?_
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq_to_K _
  have h3 : tensorState (p, q) (star x * x) ≠ 0 := by
    rw [h2]
    refine pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ?_))
    have h4 : pureTensor G L π.1 σ.1 (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) (((‖η‖⁻¹ : ℝ) : ℂ) • η) =
        (((‖ξ‖⁻¹ : ℝ) : ℂ) * ((‖η‖⁻¹ : ℝ) : ℂ)) • pureTensor G L π.1 σ.1 ξ η := by
      rw [mul_smul]
      refine (map_smul (tensorRightVector (E := π.1.H) _) _ ξ).trans ?_
      exact congrArg _ (map_smul (tensorLeftVector (F := σ.1.H) ξ) _ η)
    change T (pureTensor G L π.1 σ.1 (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) (((‖η‖⁻¹ : ℝ) : ℂ) • η)) ≠ 0
    rw [h4, map_smul]
    refine smul_ne_zero (mul_ne_zero ?_ ?_) hξη
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hξ))
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hη))
  obtain ⟨S, hS, S', hS', hSS'⟩ := Filter.mem_prod_iff.mp
    ((tendsto_tensorState p q (star x * x)).eventually_ne h3)
  refine mem_of_superset (prod_mem_nhds (image_mem_nhds_of_mem_pointedNhds hS)
    (image_mem_nhds_of_mem_pointedNhds hS')) ?_
  rintro ⟨_, _⟩ ⟨⟨p', hp', rfl⟩, ⟨q', hq', rfl⟩⟩
  refine (mk_mem_dualNonvanishing (⟨tensorGroupRepresentation G L p'.1.1 q'.1.1,
    tensorGroupRepresentation_isIrreducible p'.1.2 q'.1.2⟩ :
      GroupIrreducibleRepresentation (G × L)) x).mpr fun h4 ↦ ?_
  refine hSS' (mk_mem_prod hp' hq') ?_
  rw [h2]
  have h5 : (show TensorHilbert G L p'.1.1 q'.1.1 →L[ℂ] TensorHilbert G L p'.1.1 q'.1.1 from
      (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L p'.1.1 q'.1.1)).ρ x) = 0 := h4
  rw [h5]
  simp

/-- If [e is a bijection given by the map ([π], [σ]) ↦ [π ⊗ σ]](hyp:e,he), then [its inverse is
continuous](goal). -/
theorem continuous_tensorDualMap_symm (e : UnitaryDual G × UnitaryDual L ≃ UnitaryDual (G × L))
    (he : ∀ p, e p = tensorDualMap G L p) : Continuous e.symm := by
  obtain ⟨E, -, hE⟩ := exists_elementary G L
  -- The preimages of the basic open sets are unions of basic open sets.
  have hzero (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation L)
      (a : GroupAlgebra G) (b : GroupAlgebra L) :
      (Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1,
        tensorGroupRepresentation_isIrreducible π.2 σ.2⟩ : UnitaryDual (G × L)) ∈
          dualNonvanishing (E a b) ↔
        (Quotient.mk _ π : UnitaryDual G) ∈ dualNonvanishing a ∧
          (Quotient.mk _ σ : UnitaryDual L) ∈ dualNonvanishing b := by
    let A : π.1.H →L[ℂ] π.1.H := (groupIntegratedRepresentation G π.1).ρ a
    let B : σ.1.H →L[ℂ] σ.1.H := (groupIntegratedRepresentation L σ.1).ρ b
    let T : TensorHilbert G L π.1 σ.1 →L[ℂ] TensorHilbert G L π.1 σ.1 :=
      (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π.1 σ.1)).ρ (E a b)
    have hT (ξ η) : T (pureTensor G L π.1 σ.1 ξ η) = pureTensor G L π.1 σ.1 (A ξ) (B η) :=
      hE π.1 σ.1 a b ξ η
    refine (mk_mem_dualNonvanishing (⟨tensorGroupRepresentation G L π.1 σ.1,
      tensorGroupRepresentation_isIrreducible π.2 σ.2⟩ : GroupIrreducibleRepresentation (G × L))
        (E a b)).trans (Iff.trans ?_
          (and_congr (mk_mem_dualNonvanishing π a) (mk_mem_dualNonvanishing σ b)).symm)
    change T ≠ 0 ↔ A ≠ 0 ∧ B ≠ 0
    refine ⟨fun h ↦ ⟨fun hA ↦ h ?_, fun hB ↦ h ?_⟩, fun h hT0 ↦ ?_⟩
    · refine ext_pureTensor (S := T) (T := 0) fun ξ η ↦ (hT ξ η).trans ?_
      rw [hA]
      exact map_zero (tensorRightVector (E := π.1.H) (B η))
    · refine ext_pureTensor (S := T) (T := 0) fun ξ η ↦ (hT ξ η).trans ?_
      rw [hB]
      exact map_zero (tensorLeftVector (F := σ.1.H) (A ξ))
    · obtain ⟨ξ, hξ⟩ : ∃ ξ, A ξ ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h.1 (ContinuousLinearMap.ext hc)
      obtain ⟨η, hη⟩ : ∃ η, B η ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h.2 (ContinuousLinearMap.ext hc)
      refine pureTensor_ne_zero (G := G) (L := L) hξ hη ((hT ξ η).symm.trans ?_)
      rw [hT0]
      rfl
  -- Every irreducible representation has a nonvanishing element.
  have hex {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [LocallyCompactSpace K] [T2Space K] (t : UnitaryDual K) : ∃ b, t ∈ dualNonvanishing b := by
    induction t using Quotient.inductionOn with
    | h π =>
      by_contra hc
      push Not at hc
      have h1 (b : GroupAlgebra K) : (groupIntegratedRepresentation K π.1).ρ b = 0 := by
        by_contra h2
        exact hc b ((mk_mem_dualNonvanishing π b).mpr h2)
      have h2 := (groupIntegratedRepresentation K π.1).nondegenerate
      obtain ⟨ξ, hξ⟩ := @exists_ne _ π.2.1 0
      have h3 : (⊤ : Submodule ℂ (groupIntegratedRepresentation K π.1).H) ≤ ⊥ := by
        rw [← h2]
        refine Submodule.topologicalClosure_minimal _ (iSup_le fun b ↦ ?_) ?_
        · rintro _ ⟨ζ, rfl⟩
          exact congrArg (fun S ↦ S ζ) (h1 b)
        · exact isClosed_singleton
      exact hξ (h3 (Submodule.mem_top (x := ξ)))
  have hmem (t : UnitaryDual (G × L)) (a : GroupAlgebra G) (b : GroupAlgebra L) :
      t ∈ dualNonvanishing (E a b) ↔
        (e.symm t).1 ∈ dualNonvanishing a ∧ (e.symm t).2 ∈ dualNonvanishing b := by
    obtain ⟨⟨q, r⟩, rfl⟩ := e.surjective t
    rw [e.symm_apply_apply, he]
    induction q using Quotient.inductionOn with | h π => ?_
    induction r using Quotient.inductionOn with | h σ => ?_
    exact hzero π σ a b
  refine Continuous.prodMk ?_ ?_
  · refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    have h1 : (fun t ↦ (e.symm t).1) ⁻¹' dualNonvanishing a =
        ⋃ b, dualNonvanishing (E a b) := by
      ext t
      rw [mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ((hmem t a b).mp hb).1⟩
      obtain ⟨b, hb⟩ := hex (e.symm t).2
      exact ⟨b, (hmem t a b).mpr ⟨h, hb⟩⟩
    exact h1 ▸ isOpen_iUnion fun b ↦ isOpen_dualNonvanishing _
  · refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    have h1 : (fun t ↦ (e.symm t).2) ⁻¹' dualNonvanishing b =
        ⋃ a, dualNonvanishing (E a b) := by
      ext t
      rw [mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ ((hmem t a b).mp ha).2⟩
      obtain ⟨a, ha⟩ := hex (e.symm t).1
      exact ⟨a, (hmem t a b).mpr ⟨ha, h⟩⟩
    exact h1 ▸ isOpen_iUnion fun a ↦ isOpen_dualNonvanishing _

variable (G L) in
/-- Let G and L be locally compact groups, [one of which is a Moore group or is second countable and
of type I](hyp:h). [There is a homeomorphism from the unitary dual of G × L onto the product of the
unitary duals of G and L that sends the class of π ⊗ σ to the pair of the classes of π and
σ](goal). Choi (2023), §2.4 Remark 2.14 and Appendix A Proposition A.1 (equivalently Corollary A.5),
states it when either factor is of type I. The general case of a factor that is of type I, but
neither second countable nor a Moore group, is not covered here. -/
theorem choi_productDual_exists
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L) :
    ∃ e : UnitaryDual (G × L) ≃ₜ (UnitaryDual G × UnitaryDual L),
      ∀ (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation L),
        ∃ hR : (tensorGroupRepresentation G L π.1 σ.1).IsIrreducible,
          e (Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩) =
            (Quotient.mk _ π, Quotient.mk _ σ) := by
  let e : UnitaryDual G × UnitaryDual L ≃ UnitaryDual (G × L) :=
    Equiv.ofBijective _ ⟨tensorDualMap_injective, tensorDualMap_surjective h⟩
  refine ⟨⟨e.symm, continuous_tensorDualMap_symm e fun _ ↦ rfl, continuous_tensorDualMap⟩,
    fun π σ ↦ ⟨tensorGroupRepresentation_isIrreducible π.2 σ.2, ?_⟩⟩
  exact e.symm_apply_apply (Quotient.mk _ π, Quotient.mk _ σ)

end Product

end Papers.PedersenFellMooreRanks
