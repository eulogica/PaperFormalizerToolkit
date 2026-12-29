module

public import Toolkit.Staging.UnitaryCocycles.Representation

/-!
# Intertwiners of the representations given by cocycles

The bounded operators that intertwine the representations of the semidirect product given by two
cocycles σ and τ are the operators of the bounded measurable fields T with
τ(x, y)T(x) = T(y)σ(x, y) almost everywhere. Hence the representation of an irreducible cocycle is
irreducible, and two cocycles are equivalent if and only if their representations are unitarily
equivalent.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

open MeasureTheory TopologicalSpace Filter
open Toolkit.Foundations.Operator.MeasurableFields Toolkit.Foundations.Operator.FreeGroupInduction
open scoped ENNReal InnerProductSpace

universe u v w w'

variable {G : Type w} {X : Type u} {N : Type w'} [Group G] [mX : MeasurableSpace X] [MulAction G X]
  [Group N] {μ : Measure X} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [SeparableSpace H]

variable [IsFiniteMeasure μ] [CompleteSpace H] [Countable G]

omit [CompleteSpace H] in
/-- If [the operator of a bounded measurable field T intertwines the representations of two cocycles
σ and τ](hyp:hR), then [τ(x, y)T(x) = T(y)σ(x, y) almost everywhere](goal). -/
theorem relation_of_intertwines (S : SignSystem G X N) {σ τ : UnitaryCocycle (OrbitPair G) μ H}
    {T : X → H →L[ℂ] H} (hT : IsBoundedField μ T) (hR : ∀ k f,
      fieldOperator hT (cocycleRep S σ k f) = cocycleRep S τ k (fieldOperator hT f)) :
    ∀ᵐ x ∂μ, ∀ y, OrbitPair G x y → ∀ v, τ.toFun x y (T x v) = T y (σ.toFun x y v) := by
  obtain ⟨d, hd⟩ := exists_dense_seq H
  have h2 (g : G) (n : ℕ) : ∀ᵐ x ∂μ,
      T x (σ.toFun (g⁻¹ • x) x (d n)) = τ.toFun (g⁻¹ • x) x (T (g⁻¹ • x) (d n)) := by
    have h3 : fieldOperator hT (cocycleOperator S σ 1 g (Lp.constL 2 μ ℂ (d n))) =
        cocycleOperator S τ 1 g (fieldOperator hT (Lp.constL 2 μ ℂ (d n))) := hR ⟨1, g⟩ _
    have h4 := Lp.coeFn_const (p := 2) (μ := μ) (d n)
    filter_upwards [coeFn_fieldOperator hT (cocycleOperator S σ 1 g (Lp.constL 2 μ ℂ (d n))),
      coeFn_cocycleOperator S σ 1 g (Lp.constL 2 μ ℂ (d n)),
      coeFn_cocycleOperator S τ 1 g (fieldOperator hT (Lp.constL 2 μ ℂ (d n))),
      ae_smul (coeFn_fieldOperator hT (Lp.constL 2 μ ℂ (d n))) g⁻¹, ae_smul h4 g⁻¹]
      with x h5 h6 h7 h8 h9
    have h10 : (Lp.constL 2 μ ℂ (d n) : Lp H 2 μ) (g⁻¹ • x) = d n := h9
    have h11 : S.scalar 1 x = 1 := by simp [SignSystem.scalar]
    rw [h3, h7, h6, h8, h10, h11, one_smul, one_smul] at h5
    exact h5.symm
  filter_upwards [ae_all_iff.mpr fun g : G ↦ ae_all_iff.mpr fun n ↦ ae_smul (h2 g n) g] with x hx
  rintro _ ⟨g, rfl⟩ v
  have h3 : ∀ n, T (g • x) (σ.toFun x (g • x) (d n)) = τ.toFun x (g • x) (T x (d n)) := fun n ↦ by
    simpa only [inv_smul_smul] using hx g n
  exact (congrFun (hd.equalizer ((T (g • x)).continuous.comp (σ.toFun x (g • x)).continuous)
    ((τ.toFun x (g • x)).continuous.comp (T x).continuous) (funext h3)) v).symm

/-- **The intertwiners**: [an operator that intertwines the representations of two cocycles σ and
τ](hyp:hR) [is given by a bounded measurable field T with τ(x, y)T(x) = T(y)σ(x, y) almost
everywhere](goal). -/
theorem exists_field_of_intertwines (S : SignSystem G X N)
    {σ τ : UnitaryCocycle (OrbitPair G) μ H} {R : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (hR : ∀ k f, R (cocycleRep S σ k f) = cocycleRep S τ k (R f)) :
    ∃ (T : X → H →L[ℂ] H) (hT : IsBoundedField μ T), (∀ x, ‖T x‖ ≤ ‖R‖) ∧ fieldOperator hT = R ∧
      ∀ᵐ x ∂μ, ∀ y, OrbitPair G x y → ∀ v, τ.toFun x y (T x v) = T y (σ.toFun x y v) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable s := b.orthonormal.countable_index
  obtain ⟨T, hT, hTn, rfl⟩ := exists_field_of_commute_restriction b
    fun A hA f ↦ S.commute_restriction (fun n f ↦ by
      rw [← cocycleRep_inl S σ n f, hR, cocycleRep_inl S τ]) hA f
  exact ⟨T, hT, hTn, rfl, relation_of_intertwines S hT hR⟩

omit [IsFiniteMeasure μ] [CompleteSpace H] [Countable G] in
/-- [The operator of a bounded measurable field T with τ(x, y)T(x) = T(y)σ(x, y) almost
everywhere](hyp:h) [intertwines the representations of the cocycles](goal). -/
theorem fieldOperator_intertwines (S : SignSystem G X N) {σ τ : UnitaryCocycle (OrbitPair G) μ H}
    {T : X → H →L[ℂ] H} (hT : IsBoundedField μ T)
    (h : ∀ᵐ x ∂μ, ∀ y, OrbitPair G x y → ∀ v, τ.toFun x y (T x v) = T y (σ.toFun x y v))
    (k : N ⋊[S.act] G) (f : Lp H 2 μ) :
    fieldOperator hT (cocycleRep S σ k f) = cocycleRep S τ k (fieldOperator hT f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOperator hT (cocycleOperator S σ k.left k.right f),
    coeFn_cocycleOperator S σ k.left k.right f,
    coeFn_cocycleOperator S τ k.left k.right (fieldOperator hT f),
    ae_smul (coeFn_fieldOperator hT f) k.right⁻¹, ae_smul h k.right⁻¹] with x h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, h4, map_smul, h5 x ⟨k.right, smul_inv_smul _ _⟩]

/-- [The representation of an irreducible cocycle](hyp:hσ) [is irreducible](goal). -/
theorem cocycleRep_irreducible (S : SignSystem G X N) {σ : UnitaryCocycle (OrbitPair G) μ H}
    (hσ : σ.IsIrreducible) (V : Submodule ℂ (Lp H 2 μ)) (hV : IsClosed (V : Set (Lp H 2 μ)))
    (h : ∀ k, ∀ f ∈ V, cocycleRep S σ k f ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨T, hT, -, hTP, hT1⟩ := exists_field_of_intertwines S (R := V.starProjection)
    (starProjection_rep_apply (cocycleRep S σ) V h)
  obtain ⟨c, hc⟩ := hσ T hT hT1
  have h1 (f : Lp H 2 μ) : V.starProjection f = c • f := by
    rw [← hTP]
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldOperator hT f, Lp.coeFn_smul c f, hc] with x h2 h3 h4
    rw [h2, h3, h4, Pi.smul_apply]
  by_cases h2 : V = ⊥
  · exact .inl h2
  · right
    obtain ⟨f, hf, hf0⟩ := V.ne_bot_iff.mp h2
    have h3 : c = 1 := by
      have h4 := h1 f
      rw [Submodule.starProjection_eq_self_iff.mpr hf] at h4
      have h5 : (c - 1) • f = 0 := by rw [sub_smul, ← h4, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right hf0)
    refine Submodule.eq_top_iff'.mpr fun g ↦ Submodule.starProjection_eq_self_iff.mp ?_
    rw [h1, h3, one_smul]

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [Countable G]
  [IsFiniteMeasure μ] [CompleteSpace H] [SeparableSpace H] [Group G] in
/-- [A measurable field of unitary operators](hyp:hv) [is bounded and measurable](goal). -/
theorem isBoundedField_unitary {v : X → H ≃ₗᵢ[ℂ] H}
    (hv : ∀ w, StronglyMeasurable fun x ↦ v x w) :
    IsBoundedField μ fun x ↦ (v x).toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨hv, 1, .of_forall fun x ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]
    exact ((v x).norm_map w).le⟩

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] [Countable G]
  [Group G] in
/-- [A unitary operator that commutes with the restrictions to all measurable sets](hyp:hU) [is
given by a measurable field of unitary operators](goal). -/
theorem exists_unitary_field {U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ}
    (hU : ∀ (A : Set X) (hA : MeasurableSet A) (f : Lp H 2 μ),
      U (restriction H μ hA f) = restriction H μ hA (U f)) :
    ∃ v : X → (H ≃ₗᵢ[ℂ] H), (∀ w, StronglyMeasurable fun x ↦ v x w) ∧
      ∀ f : Lp H 2 μ, U f =ᵐ[μ] fun x ↦ v x (f x) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable s := b.orthonormal.countable_index
  let R : Lp H 2 μ →L[ℂ] Lp H 2 μ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let R' : Lp H 2 μ →L[ℂ] Lp H 2 μ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hRn : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact (U.norm_map f).le
  have hRn' : ‖R'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact (U.symm.norm_map f).le
  obtain ⟨T, hT, hTn, hTR⟩ := exists_field_of_commute_restriction b (S := R) hU
  obtain ⟨T', hT', hTn', hTR'⟩ := exists_field_of_commute_restriction b (S := R')
    fun A hA f ↦ U.injective (by
      change U (U.symm _) = U (restriction H μ hA (U.symm f))
      rw [hU, U.apply_symm_apply, U.apply_symm_apply])
  have h2 : ∀ᵐ x ∂μ, (T x).comp (T' x) = ContinuousLinearMap.id ℂ H := by
    refine ae_eq_of_fieldOperator_eq (hT.comp hT') (isBoundedField_const _) ?_
    ext1 f
    rw [fieldOperator_comp_apply hT hT', hTR, hTR']
    refine (U.apply_symm_apply f).trans (Lp.ext ?_)
    filter_upwards [coeFn_fieldOperator (isBoundedField_const (ContinuousLinearMap.id ℂ H)) f]
      with x hx
    exact hx.symm
  have h3 : ∀ᵐ x ∂μ, (T' x).comp (T x) = ContinuousLinearMap.id ℂ H := by
    refine ae_eq_of_fieldOperator_eq (hT'.comp hT) (isBoundedField_const _) ?_
    ext1 f
    rw [fieldOperator_comp_apply hT' hT, hTR, hTR']
    refine (U.symm_apply_apply f).trans (Lp.ext ?_)
    filter_upwards [coeFn_fieldOperator (isBoundedField_const (ContinuousLinearMap.id ℂ H)) f]
      with x hx
    exact hx.symm
  -- a measurable conull set on which T(x) is unitary
  let B : Set X := {x | ¬ ((T x).comp (T' x) = ContinuousLinearMap.id ℂ H ∧
    (T' x).comp (T x) = ContinuousLinearMap.id ℂ H)}
  have hB : μ B = 0 := ae_iff.mp (h2.and h3)
  let Z : Set X := (toMeasurable μ B)ᶜ
  have hZ : MeasurableSet Z := (measurableSet_toMeasurable _ _).compl
  have hZμ : ∀ᵐ x ∂μ, x ∈ Z := by
    rw [ae_iff]
    simp only [Z, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable, hB]
  have hZT {x : X} (hx : x ∈ Z) : (T x).comp (T' x) = ContinuousLinearMap.id ℂ H ∧
      (T' x).comp (T x) = ContinuousLinearMap.id ℂ H := by
    by_contra h4
    exact hx (subset_toMeasurable _ _ h4)
  have hZn {x : X} (hx : x ∈ Z) (w : H) : ‖T x w‖ = ‖w‖ := by
    refine le_antisymm ?_ ?_
    · exact ((T x).le_of_opNorm_le ((hTn x).trans hRn) w).trans_eq (one_mul _)
    · have h4 : T' x (T x w) = w := congrArg (fun A : H →L[ℂ] H ↦ A w) (hZT hx).2
      conv_lhs => rw [← h4]
      exact ((T' x).le_of_opNorm_le ((hTn' x).trans hRn') _).trans_eq (one_mul _)
  classical
  let v (x : X) : H ≃ₗᵢ[ℂ] H := if hx : x ∈ Z then
    LinearIsometryEquiv.ofSurjective ⟨(T x).toLinearMap, hZn hx⟩ fun w ↦
      ⟨T' x w, congrArg (fun A : H →L[ℂ] H ↦ A w) (hZT hx).1⟩
    else LinearIsometryEquiv.refl ℂ H
  have hv {x : X} (hx : x ∈ Z) (w : H) : v x w = T x w := by
    simp only [v, dif_pos hx]
    rfl
  refine ⟨v, fun w ↦ ?_, fun f ↦ ?_⟩
  · have h4 : (fun x ↦ v x w) = Z.piecewise (fun x ↦ T x w) fun _ ↦ w := by
      ext x
      by_cases hx : x ∈ Z
      · rw [Set.piecewise_eq_of_mem _ _ _ hx, hv hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        simp only [v, dif_neg hx]
        rfl
    rw [h4]
    exact (hT.measurable w).piecewise hZ stronglyMeasurable_const
  · have h4 : U f = fieldOperator hT f := by
      rw [hTR]
      rfl
    rw [h4]
    filter_upwards [coeFn_fieldOperator hT f, hZμ] with x h5 h6
    rw [h5, hv h6]

/-- [Two cocycles are equivalent if and only if their representations are unitarily
equivalent](goal). -/
theorem equivalent_iff_cocycleRep (S : SignSystem G X N) (σ τ : UnitaryCocycle (OrbitPair G) μ H) :
    σ.Equivalent τ ↔ ∃ U : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ,
      ∀ k f, U (cocycleRep S σ k f) = cocycleRep S τ k (U f) := by
  constructor
  · rintro ⟨v, hv, h⟩
    have hT := isBoundedField_unitary (μ := μ) hv
    have hv' : ∀ w, StronglyMeasurable fun x ↦ (v x).symm w := stronglyMeasurable_symm hv
    have hT' := isBoundedField_unitary (μ := μ) hv'
    refine ⟨LinearIsometryEquiv.ofSurjective ⟨(fieldOperator hT).toLinearMap,
      norm_fieldOperator_of_isometry hT (.of_forall fun x w ↦ (v x).norm_map w)⟩
        fun f ↦ ⟨fieldOperator hT' f, ?_⟩,
      fun k f ↦ fieldOperator_intertwines S hT h k f⟩
    change fieldOperator hT (fieldOperator hT' f) = f
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldOperator hT (fieldOperator hT' f), coeFn_fieldOperator hT' f]
      with x h2 h3
    rw [h2, h3]
    exact (v x).apply_symm_apply _
  · rintro ⟨U, hU⟩
    have h1 (A : Set X) (hA : MeasurableSet A) (f : Lp H 2 μ) :
        U (restriction H μ hA f) = restriction H μ hA (U f) :=
      S.commute_restriction (R := U.toContinuousLinearEquiv.toContinuousLinearMap) (fun n f ↦ by
        change U _ = signOperator S μ H n (U f)
        rw [← cocycleRep_inl S σ n f, hU, cocycleRep_inl S τ]) hA f
    obtain ⟨v, hv, hvU⟩ := exists_unitary_field h1
    have hT : IsBoundedField μ fun x ↦ (v x).toContinuousLinearEquiv.toContinuousLinearMap :=
      isBoundedField_unitary hv
    refine ⟨v, hv, relation_of_intertwines S hT fun k f ↦ ?_⟩
    have h2 (f : Lp H 2 μ) : fieldOperator hT f = U f := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldOperator hT f, hvU f] with x h3 h4
      rw [h3, h4]
      rfl
    rw [h2, h2, hU]

end Toolkit.Foundations.Operator.UnitaryCocycles
