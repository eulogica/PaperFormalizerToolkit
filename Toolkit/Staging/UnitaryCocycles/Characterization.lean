module

public import Toolkit.Staging.UnitaryCocycles.Intertwiners
public import Toolkit.Staging.UnitaryCocycles.FromRepresentation

/-!
# The representations that come from cocycles

Let G be a countable group with a measure-preserving Borel action on a standard Borel probability
space X, let N be a sign system for the action, and let H be a separable Hilbert space. A unitary
representation π of the semidirect product of N and G on L²(X, H) is the representation of a unitary
cocycle of the orbit equivalence relation if and only if N acts by multiplication with its
functions, and the operators π(g) and π(h) agree on constant functions at the points x with
g⁻¹x = h⁻¹x. The cocycle is irreducible if and only if the representation is.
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
  [IsFiniteMeasure μ]

/-- [The set of the points x with g⁻¹x = h⁻¹x](goal). -/
def agreeSet (X : Type u) [MulAction G X] (g h : G) : Set X := {x | g⁻¹ • x = h⁻¹ • x}

theorem measurableSet_agreeSet [StandardBorelSpace X] (g h : G) :
    MeasurableSet (agreeSet X g h) :=
  measurableSet_eq_fun (measurable_const_smul g⁻¹) (measurable_const_smul h⁻¹)

/-- [The conditions on a representation](goal) that say that it comes from a cocycle: N acts by
multiplication with its functions, and π(g) and π(h) agree on constant functions at the points x
with g⁻¹x = h⁻¹x. -/
structure IsCocycleRep [StandardBorelSpace X] (S : SignSystem G X N)
    (π : N ⋊[S.act] G →* (Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ)) : Prop where
  sign : ∀ n f, π (.inl n) f = signOperator S μ H n f
  agree : ∀ (g h : G) (v : H),
    restriction H μ (measurableSet_agreeSet g h) (π (.inr g) (Lp.constL 2 μ ℂ v)) =
      restriction H μ (measurableSet_agreeSet g h) (π (.inr h) (Lp.constL 2 μ ℂ v))

/-- [The representation of a cocycle satisfies the conditions](goal). -/
theorem isCocycleRep_cocycleRep [StandardBorelSpace X] (S : SignSystem G X N)
    (σ : UnitaryCocycle (OrbitPair G) μ H) : IsCocycleRep S (cocycleRep S σ) := by
  refine ⟨cocycleRep_inl S σ, fun g h v ↦ Lp.ext ?_⟩
  · have h0 := Lp.coeFn_const (p := 2) (μ := μ) v
    filter_upwards [coeFn_restriction (measurableSet_agreeSet g h)
        (cocycleRep S σ (.inr g) (Lp.constL 2 μ ℂ v)),
      coeFn_restriction (measurableSet_agreeSet g h)
        (cocycleRep S σ (.inr h) (Lp.constL 2 μ ℂ v)),
      coeFn_cocycleOperator S σ 1 g (Lp.constL 2 μ ℂ v),
      coeFn_cocycleOperator S σ 1 h (Lp.constL 2 μ ℂ v), ae_smul h0 g⁻¹, ae_smul h0 h⁻¹]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2]
    by_cases hx : x ∈ agreeSet X g h
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      refine h3.trans (Eq.trans ?_ h4.symm)
      have h7 : (Lp.constL 2 μ ℂ v : Lp H 2 μ) (g⁻¹ • x) = v := h5
      have h8 : (Lp.constL 2 μ ℂ v : Lp H 2 μ) (h⁻¹ • x) = v := h6
      have h9 : g⁻¹ • x = h⁻¹ • x := hx
      rw [h7, h8, h9]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- [A cocycle is irreducible if its representation is](hyp:h). -/
theorem isIrreducible_of_cocycleRep [CompleteSpace H] [Countable G] (S : SignSystem G X N)
    {σ : UnitaryCocycle (OrbitPair G) μ H}
    (h : ∀ V : Submodule ℂ (Lp H 2 μ), IsClosed (V : Set (Lp H 2 μ)) →
      (∀ k, ∀ f ∈ V, cocycleRep S σ k f ∈ V) → V = ⊥ ∨ V = ⊤) : σ.IsIrreducible := by
  intro T hT hσ
  have h1 (k : N ⋊[S.act] G) (f : Lp H 2 μ) := fieldOperator_intertwines S hT hσ k f
  by_cases h0 : Nontrivial (Lp H 2 μ)
  · obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute
      (fun k ↦ (cocycleRep S σ k).toContinuousLinearEquiv.toContinuousLinearMap) h
      (fun k ↦ ⟨k⁻¹, by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (LinearIsometryEquiv.adjoint_eq_symm (cocycleRep S σ k)).trans ?_
        ext1 f
        change (cocycleRep S σ k).symm f = cocycleRep S σ k⁻¹ f
        rw [map_inv]
        rfl⟩) (fieldOperator hT) fun k ↦ ContinuousLinearMap.ext fun f ↦ h1 k f
    refine ⟨c, ?_⟩
    have h2 : ∀ᵐ x ∂μ, T x = c • ContinuousLinearMap.id ℂ H := by
      refine ae_eq_of_fieldOperator_eq hT (isBoundedField_const _) ?_
      rw [hc]
      ext1 f
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldOperator (isBoundedField_const (c • ContinuousLinearMap.id ℂ H)) f,
        Lp.coeFn_smul c f] with x h3 h4
      exact h4.trans h3.symm
    filter_upwards [h2] with x hx v
    rw [hx]
    rfl
  · have := not_nontrivial_iff_subsingleton.mp h0
    refine ⟨0, ?_⟩
    have h2 : ∀ᵐ x ∂μ, T x = 0 :=
      ae_eq_of_fieldOperator_eq hT (isBoundedField_const 0) (Subsingleton.elim _ _)
    filter_upwards [h2] with x hx v
    rw [hx, zero_smul]
    rfl

/-- **The representations that come from cocycles**: [a representation of the semidirect product on
L²(X, H) that satisfies the two conditions](hyp:hπ) [is the representation of a unitary
cocycle](goal). -/
theorem exists_cocycle_of_isCocycleRep [StandardBorelSpace X] [CompleteSpace H] [Countable G]
    (S : SignSystem G X N) {π : N ⋊[S.act] G →* (Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ)}
    (hπ : IsCocycleRep S π) :
    ∃ σ : UnitaryCocycle (OrbitPair G) μ H, cocycleRep S σ = π := by
  classical
  -- the translation of functions
  let L (g : G) : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ := LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (g⁻¹ • ·) (measurePreserving_smul g⁻¹ μ)) fun f ↦
      ⟨Lp.compMeasurePreservingₗᵢ ℂ (g • ·) (measurePreserving_smul g μ) f, by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving (g • ·) (measurePreserving_smul g μ) f)
            (measurePreserving_smul g⁻¹ μ),
          ae_smul (Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g μ)) g⁻¹]
          with x h1 h2
        refine h1.trans (h2.trans ?_)
        change f (g • g⁻¹ • x) = f x
        rw [smul_inv_smul]⟩
  have hL (g : G) (f : Lp H 2 μ) : L g f =ᵐ[μ] fun x ↦ f (g⁻¹ • x) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g⁻¹ μ)
  have hLinv (g : G) (f : Lp H 2 μ) : L g (L g⁻¹ f) = f := by
    refine Lp.ext ?_
    filter_upwards [hL g (L g⁻¹ f), ae_smul (hL g⁻¹ f) g⁻¹] with x h1 h2
    rw [h1, h2, inv_inv, smul_inv_smul]
  have hLsign (g : G) (n : N) (f : Lp H 2 μ) :
      L g (signOperator S μ H n f) = signOperator S μ H (S.act g n) (L g f) := by
    refine Lp.ext ?_
    filter_upwards [hL g (signOperator S μ H n f), ae_smul (coeFn_signOperator S n f) g⁻¹,
      coeFn_signOperator S (S.act g n) (L g f), hL g f] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp only [SignSystem.scalar, S.sign_act]
  have hπsign (g : G) (n : N) (f : Lp H 2 μ) :
      π (.inr g) (signOperator S μ H n f) = signOperator S μ H (S.act g n) (π (.inr g) f) := by
    rw [← hπ.sign, ← hπ.sign, ← rep_mul_apply, ← rep_mul_apply]
    congr 2
    rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
  -- the operators P(g)L(g)⁻¹ are given by fields of unitary operators
  have hfield (g : G) : ∃ v : X → (H ≃ₗᵢ[ℂ] H), (∀ w, StronglyMeasurable fun x ↦ v x w) ∧
      ∀ f : Lp H 2 μ, π (.inr g) f =ᵐ[μ] fun x ↦ v x (f (g⁻¹ • x)) := by
    have h1 (A : Set X) (hA : MeasurableSet A) (f : Lp H 2 μ) :
        ((L g⁻¹).trans (π (.inr g))) (restriction H μ hA f) =
          restriction H μ hA (((L g⁻¹).trans (π (.inr g))) f) := by
      refine S.commute_restriction
        (R := ((L g⁻¹).trans (π (.inr g))).toContinuousLinearEquiv.toContinuousLinearMap)
        (fun n f ↦ ?_) hA f
      change π (.inr g) (L g⁻¹ (signOperator S μ H n f)) =
        signOperator S μ H n (π (.inr g) (L g⁻¹ f))
      rw [hLsign, hπsign, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        MulAut.one_apply]
    obtain ⟨v, hv, h2⟩ := exists_unitary_field h1
    refine ⟨v, hv, fun f ↦ ?_⟩
    have h3 := h2 (L g f)
    have h4 : L g⁻¹ (L g f) = f := by
      have h5 := hLinv g⁻¹ f
      rwa [inv_inv] at h5
    filter_upwards [h3, hL g f] with x h5 h6
    rw [← h6, ← h5]
    change _ = (π (.inr g) (L g⁻¹ (L g f)) : Lp H 2 μ) x
    rw [h4]
  choose v hv hvπ using hfield
  obtain ⟨d, hd⟩ := exists_dense_seq H
  have hext {A B : H ≃ₗᵢ[ℂ] H} (h : ∀ i, A (d i) = B (d i)) (w : H) : A w = B w :=
    congrFun (hd.equalizer A.continuous B.continuous (funext h)) w
  have hconst (g : G) (w : H) : ∀ᵐ x ∂μ,
      (π (.inr g) (Lp.constL 2 μ ℂ w) : Lp H 2 μ) x = v g x w := by
    filter_upwards [hvπ g (Lp.constL 2 μ ℂ w),
      ae_smul (Lp.coeFn_const (p := 2) (μ := μ) w) g⁻¹] with x h1 h2
    have h3 : (Lp.constL 2 μ ℂ w : Lp H 2 μ) (g⁻¹ • x) = w := h2
    rw [h1, h3]
  -- the relations between the fields
  have hmul (g h : G) : ∀ᵐ x ∂μ, ∀ w, v (g * h) x w = v g x (v h (g⁻¹ • x) w) := by
    have h1 : ∀ᵐ x ∂μ, ∀ i, v (g * h) x (d i) = v g x (v h (g⁻¹ • x) (d i)) :=
      ae_all_iff.mpr fun i ↦ by
        have h2 : π (.inr (g * h)) (Lp.constL 2 μ ℂ (d i)) =
            π (.inr g) (π (.inr h) (Lp.constL 2 μ ℂ (d i))) := by
          rw [map_mul, rep_mul_apply]
        filter_upwards [hconst (g * h) (d i), hvπ g (π (.inr h) (Lp.constL 2 μ ℂ (d i))),
          ae_smul (hconst h (d i)) g⁻¹] with x h3 h4 h5
        rw [← h3, h2, h4, h5]
    filter_upwards [h1] with x hx w
    exact hext (A := v (g * h) x) (B := (v h (g⁻¹ • x)).trans (v g x)) hx w
  have hagree (g h : G) : ∀ᵐ x ∂μ, g⁻¹ • x = h⁻¹ • x → ∀ w, v g x w = v h x w := by
    have h1 : ∀ᵐ x ∂μ, ∀ i, g⁻¹ • x = h⁻¹ • x → v g x (d i) = v h x (d i) :=
      ae_all_iff.mpr fun i ↦ by
        have h2 := hπ.agree g h (d i)
        filter_upwards [hconst g (d i), hconst h (d i),
          coeFn_restriction (measurableSet_agreeSet g h) (π (.inr g) (Lp.constL 2 μ ℂ (d i))),
          coeFn_restriction (measurableSet_agreeSet g h) (π (.inr h) (Lp.constL 2 μ ℂ (d i)))]
          with x h3 h4 h5 h6 hx
        have hx' : x ∈ agreeSet X g h := hx
        rw [h2, h6, Set.indicator_of_mem hx', Set.indicator_of_mem hx', h3, h4] at h5
        exact h5.symm
    filter_upwards [h1] with x hx hx' w
    exact hext (fun i ↦ hx i hx') w
  -- a conull invariant Borel set on which the relations hold
  let Q (x : X) : Prop := (∀ g h w, v (g * h) x w = v g x (v h (g⁻¹ • x) w)) ∧
    ∀ g h : G, g⁻¹ • x = h⁻¹ • x → ∀ w, v g x w = v h x w
  have hQ : ∀ᵐ x ∂μ, Q x := (ae_all_iff.mpr fun g ↦ ae_all_iff.mpr (hmul g)).and
    (ae_all_iff.mpr fun g ↦ ae_all_iff.mpr (hagree g))
  let Z : Set X := (toMeasurable μ {x | ¬ Q x})ᶜ
  have hZm : MeasurableSet Z := (measurableSet_toMeasurable _ _).compl
  have hZ : ∀ᵐ x ∂μ, x ∈ Z := by
    rw [ae_iff]
    simp only [Z, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact ae_iff.mp hQ
  have hZQ {x : X} (hx : x ∈ Z) : Q x := by
    by_contra h1
    exact hx (subset_toMeasurable _ _ h1)
  let C : Set X := ⋂ g : G, (g • ·) ⁻¹' Z
  have hCae : ∀ᵐ x ∂μ, x ∈ C := by
    filter_upwards [ae_all_iff.mpr fun g : G ↦ ae_smul hZ g] with x hx
    exact Set.mem_iInter.mpr hx
  have hCsmul (x : X) (g : G) (hx : x ∈ C) : g • x ∈ C := Set.mem_iInter.mpr fun h ↦ by
    have h1 := Set.mem_iInter.mp hx (h * g)
    change h • g • x ∈ Z
    rw [← mul_smul]
    exact h1
  have hCQ {x : X} (hx : x ∈ C) : Q x := by
    have h1 : (1 : G) • x ∈ Z := Set.mem_iInter.mp hx 1
    rw [one_smul] at h1
    exact hZQ h1
  -- the cocycle
  have hself (x : X) (hx : x ∈ C) (g : G) (y : X) (hg : g • y = x) (w : H) :
      v (orbitSelector G y x) x w = v g x w := by
    refine (hCQ hx).2 _ _ ?_ w
    have h1 : orbitSelector G y x • y = x := orbitSelector_smul ⟨g, hg⟩
    rw [inv_smul_eq_iff.mpr h1.symm, inv_smul_eq_iff.mpr hg.symm]
  let σ : UnitaryCocycle (OrbitPair G) μ H :=
    { toFun := fun x y ↦ v (orbitSelector G x y) y
      measurable' := fun w ↦ by
        let _ : MeasurableSpace G := ⊤
        have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
        have h1 : StronglyMeasurable fun p : G × X ↦ v p.1 p.2 w := by
          let _ : MeasurableSpace H := borel H
          have : BorelSpace H := ⟨rfl⟩
          have := UniformSpace.secondCountable_of_separable H
          exact (measurable_from_prod_countable_right
            fun g ↦ (hv g w).measurable).stronglyMeasurable
        exact h1.comp_measurable (measurable_orbitSelector.prodMk
          (measurable_snd.comp measurable_subtype_coe))
      cocycle' := by
        refine ⟨C, MeasurableSet.iInter fun g ↦ measurable_const_smul g hZm, ?_, ?_, ?_⟩
        · exact ae_iff.mp hCae
        · rintro x _ ⟨g, rfl⟩
          refine ⟨hCsmul x g, fun h1 ↦ ?_⟩
          have h2 := hCsmul _ g⁻¹ h1
          rwa [inv_smul_smul] at h2
        · rintro x hx _ _ ⟨g, rfl⟩ ⟨h, rfl⟩ w
          have h1 := hCsmul x g hx
          have h2 := hCsmul _ h h1
          rw [hself _ h2 (h * g) x (mul_smul h g x), hself _ h2 h _ rfl, hself _ h1 g x rfl,
            (hCQ h2).1 h g w, inv_smul_smul] }
  refine ⟨σ, MonoidHom.ext fun k ↦ LinearIsometryEquiv.ext fun f ↦ ?_⟩
  have h1 : π k f = signOperator S μ H k.left (π (.inr k.right) f) := by
    rw [← hπ.sign, ← rep_mul_apply, SemidirectProduct.inl_left_mul_inr_right]
  rw [h1]
  refine Lp.ext ?_
  filter_upwards [coeFn_cocycleOperator S σ k.left k.right f,
    coeFn_signOperator S k.left (π (.inr k.right) f), hvπ k.right f, hCae] with x h2 h3 h4 h5
  refine h2.trans (Eq.trans ?_ h3.symm)
  rw [h4]
  exact congrArg _ (hself x h5 k.right _ (smul_inv_smul _ _) _)

end Toolkit.Foundations.Operator.UnitaryCocycles
