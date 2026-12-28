module

public import Papers.PedersenFellMooreRanks.Helpers.CommutatorRigidity
public import Papers.PedersenFellMooreRanks.Helpers.MooreConjugacyClasses
public import Papers.PedersenFellMooreRanks.Helpers.CitedMoore
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CompactCommutatorClosure
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.DenseCompactEmbedding
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.RelativelyCompactConjugacy

/-!
# Moore groups have subgroups of finite index with compact commutator closure

Let G be a locally compact group whose irreducible unitary representations have finite dimension.
We show that G has a subgroup of finite index whose commutator subgroup has compact closure. This is
the main step in Robertson's structure theorem for these groups.

* If all commutators of G lie in a compact set, then the commutator subgroup has compact closure.
  On this compact set the representations near a representation π₀ of locally maximal dimension are
  close to π₀, and by rigidity they are close to π₀ on the commutator subgroup. Since the image of
  the commutator subgroup under π₀ is covered by finitely many small balls, finitely many translates
  of a set on which the regular representation hardly moves a fixed vector cover the commutator
  subgroup, and such a set is relatively compact.
* The elements with relatively compact conjugacy class form an open subgroup of finite index, and a
  subgroup of finite index in it has its commutators in a compact set.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace commutatorElement Pointwise
open Toolkit.Tricks.Topology (relativelyCompactConjugacySubgroup)

section Span

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- [The operators of a finite-dimensional irreducible unitary representation](hyp:π) [span all
operators on its space](goal) (Burnside's theorem). -/
theorem mem_span_range_op (π : GroupIrreducibleRepresentation G) [FiniteDimensional ℂ π.1.H]
    (T : π.1.H →L[ℂ] π.1.H) : T ∈ Submodule.span ℂ (range π.1.op) := by
  let ψ : G →* Module.End ℂ π.1.H :=
    { toFun := fun g ↦ (π.1.op g).toLinearMap
      map_one' := by rw [π.1.map_one]; rfl
      map_mul' := fun g h ↦ by rw [π.1.map_mul]; rfl }
  let R : Subalgebra ℂ (Module.End ℂ π.1.H) := Algebra.adjoin ℂ (range ψ)
  have hR (r : R) : (r : Module.End ℂ π.1.H) ∈ Submodule.span ℂ (range ψ) := by
    have h1 := r.2
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange,
      Submonoid.closure_eq, MonoidHom.coe_mrange] at h1
    exact h1
  have hnt : Nontrivial π.1.H := π.2.1
  have : IsSimpleModule R π.1.H := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun W ↦ ?_ }
    have h1 := π.2.2 (W.restrictScalars ℂ) (Submodule.closed_of_finiteDimensional _)
      fun g x hx ↦ W.smul_mem (⟨ψ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : R) hx
    refine h1.imp (fun h ↦ ?_) fun h ↦ ?_
    · exact (Submodule.restrictScalars_eq_bot_iff ℂ R π.1.H).mp h
    · exact (Submodule.restrictScalars_eq_top_iff ℂ R π.1.H).mp h
  obtain ⟨r, hr⟩ := LiminaryCharacterization20261113.finiteDimensional_simple_action_surjective
    (R := R) T.toLinearMap
  have h2 : (r : Module.End ℂ π.1.H) = T.toLinearMap := LinearMap.ext hr
  have h3 := hR r
  rw [h2] at h3
  let e : (π.1.H →ₗ[ℂ] π.1.H) ≃ₗ[ℂ] (π.1.H →L[ℂ] π.1.H) := LinearMap.toContinuousLinearMap
  have h4 := Submodule.mem_map_of_mem (f := e.toLinearMap) h3
  rw [Submodule.map_span, ← range_comp] at h4
  exact h4

end Span

section CompactCommutators

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- [If all commutators of a locally compact group G lie in a compact set K](hyp:hK,hcomm) and [the
irreducible unitary representations of G have finite dimension](hyp:hMoore), then [the commutator
subgroup of G has compact closure](goal). -/
theorem isCompact_closure_commutator_of_isCompact (hMoore : IsMooreGroup G) {K : Set G}
    (hK : IsCompact K) (hcomm : ∀ g x : G, ⁅g, x⁆ ∈ K) :
    IsCompact (closure (commutator G : Set G)) := by
  classical
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let lam := regularRepresentation G
  have : Nontrivial lam.H := nontrivial_regularRepresentation G
  obtain ⟨π₀, -, hframe⟩ := exists_group_frame hMoore lam
  have hfd₀ : FiniteDimensional ℂ π₀.1.H := hMoore π₀
  have hnt₀ : Nontrivial π₀.1.H := π₀.2.1
  let S₀ : G →* (π₀.1.H →L[ℂ] π₀.1.H) :=
    { toFun := π₀.1.op, map_one' := π₀.1.map_one, map_mul' := π₀.1.map_mul }
  obtain ⟨ε, hε, F, hF⟩ := exists_commutator_rigidity S₀ (norm_op_apply π₀.1)
    (mem_span_range_op π₀) (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨a, ha, h1⟩ := hframe (K ∪ F) (hK.union F.finite_toSet.isCompact) ∅ ε hε
  -- The good representations are uniformly close to π₀ on the commutator subgroup.
  have hclose (σ : GroupIrreducibleRepresentation G) (hσ : KernelLE lam σ.1)
      (hσa : integratedForm G σ.1 a ≠ 0) : ∃ U : π₀.1.H ≃ₗᵢ[ℂ] σ.1.H, ∀ h ∈ commutator G, ∀ v,
        ‖σ.1.op h (U v) - U (π₀.1.op h v)‖ ≤ 1 / 8 * ‖v‖ := by
    obtain ⟨U, -, hU⟩ := h1 σ hσ hσa
    let S : G →* (π₀.1.H →L[ℂ] π₀.1.H) :=
      { toFun := fun g ↦ (U.symm.toContinuousLinearEquiv : σ.1.H →L[ℂ] π₀.1.H) ∘L
          σ.1.op g ∘L (U.toContinuousLinearEquiv : π₀.1.H →L[ℂ] σ.1.H)
        map_one' := ContinuousLinearMap.ext fun v ↦ by
          change U.symm (σ.1.op 1 (U v)) = v
          rw [σ.1.map_one, one_apply_eq_self, U.symm_apply_apply]
        map_mul' := fun g h ↦ ContinuousLinearMap.ext fun v ↦ by
          change U.symm (σ.1.op (g * h) (U v)) = U.symm (σ.1.op g (U (U.symm (σ.1.op h (U v)))))
          rw [U.apply_symm_apply, op_mul_apply] }
    have hS (g v) : U (S g v) = σ.1.op g (U v) := U.apply_symm_apply _
    have hSn (g v) : ‖S g v‖ = ‖v‖ := by rw [← U.norm_map, hS, norm_op_apply, U.norm_map]
    have hdiff (g v) : ‖(S g - S₀ g) v‖ = ‖σ.1.op g (U v) - U (π₀.1.op g v)‖ := by
      rw [← U.norm_map, sub_apply, map_sub, hS]
      rfl
    have hQ (q) (hq : q ∈ K ∪ F) : ‖S q - S₀ q‖ ≤ ε :=
      ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ by rw [hdiff]; exact hU q hq v
    refine ⟨U, fun h hh v ↦ ?_⟩
    rw [← hdiff]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hF S hSn (fun g x ↦ hQ _ (.inl (hcomm g x))) (fun q hq ↦ hQ q (.inr hq)) h hh)
      (norm_nonneg v))
  obtain ⟨f, hf⟩ : ∃ f, integratedForm G lam a f ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (ContinuousLinearMap.ext h)
  set ξ := integratedForm G lam a f with hξ
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hf
  -- Two elements of the commutator subgroup with close images under π₀.
  have hmove (g h : G) (hg : g ∈ commutator G) (hh : h ∈ commutator G)
      (hgh : ‖S₀ g - S₀ h‖ ≤ 1 / 8) : ‖lam.op (h⁻¹ * g) ξ - ξ‖ ≤ 1 / 2 * ‖ξ‖ := by
    refine norm_multiplier_le lam a (m := fun σ ↦ σ.op (h⁻¹ * g) - 1) (m' := fun _ ↦ 1)
      ((IsGroupMultiplier.of_group _).sub .one) .one (by norm_num) (fun σ hσ hσa w ↦ ?_) f
    obtain ⟨U, hU⟩ := hclose σ hσ hσa
    obtain ⟨v, rfl⟩ := U.surjective w
    have h2 : ‖(σ.1.op (h⁻¹ * g) - 1) (U v)‖ = ‖σ.1.op g (U v) - σ.1.op h (U v)‖ := by
      rw [← norm_op_apply σ.1 h, sub_apply, map_sub, op_mul_apply, op_op_inv_apply,
        one_apply_eq_self]
    have h3 : σ.1.op g (U v) - σ.1.op h (U v) = (σ.1.op g (U v) - U (π₀.1.op g v)) +
        U ((S₀ g - S₀ h) v) - (σ.1.op h (U v) - U (π₀.1.op h v)) := by
      have h4 : (S₀ g - S₀ h) v = π₀.1.op g v - π₀.1.op h v := rfl
      rw [h4, map_sub]
      abel
    have h5 : ‖(S₀ g - S₀ h) v‖ ≤ 1 / 8 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgh (norm_nonneg v))
    rw [h2, h3, one_apply_eq_self, U.norm_map]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hU g hg v) ((U.norm_map _).trans_le h5))) (hU h hh v)).trans ?_)
    have := norm_nonneg v
    linarith
  -- The image of the commutator subgroup under π₀ is covered by finitely many small balls.
  have : ProperSpace (π₀.1.H →L[ℂ] π₀.1.H) := FiniteDimensional.proper ℂ _
  have htb : TotallyBounded (S₀ '' (commutator G : Set G)) := by
    refine (isCompact_closedBall (0 : π₀.1.H →L[ℂ] π₀.1.H) 1).totallyBounded.subset ?_
    rintro _ ⟨g, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    exact (norm_op_apply π₀.1 g v).le
  obtain ⟨t, ht, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb (1 / 8) (by norm_num)
  obtain ⟨Q, hQ, hQlt⟩ := exists_isCompact_regular_coefficient_lt ξ ξ
    (show 0 < 1 / 2 * ‖ξ‖ ^ 2 by positivity)
  choose! p hp hpt using fun x (hx : x ∈ t) ↦ ht hx
  have hcomp : IsCompact (⋃ x ∈ t, (fun g ↦ p x * g) '' Q) :=
    htfin.isCompact_biUnion fun x _ ↦ hQ.image (continuous_const_mul _)
  refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg ↦ ?_) hcomp.isClosed)
  obtain ⟨x, hx, hgx⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hg))
  rw [Metric.mem_ball, dist_eq_norm] at hgx
  refine mem_iUnion₂.mpr ⟨x, hx, (p x)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  by_contra hgQ
  have h2 := hmove g (p x) hg (hp x hx) (by rw [hpt x hx]; exact hgx.le)
  have h3 := hQlt _ hgQ
  have h4 : ⟪lam.op ((p x)⁻¹ * g) ξ - ξ, ξ⟫_ℂ + ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
      ⟪lam.op ((p x)⁻¹ * g) ξ, ξ⟫_ℂ := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K]
    simp
  have h5 : ‖⟪lam.op ((p x)⁻¹ * g) ξ - ξ, ξ⟫_ℂ‖ ≤ 1 / 2 * ‖ξ‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hξ0.le
  have h6 := norm_sub_norm_le (((‖ξ‖ ^ 2 : ℝ) : ℂ)) (-⟪lam.op ((p x)⁻¹ * g) ξ - ξ, ξ⟫_ℂ)
  rw [sub_neg_eq_add, add_comm, h4, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h6
  linarith

end CompactCommutators

section FiniteIndex

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- [If no L + 1 conjugates of an element a are pairwise separated by a compact set K₀](hyp:hK₀,h),
then [the conjugacy class of a has compact closure](goal). -/
lemma isCompact_closure_conjugates_of_not_separates [T2Space G] {K₀ : Set G} (hK₀ : IsCompact K₀)
    {L : ℕ} {a : G} (h : ∀ t : Finset G, t.card = L + 1 → ¬ SeparatesConjugates K₀ a t) :
    IsCompact (closure (range fun x : G ↦ x * a * x⁻¹)) := by
  let K : Set G := K₀ ∪ K₀⁻¹ ∪ {1}
  have hK : IsCompact K := (hK₀.union hK₀.inv).union isCompact_singleton
  obtain ⟨s, hs, hsep⟩ | ⟨s, -, hs⟩ := exists_separated_or_cover
    (R := fun g c : G ↦ g * a * g⁻¹ * (c * a * c⁻¹)⁻¹ ∈ K) (fun x y hxy ↦ by
      have h1 : y * a * y⁻¹ * (x * a * x⁻¹)⁻¹ = (x * a * x⁻¹ * (y * a * y⁻¹)⁻¹)⁻¹ := by group
      rw [h1]
      rcases hxy with (h2 | h2) | h2
      · exact .inl (.inr (by rwa [Set.mem_inv, inv_inv]))
      · exact .inl (.inl h2)
      · exact .inr (by rw [mem_singleton_iff.mp h2, inv_one]; rfl))
    (fun x ↦ .inr (mul_inv_cancel _)) L
  · exact (h s hs fun c hc d hd hcd h1 ↦ hsep c hc d hd hcd (.inl (.inl h1))).elim
  · have hcomp : IsCompact (⋃ c ∈ s, (fun k ↦ k * (c * a * c⁻¹)) '' K) :=
      s.isCompact_biUnion fun c _ ↦ hK.image (continuous_mul_const _)
    refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp.isClosed)
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc, h1⟩ := hs x
    exact mem_iUnion₂.mpr ⟨c, hc, _, h1, inv_mul_cancel_right _ _⟩

variable [LocallyCompactSpace G] [T2Space G]

/-- In [a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) [the elements with relatively compact conjugacy class form an open
subgroup](goal). -/
theorem isOpen_relativelyCompactConjugacySubgroup (hMoore : IsMooreGroup G) :
    IsOpen (relativelyCompactConjugacySubgroup G : Set G) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨U, hU⟩ := exists_isBoundedInvariantNhd_of_isMoore hMoore
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset hU.mem_nhds fun x hx ↦ ?_)
  refine hU.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨g, rfl⟩
  exact hU.conj_mem g x hx

/-- In [a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) [the elements with relatively compact conjugacy class form a subgroup of
finite index](goal). -/
theorem finiteIndex_relativelyCompactConjugacySubgroup (hMoore : IsMooreGroup G) :
    (relativelyCompactConjugacySubgroup G).FiniteIndex := by
  classical
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨K₀, r, L, hK₀, h⟩ := exists_isCompact_not_separatesConjugates hMoore
  have : Finite (G ⧸ relativelyCompactConjugacySubgroup G) := by
    by_contra hinf
    have : Infinite (G ⧸ relativelyCompactConjugacySubgroup G) := not_finite_iff_infinite.mp hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (G ⧸ relativelyCompactConjugacySubgroup G) r
    obtain ⟨x, hx, y, hy, hxy, h1⟩ := h (s.image Quotient.out)
      ((Finset.card_image_of_injective _ Quotient.out_injective).trans hs)
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    have h2 : p.out⁻¹ * q.out ∈ relativelyCompactConjugacySubgroup G :=
      isCompact_closure_conjugates_of_not_separates hK₀ h1
    have h3 := QuotientGroup.eq.mpr h2
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
    exact hxy (congrArg _ h3)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Let [G be a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) and [in which every conjugacy class is relatively compact](hyp:hFC). [Then G
has a closed subgroup of finite index whose commutator subgroup has compact closure](goal). -/
theorem exists_finiteIndex_isCompact_commutator_of_fc (hMoore : IsMooreGroup G)
    (hFC : ∀ a : G, IsCompact (closure (range fun x : G ↦ x * a * x⁻¹))) :
    ∃ M : Subgroup G, IsClosed (M : Set G) ∧ M.FiniteIndex ∧
      IsCompact (closure (commutator M : Set M)) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨U, hU⟩ := exists_isBoundedInvariantNhd_of_isMoore hMoore
  obtain ⟨K₀, r, L, hK₀, h⟩ := exists_isCompact_not_separatesConjugates hMoore
  obtain ⟨N, C, hN, hC, hcomm⟩ := exists_subgroup_commutators_of_not_separates hFC hU hK₀ h
  let M : Subgroup G := N.topologicalClosure
  have hMc : IsClosed (M : Set G) := N.isClosed_topologicalClosure
  have hMf : M.FiniteIndex := Subgroup.finiteIndex_of_le N.le_topologicalClosure
  have hMo : IsOpen (M : Set G) := M.isOpen_of_isClosed_of_finiteIndex hMc
  have hemb : Topology.IsClosedEmbedding (Subtype.val : M → G) := hMc.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace M := hemb.locallyCompactSpace
  refine ⟨M, hMc, hMf, ?_⟩
  refine isCompact_closure_commutator_of_isCompact (mooreFiniteIndexStatement G hMoore M hMo hMf)
    (hemb.isCompact_preimage hC) fun g x ↦ ?_
  have h1 : (M : Set G) ⊆ (fun x : G ↦ (g : G) * x * (g : G)⁻¹ * x⁻¹) ⁻¹' closure C :=
    closure_minimal (fun y hy ↦ subset_closure (hcomm g y hy))
      (isClosed_closure.preimage (by fun_prop))
  exact h1 x.2

/-- [A locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) [has a closed normal subgroup of finite index whose commutator subgroup has
compact closure](goal). -/
theorem exists_closed_normal_finiteIndex_isCompact_commutator (hMoore : IsMooreGroup G) :
    ∃ N : Subgroup G, IsClosed (N : Set G) ∧ N.Normal ∧ N.FiniteIndex ∧
      IsCompact (closure (commutator N : Set N)) := by
  let F : Subgroup G := relativelyCompactConjugacySubgroup G
  have hFo : IsOpen (F : Set G) := isOpen_relativelyCompactConjugacySubgroup hMoore
  have hFf : F.FiniteIndex := finiteIndex_relativelyCompactConjugacySubgroup hMoore
  have hFc : IsClosed (F : Set G) := F.isClosed_of_isOpen hFo
  have hFemb : Topology.IsClosedEmbedding (Subtype.val : F → G) := hFc.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace F := hFemb.locallyCompactSpace
  obtain ⟨M, hMc, hMf, hMcomm⟩ := exists_finiteIndex_isCompact_commutator_of_fc
    (mooreFiniteIndexStatement G hMoore F hFo hFf) fun a ↦ by
      refine (hFemb.isCompact_preimage a.2).of_isClosed_subset isClosed_closure
        (closure_minimal ?_ (isClosed_closure.preimage continuous_subtype_val))
      rintro _ ⟨x, rfl⟩
      exact subset_closure ⟨(x : G), rfl⟩
  -- The subgroup M of F as a subgroup of G, and its normal core.
  let M' : Subgroup G := M.map F.subtype
  have hM'f : M'.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hMf.index_ne_zero hFf.index_ne_zero⟩
  have hM'c : IsClosed (M' : Set G) := hFemb.isClosedMap _ hMc
  let N : Subgroup G := M'.normalCore
  have hNc : IsClosed (N : Set G) := by
    have h2 : (N : Set G) = ⋂ b : G, (fun a ↦ b * a * b⁻¹) ⁻¹' (M' : Set G) := by
      ext a
      exact ⟨fun h ↦ mem_iInter.mpr h, fun h ↦ mem_iInter.mp h⟩
    rw [h2]
    exact isClosed_iInter fun b ↦ hM'c.preimage (by fun_prop)
  have hNM (x : N) : ∃ m : M, ((m : F) : G) = x := by
    obtain ⟨m, hm, hmx⟩ := M'.normalCore_le x.2
    exact ⟨⟨m, hm⟩, hmx⟩
  choose j hj using hNM
  have hj' : Topology.IsClosedEmbedding j := by
    have h1 : Topology.IsClosedEmbedding fun m : M ↦ ((m : F) : G) :=
      hFemb.comp hMc.isClosedEmbedding_subtypeVal
    have h2 : (fun m : M ↦ ((m : F) : G)) ∘ j = Subtype.val := funext hj
    exact (h1.isEmbedding.of_comp_iff.mp (h2 ▸ hNc.isClosedEmbedding_subtypeVal.isEmbedding)) |>
      fun h3 ↦ ⟨h3, by
        have h4 : range j = (fun m : M ↦ ((m : F) : G)) ⁻¹' (N : Set G) := by
          ext m
          refine ⟨?_, fun hm ↦ ⟨⟨_, hm⟩, h1.injective (hj _)⟩⟩
          rintro ⟨x, rfl⟩
          rw [mem_preimage, hj]
          exact x.2
        rw [h4]
        exact hNc.preimage h1.continuous⟩
  refine ⟨N, hNc, M'.normalCore_normal, inferInstance, ?_⟩
  let J : N →* M :=
    { toFun := j
      map_one' := Subtype.ext (Subtype.ext (hj 1))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (by
        change (((j (x * y) : M) : F) : G) = ((j x : F) : G) * ((j y : F) : G)
        rw [hj, hj, hj]
        rfl)) }
  refine (hj'.isCompact_preimage hMcomm).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ subset_closure ?_) (isClosed_closure.preimage hj'.continuous))
  have h1 : J x ∈ (commutator N).map J := Subgroup.mem_map_of_mem J hx
  exact Subgroup.commutator_mono le_top le_top (Subgroup.map_commutator _ _ J ▸ h1)

end FiniteIndex

end Papers.PedersenFellMooreRanks
