module

public import Papers.LiminaryCharacterization20261113.Helpers.OperatorTrace
public import Papers.LiminaryCharacterization20261113.Helpers.VectorStateApproximation

/-!
# The trace estimate for limits in the spectrum

The estimate of R. J. Archbold and D. W. B. Somerset, *Transition probabilities and trace functions
for C*-algebras*, Math. Scand. 73 (1993), Theorem 2.4: if a net in the spectrum of a C*-algebra
converges to several points at once, then the sum of the traces of a positive element at these
points is at most the lower limit of its traces along the net.

The proof approximates a vector state at each limit by vector states along the net. Along an
ultrafilter, the inner products of the orbits converge; for two different limits the limiting form
is given by an intertwiner of inequivalent irreducible representations, which vanishes by Schur's
lemma. The orbits of an orthonormal family at the limits therefore stay nearly orthonormal, and the
trace bound for nearly orthonormal families gives the estimate.
-/

@[expose] public section

open Set Filter
open scoped CStarAlgebra NNReal ENNReal Topology ComplexOrder InnerProductSpace

universe u v w x

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- A form `B` on an algebra that is conjugate linear in the first variable, linear in the second
and bounded by the norms of two dense linear maps `p` and `q` is given by a bounded operator. -/
lemma exists_operator_of_bounded_form {M : Type*} [AddCommGroup M] [Module ℂ M]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (p : M →ₗ[ℂ] H) (hp : DenseRange p) (q : M →ₗ[ℂ] K) (hq : DenseRange q) (B : M → M → ℂ)
    (hadd₁ : ∀ x x' y, B (x + x') y = B x y + B x' y)
    (hsmul₁ : ∀ (c : ℂ) x y, B (c • x) y = starRingEnd ℂ c * B x y)
    (hadd₂ : ∀ x y y', B x (y + y') = B x y + B x y')
    (hsmul₂ : ∀ (c : ℂ) x y, B x (c • y) = c * B x y)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖p x‖ * ‖q y‖) :
    ∃ V : K →L[ℂ] H, ∀ x y, ⟪p x, V (q y)⟫_ℂ = B x y := by
  -- For fixed `y`, the form is given by a vector.
  have hvec (y : M) : ∃ h : H, ‖h‖ ≤ ‖q y‖ ∧ ∀ x, ⟪p x, h⟫_ℂ = B x y := by
    let L : M →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ starRingEnd ℂ (B x y)
        map_add' := fun x x' ↦ by rw [hadd₁, map_add]
        map_smul' := fun c x ↦ by rw [hsmul₁, map_mul, Complex.conj_conj]; rfl }
    have hL (x : M) : ‖L x‖ ≤ ‖q y‖ * ‖p x‖ := by
      change ‖starRingEnd ℂ (B x y)‖ ≤ _
      rw [RCLike.norm_conj, mul_comm]
      exact hB x y
    let G : StrongDual ℂ H := L.extendOfNorm p
    refine ⟨(InnerProductSpace.toDual ℂ H).symm G, ?_, fun x ↦ ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.opNorm_extendOfNorm_le hp (norm_nonneg _) hL
    · have h1 : G (p x) = starRingEnd ℂ (B x y) := LinearMap.extendOfNorm_eq hp ⟨_, hL⟩ x
      rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, h1, Complex.conj_conj]
  choose h hnorm hh using hvec
  have hext {a b : H} (hab : ∀ x, ⟪p x, a⟫_ℂ = ⟪p x, b⟫_ℂ) : a = b := by
    refine ext_inner_left ℂ fun z ↦ ?_
    exact hp.induction_on (p := fun z ↦ ⟪z, a⟫_ℂ = ⟪z, b⟫_ℂ) z
      (isClosed_eq (by fun_prop) (by fun_prop)) hab
  let R : M →ₗ[ℂ] H :=
    { toFun := h
      map_add' := fun y y' ↦ hext fun x ↦ by rw [inner_add_right, hh, hh, hh, hadd₂]
      map_smul' := fun c y ↦ hext fun x ↦ by
        rw [RingHom.id_apply, inner_smul_right, hh, hh, hsmul₂] }
  have hR (y : M) : ‖R y‖ ≤ 1 * ‖q y‖ := by
    rw [one_mul]
    exact hnorm y
  refine ⟨R.extendOfNorm q, fun x y ↦ ?_⟩
  have h1 : R.extendOfNorm q (q y) = R y := LinearMap.extendOfNorm_eq hq ⟨1, hR⟩ y
  rw [h1]
  exact hh y x

namespace HilbertRepresentation

/-- The orbit map of a nonzero vector of an irreducible representation has dense range. -/
lemma denseRange_orbitLinearMap (π : HilbertRepresentation.{u, v} A) {ξ : π.H} (hξ : ξ ≠ 0) :
    DenseRange (KernelModelPrototype.orbitLinearMap π ξ) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact (Submodule.dense_iff_topologicalClosure_eq_top).2
    (KernelModelPrototype.orbitRange_topologicalClosure_eq_top π ξ hξ)

/-- Suppose that [vectors of a family of representations have vector functionals converging, along
an ultrafilter, to those of unit vectors of two inequivalent irreducible representations](hyp:h₁,h₂).
Then [the inner products of the two orbits converge to zero](goal). -/
theorem tendsto_inner_orbits_zero {P : Type x} (U : Ultrafilter P)
    (ρ : P → HilbertRepresentation.{u, w} A) (v₁ v₂ : ∀ p, (ρ p).H)
    (hv₁ : ∀ p, ‖v₁ p‖ = 1) (hv₂ : ∀ p, ‖v₂ p‖ = 1)
    (π₁ π₂ : HilbertRepresentation.{u, v} A) {ξ₁ : π₁.H} {ξ₂ : π₂.H}
    (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1)
    (h₁ : ∀ a : A, Tendsto (fun p ↦ (ρ p).vectorFunctional (v₁ p) a) U
      (𝓝 (π₁.vectorFunctional ξ₁ a)))
    (h₂ : ∀ a : A, Tendsto (fun p ↦ (ρ p).vectorFunctional (v₂ p) a) U
      (𝓝 (π₂.vectorFunctional ξ₂ a)))
    (hne : ¬ π₂.UnitaryEquivalent π₁) (x y : A) :
    Tendsto (fun p ↦ ⟪(ρ p).ρ x (v₁ p), (ρ p).ρ y (v₂ p)⟫_ℂ) U (𝓝 0) := by
  let F : A → A → P → ℂ := fun x y p ↦ ⟪(ρ p).ρ x (v₁ p), (ρ p).ρ y (v₂ p)⟫_ℂ
  have hbdd (x y : A) (p : P) : F x y p ∈ Metric.closedBall (0 : ℂ) (‖x‖ * ‖y‖) := by
    rw [mem_closedBall_zero_iff]
    have hn (a : A) (v : (ρ p).H) (hv : ‖v‖ = 1) : ‖(ρ p).ρ a v‖ ≤ ‖a‖ := by
      calc
        ‖(ρ p).ρ a v‖ ≤ ‖(ρ p).ρ a‖ * ‖v‖ := ((ρ p).ρ a).le_opNorm v
        _ ≤ ‖a‖ * 1 := by
          rw [hv]
          gcongr
          exact NonUnitalStarAlgHom.norm_apply_le (ρ p).ρ a
        _ = ‖a‖ := mul_one _
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hn x _ (hv₁ p)) (hn y _ (hv₂ p)) (norm_nonneg _) (norm_nonneg _))
  have hlim (x y : A) : ∃ b : ℂ, Tendsto (F x y) U (𝓝 b) := by
    obtain ⟨b, -, hb⟩ := (isCompact_closedBall (0 : ℂ) (‖x‖ * ‖y‖)).ultrafilter_le_nhds
      (U.map (F x y)) (by
        rw [Filter.le_principal_iff]
        exact Filter.mem_map.mpr (Filter.Eventually.of_forall (hbdd x y)))
    exact ⟨b, hb⟩
  choose B hB using hlim
  have huniq {f : P → ℂ} {b c : ℂ} (h : Tendsto f U (𝓝 b)) (h' : Tendsto f U (𝓝 c)) : b = c :=
    tendsto_nhds_unique h h'
  let p := KernelModelPrototype.orbitLinearMap π₁ ξ₁
  let q := KernelModelPrototype.orbitLinearMap π₂ ξ₂
  have hp : DenseRange p :=
    π₁.denseRange_orbitLinearMap (norm_ne_zero_iff.mp (by rw [hξ₁]; exact one_ne_zero))
  have hq : DenseRange q :=
    π₂.denseRange_orbitLinearMap (norm_ne_zero_iff.mp (by rw [hξ₂]; exact one_ne_zero))
  -- The norms of the orbits converge.
  have hsq (π : HilbertRepresentation.{u, v} A) (ξ : π.H) (v : ∀ p, (ρ p).H)
      (h : ∀ a : A, Tendsto (fun p ↦ (ρ p).vectorFunctional (v p) a) U
        (𝓝 (π.vectorFunctional ξ a))) (a : A) :
      Tendsto (fun p ↦ ‖(ρ p).ρ a (v p)‖) U (𝓝 ‖π.ρ a ξ‖) := by
    have h1 := (Complex.continuous_re.tendsto _).comp (h (star a * a))
    have h2 : Tendsto (fun p ↦ ‖(ρ p).ρ a (v p)‖ ^ 2) U (𝓝 (‖π.ρ a ξ‖ ^ 2)) := by
      refine Tendsto.congr (fun p ↦ ?_) (by
        convert h1 using 2
        rw [vectorFunctional_star_mul_self, Complex.ofReal_re])
      change ((ρ p).vectorFunctional (v p) (star a * a)).re = _
      rw [vectorFunctional_star_mul_self, Complex.ofReal_re]
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    rw [Real.sqrt_sq (norm_nonneg _)] at h3
    refine h3.congr fun p ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨V, hV⟩ := exists_operator_of_bounded_form p hp q hq B
    (fun x x' y ↦ huniq (hB _ _) (((hB x y).add (hB x' y)).congr fun r ↦ by
      simp only [F, map_add, add_apply, inner_add_left]))
    (fun c x y ↦ huniq (hB _ _) (((hB x y).const_mul (starRingEnd ℂ c)).congr fun r ↦ by
      simp only [F, map_smul, smul_apply, inner_smul_left]))
    (fun x y y' ↦ huniq (hB _ _) (((hB x y).add (hB x y')).congr fun r ↦ by
      simp only [F, map_add, add_apply, inner_add_right]))
    (fun c x y ↦ huniq (hB _ _) (((hB x y).const_mul c).congr fun r ↦ by
      simp only [F, map_smul, smul_apply, inner_smul_right]))
    (fun x y ↦ le_of_tendsto_of_tendsto (hB x y).norm
      ((hsq π₁ ξ₁ v₁ h₁ x).mul (hsq π₂ ξ₂ v₂ h₂ y))
      (Filter.Eventually.of_forall fun r ↦ norm_inner_le_norm _ _))
  -- The operator intertwines the two representations.
  have hmove (a x y : A) : B (star a * x) y = B x (a * y) :=
    huniq (hB _ _) ((hB x (a * y)).congr fun r ↦ by
      simp only [F]
      rw [map_mul, map_mul, map_star, mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left])
  have hVint (a : A) (z : π₂.H) : V (π₂.ρ a z) = π₁.ρ a (V z) := by
    refine hq.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
    refine ext_inner_left ℂ fun z ↦ ?_
    refine hp.induction_on (p := fun z ↦ ⟪z, V (π₂.ρ a (q y))⟫_ℂ = ⟪z, π₁.ρ a (V (q y))⟫_ℂ) z
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    have h3 : π₂.ρ a (q y) = q (a * y) := by simp [q, KernelModelPrototype.orbitLinearMap]
    have h4 : π₁.ρ (star a) (p x) = p (star a * x) := by
      simp [p, KernelModelPrototype.orbitLinearMap]
    rw [h3, hV, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, h4, hV, hmove]
  have hV0 := π₂.eq_zero_of_intertwines π₁ V hVint hne
  have h0 : B x y = 0 := by
    rw [← hV, hV0]
    simp
  rw [← h0]
  exact hB x y

end HilbertRepresentation

/-- Suppose that [a family of points of the spectrum converges along a filter to finitely many
different points](hyp:ht,hz) and that [the traces of a positive element along it are eventually at
most c](hyp:ha,hc0,hc). Then [the diagonal inner products of the element along orthonormal families
at the limits add up to at most c](goal). -/
theorem sum_inner_le_of_tendsto {T : Type*} [Fintype T] (t : T → Spectrum A)
    (ht : Function.Injective t) {ι : Type x} {l : Filter ι} [l.NeBot] (z : ι → Spectrum A)
    (hz : ∀ τ, Tendsto z l (𝓝 (t τ))) {a : A} (ha : Positive a) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᶠ i in l, representationTrace a (z i) ≤ ENNReal.ofReal c) (n : T → ℕ)
    (e : ∀ τ, Fin (n τ) → (Quotient.out (t τ)).H) (he : ∀ τ, Orthonormal ℂ (e τ)) :
    ∑ τ, ∑ j, (⟪e τ j, (Quotient.out (t τ)).ρ a (e τ j)⟫_ℂ).re ≤ c := by
  classical
  let π : ∀ τ, HilbertRepresentation.{u, u} A := fun τ ↦ Quotient.out (t τ)
  have hξ (τ : T) : ∃ ξ : (π τ).H, ‖ξ‖ = 1 := by
    have := (π τ).nontrivial
    exact exists_norm_eq _ zero_le_one
  choose ξ hξ using hξ
  -- Choose unit vectors along the family whose vector functionals approximate those at the limits.
  let P := Σ i : ι, ∀ _ : T, {η : (Quotient.out (z i)).H // ‖η‖ = 1}
  let g : P → ι × (T → WeakDual ℂ A) := fun p ↦
    (p.1, fun τ ↦ (Quotient.out (z p.1)).vectorFunctional (p.2 τ).1)
  let m : Filter (ι × (T → WeakDual ℂ A)) := l ×ˢ 𝓝 fun τ ↦ (π τ).vectorFunctional (ξ τ)
  have hne : (comap g m).NeBot := by
    refine comap_neBot fun s hs ↦ ?_
    obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := mem_prod_iff.mp hs
    rw [nhds_pi, Filter.mem_pi] at hs₂
    obtain ⟨I, -, W, hW, hWs⟩ := hs₂
    have hev : ∀ᶠ i in l, ∀ τ, ∃ η : (Quotient.out (z i)).H, ‖η‖ = 1 ∧
        (Quotient.out (z i)).vectorFunctional η ∈ W τ :=
      eventually_all.mpr fun τ ↦ eventually_exists_vectorFunctional_mem z (hz τ) (hξ τ) (hW τ)
    obtain ⟨i, hi, hη⟩ := ((eventually_mem_set.mpr hs₁).and hev).exists
    choose η hη1 hηW using hη
    exact ⟨⟨i, fun τ ↦ ⟨η τ, hη1 τ⟩⟩, hs ⟨hi, hWs fun τ _ ↦ hηW τ⟩⟩
  let U : Ultrafilter P := Ultrafilter.of (comap g m)
  have hUg : Tendsto g U m := tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hUc : ∀ᶠ p in (U : Filter P), representationTrace a (z p.1) ≤ ENNReal.ofReal c :=
    (tendsto_fst.comp hUg).eventually hc
  let ρ : P → HilbertRepresentation.{u, u} A := fun p ↦ Quotient.out (z p.1)
  let v : ∀ (τ : T) (p : P), (ρ p).H := fun τ p ↦ (p.2 τ).1
  have hv (τ : T) (p : P) : ‖v τ p‖ = 1 := (p.2 τ).2
  have hUφ (τ : T) (b : A) : Tendsto (fun p ↦ (ρ p).vectorFunctional (v τ p) b) U
      (𝓝 ((π τ).vectorFunctional (ξ τ) b)) := by
    have h1 := (tendsto_pi_nhds.mp (tendsto_snd.comp hUg)) τ
    exact ((WeakDual.eval_continuous b).tendsto _).comp h1
  have hdiag (τ : T) (x y : A) :
      Tendsto (fun p ↦ ⟪(ρ p).ρ x (v τ p), (ρ p).ρ y (v τ p)⟫_ℂ) U
        (𝓝 ⟪(π τ).ρ x (ξ τ), (π τ).ρ y (ξ τ)⟫_ℂ) := by
    have h1 := hUφ τ (star x * y)
    simp only [HilbertRepresentation.vectorFunctional_star_mul] at h1
    exact h1
  have hcross {σ τ : T} (hστ : σ ≠ τ) (x y : A) :
      Tendsto (fun p ↦ ⟪(ρ p).ρ x (v σ p), (ρ p).ρ y (v τ p)⟫_ℂ) U (𝓝 0) := by
    refine HilbertRepresentation.tendsto_inner_orbits_zero U ρ (v σ) (v τ) (hv σ) (hv τ)
      (π σ) (π τ) (hξ σ) (hξ τ) (hUφ σ) (hUφ τ) (fun h ↦ hστ (ht ?_)) x y
    exact ((Quotient.out_eq (t τ)).symm.trans
      ((Quotient.sound h).trans (Quotient.out_eq (t σ)))).symm
  -- Approximate the orthonormal families by orbits, up to `ε`.
  let K := Σ τ : T, Fin (n τ)
  let N : ℝ := Fintype.card K
  let s : ℝ := ∑ τ, ∑ j, (⟪e τ j, (π τ).ρ a (e τ j)⟫_ℂ).re
  have hmain (ε : ℝ) (hε : 0 < ε) : s - ε ≤ (1 + N * ε) * c := by
    let O : Set (∀ τ, Fin (n τ) → (π τ).H) :=
      {h | (∀ τ i j, ‖⟪h τ i, h τ j⟫_ℂ - if i = j then 1 else 0‖ < ε) ∧
        s - ε < ∑ τ, ∑ j, (⟪h τ j, (π τ).ρ a (h τ j)⟫_ℂ).re}
    have hO : IsOpen O := by
      have h1 : IsOpen {h : ∀ τ, Fin (n τ) → (π τ).H |
          ∀ τ i j, ‖⟪h τ i, h τ j⟫_ℂ - if i = j then 1 else 0‖ < ε} := by
        have h2 : {h : ∀ τ, Fin (n τ) → (π τ).H |
            ∀ τ i j, ‖⟪h τ i, h τ j⟫_ℂ - if i = j then 1 else 0‖ < ε} =
            ⋂ τ, ⋂ i, ⋂ j, {h | ‖⟪h τ i, h τ j⟫_ℂ - if i = j then 1 else 0‖ < ε} := by
          ext h
          simp only [Set.mem_iInter]
          rfl
        rw [h2]
        refine isOpen_iInter_of_finite fun τ ↦ isOpen_iInter_of_finite fun i ↦
          isOpen_iInter_of_finite fun j ↦ isOpen_lt ?_ continuous_const
        fun_prop
      have h3 : IsOpen {h : ∀ τ, Fin (n τ) → (π τ).H |
          s - ε < ∑ τ, ∑ j, (⟪h τ j, (π τ).ρ a (h τ j)⟫_ℂ).re} :=
        isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h3
    have heO : e ∈ O := by
      refine ⟨fun τ i j ↦ ?_, sub_lt_self s hε⟩
      rw [orthonormal_iff_ite.mp (he τ) i j, sub_self, norm_zero]
      exact hε
    have hdense : DenseRange fun (x : ∀ τ, Fin (n τ) → A) τ j ↦ (π τ).ρ (x τ j) (ξ τ) := by
      refine DenseRange.piMap (f := fun τ (x : Fin (n τ) → A) j ↦ (π τ).ρ (x j) (ξ τ)) fun τ ↦ ?_
      refine DenseRange.piMap (f := fun _ (x : A) ↦ (π τ).ρ x (ξ τ)) fun j ↦ ?_
      exact (π τ).denseRange_orbitLinearMap
        (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))
    obtain ⟨x, hx1, hx2⟩ := hdense.exists_mem_open hO ⟨e, heO⟩
    -- Transport the approximating orbits to the family.
    have hgram : ∀ᶠ p in (U : Filter P), ∀ k l : K,
        ‖⟪(ρ p).ρ (x k.1 k.2) (v k.1 p), (ρ p).ρ (x l.1 l.2) (v l.1 p)⟫_ℂ -
          if k = l then 1 else 0‖ < ε := by
      refine eventually_all.mpr fun ⟨σ, i⟩ ↦ eventually_all.mpr fun ⟨τ, j⟩ ↦ ?_
      by_cases hστ : σ = τ
      · subst hστ
        have h1 := ((hdiag σ (x σ i) (x σ j)).sub_const (if i = j then 1 else 0)).norm
        filter_upwards [h1.eventually_lt_const (hx1 σ i j)] with p hp
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl] at hp ⊢
          exact hp
        · rw [if_neg hij] at hp
          have hne : (⟨σ, i⟩ : K) ≠ ⟨σ, j⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
          rw [if_neg hne]
          exact hp
      · have h1 := (hcross hστ (x σ i) (x τ j)).norm
        rw [norm_zero] at h1
        filter_upwards [h1.eventually_lt_const hε] with p hp
        rw [if_neg (fun h ↦ hστ (congrArg Sigma.fst h)), sub_zero]
        exact hp
    have hvalue : ∀ᶠ p in (U : Filter P), s - ε < ∑ k : K,
        (⟪(ρ p).ρ (x k.1 k.2) (v k.1 p),
          (ρ p).ρ a ((ρ p).ρ (x k.1 k.2) (v k.1 p))⟫_ℂ).re := by
      have h1 : Tendsto (fun p ↦ ∑ k : K, (⟪(ρ p).ρ (x k.1 k.2) (v k.1 p),
          (ρ p).ρ a ((ρ p).ρ (x k.1 k.2) (v k.1 p))⟫_ℂ).re) U
          (𝓝 (∑ k : K, (⟪(π k.1).ρ (x k.1 k.2) (ξ k.1),
            (π k.1).ρ a ((π k.1).ρ (x k.1 k.2) (ξ k.1))⟫_ℂ).re)) := by
        refine tendsto_finsetSum _ fun k _ ↦ ?_
        have h2 := (Complex.continuous_re.tendsto _).comp (hdiag k.1 (x k.1 k.2) (a * x k.1 k.2))
        simp only [map_mul] at h2
        exact h2
      refine h1.eventually_const_lt ?_
      rw [Fintype.sum_sigma]
      exact hx2
    obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := ((hgram.and hvalue).and hUc).exists
    have hpos : 0 ≤ (ρ p).ρ a := by
      let : PartialOrder A := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      have ha' : 0 ≤ a := ha
      exact map_nonneg (ρ p).ρ ha'
    have hN : 0 ≤ N := Nat.cast_nonneg _
    refine hp2.le.trans (sum_inner_le_of_trace_le hpos hc0 hp3 _ (by positivity) fun k ↦ ?_)
    calc
      _ ≤ ∑ l : K, ((if k = l then 1 else 0) + ε) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h1 := hp1 k l
        have h2 := norm_sub_norm_le ⟪(ρ p).ρ (x k.1 k.2) (v k.1 p),
          (ρ p).ρ (x l.1 l.2) (v l.1 p)⟫_ℂ (if k = l then 1 else 0)
        have h3 : ‖(if k = l then 1 else 0 : ℂ)‖ = if k = l then (1 : ℝ) else 0 := by
          split_ifs <;> simp
        rw [h3] at h2
        linarith
      _ = 1 + N * ε := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ k),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Let `ε` tend to zero.
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + N * ε) * c + ε) (𝓝[>] 0) (𝓝 c) := by
    have h1 : Continuous fun ε : ℝ ↦ (1 + N * ε) * c + ε := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  exact ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [hmain ε hε])

/-- If [every choice of one value from each of finitely many families adds up to at most c](hyp:h),
then [so do the suprema of the families](goal). -/
lemma sum_iSup_le_of_forall {T : Type*} [Fintype T] {X : T → Type*} [∀ τ, Nonempty (X τ)]
    (f : ∀ τ, X τ → ℝ≥0∞) {c : ℝ≥0∞} (h : ∀ x : ∀ τ, X τ, ∑ τ, f τ (x τ) ≤ c) :
    ∑ τ, ⨆ y, f τ y ≤ c := by
  classical
  have key (F : Finset T) : ∀ x : ∀ τ, X τ,
      ∑ τ ∈ F, (⨆ y, f τ y) + ∑ τ ∈ Fᶜ, f τ (x τ) ≤ c := by
    induction F using Finset.induction_on with
    | empty => intro x; simpa using h x
    | insert σ F hσ ih =>
      intro x
      rw [Finset.sum_insert hσ, add_assoc, ENNReal.iSup_add]
      refine iSup_le fun y ↦ ?_
      have h1 := ih (Function.update x σ y)
      have h2 : Fᶜ = insert σ (insert σ F)ᶜ := by
        ext τ
        by_cases hτ : τ = σ <;> simp [hτ, hσ]
      rw [h2, Finset.sum_insert (by simp), Function.update_self] at h1
      have h3 : ∑ τ ∈ (insert σ F)ᶜ, f τ (Function.update x σ y τ) =
          ∑ τ ∈ (insert σ F)ᶜ, f τ (x τ) := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hne : τ ≠ σ := by
          rintro rfl
          simp at hτ
        rw [Function.update_of_ne hne]
      rw [h3] at h1
      calc
        _ = ∑ τ ∈ F, (⨆ y, f τ y) + (f σ y + ∑ τ ∈ (insert σ F)ᶜ, f τ (x τ)) := by ring
        _ ≤ c := h1
  have h1 := key Finset.univ fun τ ↦ Classical.arbitrary (X τ)
  simpa using h1

end Papers.LiminaryCharacterization20261113.Helpers

namespace Papers.LiminaryCharacterization20261113

open Helpers

/-- [The trace estimate of Archbold and Somerset holds for every C*-algebra](goal):
R. J. Archbold and D. W. B. Somerset (1993), Theorem 2.4, p. 89, DOI 10.7146/math.scand.a-12458. -/
-- @node: lem:trace-estimate
theorem archboldSomersetTraceEstimate : ArchboldSomersetTraceEstimate.{u, v} := by
  intro A inst ι ord hdir hne z _ a ha
  refine iSup_le fun F ↦ ?_
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between (not_le.mp hlt)
  have hctop : c ≠ ⊤ := hc2.ne_top
  have hfreq : ∃ᶠ i in atTop, representationTrace a (z i) < c := frequently_lt_of_liminf_lt
    (by isBoundedDefault) hc1
  let J : Set ι := {i | representationTrace a (z i) < c}
  have hJ : (atTop ⊓ 𝓟 J).NeBot := frequently_mem_iff_neBot.mp hfreq
  refine absurd hc2 (not_lt.mpr ?_)
  rw [← Finset.sum_coe_sort F]
  let t : F → Spectrum A := fun τ ↦ τ.1.1
  let X : F → Type u := fun τ ↦ Σ n : ℕ, {e : Fin n → (Quotient.out (t τ)).H // Orthonormal ℂ e}
  have hXne (τ : F) : Nonempty (X τ) :=
    ⟨⟨0, Fin.elim0, ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩⟩
  let f : ∀ τ, X τ → ℝ≥0∞ := fun τ y ↦
    ∑ j, ENNReal.ofReal (⟪(Quotient.out (t τ)).ρ a (y.2.1 j), y.2.1 j⟫_ℂ).re
  have htrace (τ : F) : representationTrace a (t τ) = ⨆ y, f τ y := by
    change ⨆ (n : ℕ) (e : Fin n → (Quotient.out (t τ)).H) (_he : Orthonormal ℂ e), _ = _
    rw [iSup_sigma]
    refine iSup_congr fun n ↦ ?_
    rw [iSup_subtype]
  have hgoal : ∑ τ, ⨆ y, f τ y ≤ c := by
    refine sum_iSup_le_of_forall f fun y ↦ ?_
    have hpos (τ : F) (w : (Quotient.out (t τ)).H) :
        0 ≤ (⟪(Quotient.out (t τ)).ρ a w, w⟫_ℂ).re := by
      let : PartialOrder A := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      have ha' : 0 ≤ a := ha
      have h1 : 0 ≤ (Quotient.out (t τ)).ρ a := map_nonneg _ ha'
      exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h1).re_inner_nonneg_left w
    have h1 := sum_inner_le_of_tendsto (l := atTop ⊓ 𝓟 J) t
      (fun σ τ h ↦ Subtype.ext (Subtype.ext h)) z (fun τ ↦ τ.1.2.mono_left inf_le_left) ha
      (c := c.toReal) ENNReal.toReal_nonneg (by
        rw [ENNReal.ofReal_toReal hctop]
        exact Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun i hi ↦ hi.le))
      (fun τ ↦ (y τ).1) (fun τ ↦ (y τ).2.1) (fun τ ↦ (y τ).2.2)
    calc
      ∑ τ, f τ (y τ) = ENNReal.ofReal (∑ τ, ∑ j,
          (⟪(y τ).2.1 j, (Quotient.out (t τ)).ρ a ((y τ).2.1 j)⟫_ℂ).re) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ Finset.sum_nonneg fun j _ ↦ ?_]
        · refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ ?_]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← inner_conj_symm, Complex.conj_re]
          · rw [← inner_conj_symm, Complex.conj_re]
            exact hpos τ _
        · rw [← inner_conj_symm, Complex.conj_re]
          exact hpos τ _
      _ ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal h1
      _ = c := ENNReal.ofReal_toReal hctop
  calc
    _ = ∑ τ, ⨆ y, f τ y := Finset.sum_congr rfl fun τ _ ↦ htrace τ
    _ ≤ c := hgoal

end Papers.LiminaryCharacterization20261113
