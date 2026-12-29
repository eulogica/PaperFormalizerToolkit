module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedExpectationFormula
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedFiniteSums
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealQuotient
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Dynamics.Minimal
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.Topology.UrysohnsLemma

/-!
# The Archbold–Spielberg simplicity result

The citation is the corollary following Theorem 1 of R. J. Archbold
and J. Spielberg, *Topologically free actions and ideals in discrete
C*-dynamical systems*, Proc. Edinburgh Math. Soc. 37 (1994), 119–124,
DOI 10.1017/S0013091500018733.

The statement uses the compact-space specialization: dense orbits give
minimality of the coefficient action, and freeness gives topological
freeness. The finite-sum norm identifies the concrete algebra with the
reduced completion for the faithful family of point evaluations.

The statement is proved here. A proper closed ideal I contains no nonzero coefficient, because the
action is minimal. So C(X) embeds isometrically into the quotient by I. For an element a of I, a
point x and ε > 0, there is a bump function h at x such that h a h is close to h E(a) h, where E is
the expectation onto C(X). This uses that x is not fixed by the group elements ≠ 1 that occur in an
approximation of a by a finite sum. Hence E(a)(x) = 0. Since E is faithful, I = 0. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed
open scoped CStarAlgebra Pointwise

/-- Simplicity in the C*-algebra sense, using closed two-sided ideals. -/
def IsTopologicallySimpleCStarAlgebra (A : Type*) [Ring A] [TopologicalSpace A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

lemma norm_mul_mul_le {R : Type*} [NormedRing R] {p z : R} (hp : ‖p‖ ≤ 1) : ‖p * z * p‖ ≤ ‖z‖ :=
  calc ‖p * z * p‖ ≤ ‖p‖ * ‖z‖ * ‖p‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖z‖ * 1 := by gcongr
    _ = ‖z‖ := by rw [one_mul, mul_one]

/-- If compression by the functions supported near a point replaces each element of a set by its
image under a linear map E, then this holds for the span of the set. -/
lemma exists_nhds_compression_of_mem_span {X R : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra R] (c : C(X, ℂ) →⋆ₐ[ℂ] R) (E : R →ₗ[ℂ] C(X, ℂ)) (x : X) {M : Set R}
    (hM : ∀ s ∈ M, ∃ V ∈ nhds x, ∀ h : C(X, ℂ), (∀ y ∉ V, h y = 0) →
      c h * s * c h = c (h * E s * h)) {s : R} (hs : s ∈ Submodule.span ℂ M) :
    ∃ V ∈ nhds x, ∀ h : C(X, ℂ), (∀ y ∉ V, h y = 0) → c h * s * c h = c (h * E s * h) := by
  induction hs using Submodule.span_induction with
  | mem s hs => exact hM s hs
  | zero =>
    refine ⟨Set.univ, Filter.univ_mem, fun h _ ↦ ?_⟩
    rw [map_zero, mul_zero, zero_mul, mul_zero, zero_mul, map_zero]
  | add s t _ _ hs ht =>
    obtain ⟨V, hV, hsV⟩ := hs
    obtain ⟨W, hW, htW⟩ := ht
    refine ⟨V ∩ W, Filter.inter_mem hV hW, fun h hh ↦ ?_⟩
    rw [mul_add, add_mul, hsV h fun y hy ↦ hh y fun h' ↦ hy h'.1,
      htW h fun y hy ↦ hh y fun h' ↦ hy h'.2, map_add E, mul_add, add_mul, map_add]
  | smul r s _ hs =>
    obtain ⟨V, hV, hsV⟩ := hs
    refine ⟨V, hV, fun h hh ↦ ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, hsV h hh, map_smul E, mul_smul_comm, smul_mul_assoc,
      map_smul]

section Free

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X]

local notation "B" => ReducedPointCrossedProduct Γ X

/-- The coefficients of the crossed product, as a *-homomorphism. -/
noncomputable def reducedPointCrossedCoefficientHom : C(X, ℂ) →⋆ₐ[ℂ] B where
  toFun := reducedPointCrossedCoefficient Γ X
  map_one' := Subtype.ext (map_one (reducedPointCrossedCoefficients Γ X))
  map_mul' f h := Subtype.ext (map_mul (reducedPointCrossedCoefficients Γ X) f h)
  map_zero' := Subtype.ext (map_zero (reducedPointCrossedCoefficients Γ X))
  map_add' f h := Subtype.ext (map_add (reducedPointCrossedCoefficients Γ X) f h)
  commutes' c := Subtype.ext ((reducedPointCrossedCoefficients Γ X).commutes c)
  map_star' f := Subtype.ext (map_star (reducedPointCrossedCoefficients Γ X) f)

local notation "c" => reducedPointCrossedCoefficientHom (Γ := Γ) (X := X)
local notation "u" => reducedPointCrossedGenerator Γ X

/-- The product of a coefficient and a generator. -/
noncomputable def crossedMonomial (p : C(X, ℂ) × Γ) : B := c p.1 * u p.2

omit [ContinuousConstSMul Γ X] in
lemma generator_inv_mul_generator (g : Γ) : u g⁻¹ * u g = 1 := by
  refine Subtype.ext ?_
  change (reducedPointCrossedShift Γ X g⁻¹).val * (reducedPointCrossedShift Γ X g).val = 1
  refine (reducedPointCrossedShift_mul g⁻¹ g).symm.trans ?_
  rw [inv_mul_cancel]
  exact reducedPointCrossedShift_one

lemma generator_mul_coefficient (g : Γ) (f : C(X, ℂ)) :
    u g * c f = c (crossedPointCoefficientTranslate g f) * u g :=
  Subtype.ext (reducedPointCrossedShift_covariant g f)

/-- An ideal that contains a coefficient contains its translates. -/
lemma coefficient_translate_mem {I : TwoSidedIdeal B} {f : C(X, ℂ)} (hf : c f ∈ I) (g : Γ) :
    c (crossedPointCoefficientTranslate g f) ∈ I := by
  have h1 : c (crossedPointCoefficientTranslate g f) = u g * c f * u g⁻¹ := by
    rw [generator_mul_coefficient, mul_assoc]
    have h2 := generator_inv_mul_generator (X := X) g⁻¹
    rw [inv_inv] at h2
    rw [h2, mul_one]
  rw [h1]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hf)

/-- For a minimal action, an ideal that contains a nonzero coefficient is the whole algebra. -/
theorem eq_top_of_coefficient_mem (hMinimal : MulAction.IsMinimal Γ X) {I : TwoSidedIdeal B}
    {f : C(X, ℂ)} (hf : c f ∈ I) (hf0 : f ≠ 0) : I = ⊤ := by
  classical
  let V : Set X := {x | f x ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun f.continuous continuous_const
  have hVn : V.Nonempty := by
    by_contra h
    refine hf0 (ContinuousMap.ext fun x ↦ ?_)
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨F, hF⟩ := isCompact_univ.exists_finite_cover_smul Γ hV hVn
  let h : C(X, ℂ) := ∑ g ∈ F, crossedPointCoefficientTranslate g (star f * f)
  have hh : c h ∈ I := by
    rw [map_sum]
    refine sum_mem fun g _ ↦ coefficient_translate_mem ?_ g
    rw [map_mul]
    exact I.mul_mem_left _ _ hf
  have hval (x : X) : h x = ((∑ g ∈ F, ‖f (g⁻¹ • x)‖ ^ 2 : ℝ) : ℂ) := by
    change (∑ g ∈ F, crossedPointCoefficientTranslate g (star f * f)) x = _
    rw [ContinuousMap.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change star (f (g⁻¹ • x)) * f (g⁻¹ • x) = _
    rw [Complex.ofReal_pow]
    exact RCLike.conj_mul _
  have hne (x : X) : h x ≠ 0 := by
    rw [hval, Complex.ofReal_ne_zero]
    obtain ⟨g, hg, y, hy, rfl⟩ : ∃ g ∈ F, x ∈ g • V := by
      simpa only [Set.mem_iUnion, exists_prop] using hF (Set.mem_univ x)
    refine (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨g, hg, ?_⟩).ne'
    change 0 < ‖f (g⁻¹ • g • y)‖ ^ 2
    rw [inv_smul_smul]
    exact pow_pos (norm_pos_iff.mpr hy) 2
  let k : C(X, ℂ) := ⟨fun x ↦ (h x)⁻¹, h.continuous.inv₀ hne⟩
  have hkh : k * h = 1 := ContinuousMap.ext fun x ↦ inv_mul_cancel₀ (hne x)
  refine (TwoSidedIdeal.one_mem_iff I).mp ?_
  rw [← map_one c, ← hkh, map_mul]
  exact I.mul_mem_left _ _ hh

/-- For a minimal action, a coefficient is at distance equal to its norm from a proper closed ideal.
-/
theorem norm_le_norm_coefficient_sub (hMinimal : MulAction.IsMinimal Γ X) {I : TwoSidedIdeal B}
    (hI : IsClosed (I : Set B)) (hItop : I ≠ ⊤) (f : C(X, ℂ)) {y : B} (hy : y ∈ I) :
    ‖f‖ ≤ ‖c f - y‖ := by
  let φ : C(X, ℂ) →⋆ₙₐ[ℂ] ClosedIdealQuotient I hI :=
    (closedIdealQuotientMap I hI).comp
      (reducedPointCrossedCoefficientHom (Γ := Γ) (X := X)).toNonUnitalStarAlgHom
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun f hf ↦ ?_
    by_contra hf0
    refine hItop (eq_top_of_coefficient_mem hMinimal ?_ hf0)
    have h1 := (Submodule.Quotient.mk_eq_zero (closedIdealSubmodule I hI)).mp hf
    exact h1
  have h1 : ‖φ f‖ = ‖f‖ := NonUnitalStarAlgHom.norm_map φ hφ f
  rw [← h1]
  change ‖(Submodule.Quotient.mk (c f) : ClosedIdealQuotient I hI)‖ ≤ _
  rw [norm_mk_closedIdealQuotient, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hy

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- At a point with trivial stabilizer, compression by functions supported near the point replaces
an element of the span of the monomials by its expectation. -/
theorem exists_nhds_compression [DecidableEq Γ] [T2Space X] {x : X}
    (hx : ∀ g : Γ, g • x = x → g = 1) {s : B}
    (hs : s ∈ Submodule.span ℂ (Set.range (crossedMonomial (Γ := Γ) (X := X)))) :
    ∃ V ∈ nhds x, ∀ h : C(X, ℂ), (∀ y ∉ V, h y = 0) →
      c h * s * c h = c (h * reducedPointCrossedExpectation s * h) := by
  refine exists_nhds_compression_of_mem_span c
    (reducedPointCrossedExpectation (Γ := Γ) (X := X)).toLinearMap x ?_ hs
  rintro _ ⟨⟨f, g⟩, rfl⟩
  have hE : reducedPointCrossedExpectation (c f * u g) = if g = 1 then f else 0 :=
    reducedPointCrossedExpectation_monomial f g
  change ∃ V ∈ nhds x, ∀ h : C(X, ℂ), (∀ y ∉ V, h y = 0) →
    c h * (c f * u g) * c h = c (h * reducedPointCrossedExpectation (c f * u g) * h)
  rw [hE]
  have h1 (h : C(X, ℂ)) : c h * (c f * u g) * c h =
      c (h * f * crossedPointCoefficientTranslate g h) * u g := by
    rw [mul_assoc, mul_assoc, generator_mul_coefficient, map_mul, map_mul]
    simp only [mul_assoc]
  by_cases hg : g = 1
  · subst hg
    refine ⟨Set.univ, Filter.univ_mem, fun h _ ↦ ?_⟩
    rw [h1, if_pos rfl]
    have h2 : crossedPointCoefficientTranslate (1 : Γ) h = h := ContinuousMap.ext fun y ↦ by
      change h ((1 : Γ)⁻¹ • y) = h y
      rw [inv_one, one_smul]
    have h3 : u (1 : Γ) = 1 := Subtype.ext reducedPointCrossedShift_one
    rw [h2, h3, mul_one]
  · have hne : x ≠ g⁻¹ • x := fun h ↦ hg (inv_eq_one.mp (hx g⁻¹ h.symm))
    obtain ⟨V, W, hV, hW, hxV, hxW, hd⟩ := t2_separation hne
    refine ⟨V ∩ (fun y ↦ g⁻¹ • y) ⁻¹' W, Filter.inter_mem (hV.mem_nhds hxV)
      ((hW.preimage (continuous_const_smul g⁻¹)).mem_nhds hxW), fun h hh ↦ ?_⟩
    have h2 : h * f * crossedPointCoefficientTranslate g h = 0 := ContinuousMap.ext fun y ↦ by
      change h y * f y * h (g⁻¹ • y) = 0
      by_cases hy : y ∈ V ∩ (fun y ↦ g⁻¹ • y) ⁻¹' W
      · have h3 : g⁻¹ • y ∉ V ∩ (fun y ↦ g⁻¹ • y) ⁻¹' W :=
          fun h4 ↦ Set.disjoint_left.mp hd h4.1 hy.2
        rw [hh _ h3, mul_zero]
      · rw [hh _ hy, zero_mul, zero_mul]
    rw [h1, h2, if_neg hg, mul_zero, zero_mul, map_zero, zero_mul]

/-- The span of the products of a coefficient and a generator is dense. -/
lemma dense_span_monomials : Dense (Submodule.span ℂ
    (Set.range (crossedMonomial (Γ := Γ) (X := X))) : Set B) := by
  let S : Submodule ℂ B := Submodule.span ℂ (Set.range (crossedMonomial (Γ := Γ) (X := X)))
  let v : B →ₗ[ℂ] ReducedPointCrossedAmbient Γ X :=
    (reducedPointCrossedSubalgebra Γ X).subtype.toAlgHom.toLinearMap
  have h1 : Submodule.span ℂ ((reducedPointCrossedMonomialSubmonoid (Γ := Γ) (X := X) :
      Submonoid (ReducedPointCrossedAmbient Γ X)) : Set (ReducedPointCrossedAmbient Γ X)) ≤
        S.map v := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, g, rfl⟩
    exact ⟨c f * u g, Submodule.subset_span ⟨(f, g), rfl⟩, rfl⟩
  intro b
  refine closure_subtype.mpr ?_
  exact closure_mono h1 (reducedPointCrossed_mem_closure_span_monomials b)

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- For a free minimal action, the expectation vanishes on each proper closed ideal. -/
theorem expectation_eq_zero_of_mem [DecidableEq Γ] [T2Space X] (hMinimal : MulAction.IsMinimal Γ X)
    (hFree : ∀ (g : Γ) (x : X), g • x = x → g = 1) {I : TwoSidedIdeal B}
    (hI : IsClosed (I : Set B)) (hItop : I ≠ ⊤) {a : B} (ha : a ∈ I) :
    reducedPointCrossedExpectation a = 0 := by
  refine ContinuousMap.ext fun x ↦ norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨s, hs, has⟩ := Metric.dense_iff.mp (dense_span_monomials (Γ := Γ) (X := X)) a (ε / 2)
    (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm] at hs
  obtain ⟨V, hV, hc⟩ := exists_nhds_compression (fun g ↦ hFree g x) has
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.mp hV
  obtain ⟨h₀, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr fun h ↦ h hxW)
  let h : C(X, ℂ) := ⟨fun y ↦ (h₀ y : ℂ), Complex.continuous_ofReal.comp h₀.continuous⟩
  have hh1 : ‖h‖ ≤ 1 := (ContinuousMap.norm_le h zero_le_one).mpr fun y ↦ by
    change ‖((h₀ y : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (h01 y).1]
    exact (h01 y).2
  have hhx : h x = 1 := by
    change ((h₀ x : ℝ) : ℂ) = 1
    rw [h1 rfl]
    rfl
  have hhV : ∀ y ∉ V, h y = 0 := fun y hy ↦ by
    change ((h₀ y : ℝ) : ℂ) = 0
    rw [h0 fun h' ↦ hy (hWV h')]
    rfl
  let E := reducedPointCrossedExpectation (Γ := Γ) (X := X)
  have hch : ‖c h‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le c h).trans hh1
  have h2 : c h * a * c h ∈ I := I.mul_mem_right _ _ (I.mul_mem_left _ _ ha)
  have h3 : ‖h * E a * h‖ ≤ ‖c (h * E a * h) - c h * a * c h‖ :=
    norm_le_norm_coefficient_sub hMinimal hI hItop _ h2
  have h4 : c (h * E a * h) - c h * a * c h = c (h * E (a - s) * h) + c h * (s - a) * c h := by
    rw [map_sub E, mul_sub, sub_mul, map_sub c, ← hc h hhV, mul_sub, sub_mul]
    abel
  have h5 : ‖c (h * E (a - s) * h)‖ ≤ ‖a - s‖ := by
    refine (NonUnitalStarAlgHom.norm_apply_le c _).trans ((norm_mul_mul_le hh1).trans ?_)
    exact norm_reducedPointCrossedExpectationLinear_le (a - s)
  have h6 : ‖c h * (s - a) * c h‖ ≤ ‖a - s‖ := (norm_mul_mul_le hch).trans (norm_sub_rev _ _).le
  have h7 : (h * E a * h) x = E a x := by
    change h x * E a x * h x = E a x
    rw [hhx, one_mul, mul_one]
  have h8 : ‖a - s‖ < ε / 2 := by rwa [norm_sub_rev]
  calc ‖E a x‖ = ‖(h * E a * h) x‖ := by rw [h7]
    _ ≤ ‖h * E a * h‖ := ContinuousMap.norm_coe_le_norm _ x
    _ ≤ ‖c (h * E (a - s) * h) + c h * (s - a) * c h‖ := h3.trans_eq (congrArg norm h4)
    _ ≤ ‖a - s‖ + ‖a - s‖ := (norm_add_le _ _).trans (add_le_add h5 h6)
    _ ≤ 0 + ε := by linarith

end Free

/-- Archbold–Spielberg's corollary, specialized to the reduced product
of the compact space by the free minimal discrete action. -/
theorem archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct
    {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [ContinuousConstSMul Γ X]
    (hMinimal : MulAction.IsMinimal Γ X)
    (hFree : ∀ (g : Γ) (x : X), g • x = x → g = 1) :
    IsTopologicallySimpleCStarAlgebra (ReducedPointCrossedProduct Γ X) := by
  classical
  constructor
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact (reducedPointCrossedRepresentation Γ X x).toRingHom.domain_nontrivial
  · intro I hI
    refine or_iff_not_imp_right.mpr fun hItop ↦ TwoSidedIdeal.ext fun b ↦ ?_
    rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ I.zero_mem⟩
    exact reducedPointCrossed_eq_zero_of_expectation_star_mul_self b
      (expectation_eq_zero_of_mem hMinimal hFree hI hItop (I.mul_mem_left _ _ hb))

end Papers.DixmierSpectra260926319v2.Certificate
