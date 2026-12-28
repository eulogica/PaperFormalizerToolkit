module

public import Papers.PedersenFellMooreRanks.Helpers.CoefficientTests
public import Papers.PedersenFellMooreRanks.Helpers.CompactOverlap
public import Papers.PedersenFellMooreRanks.Helpers.GenericTwist
public import Papers.PedersenFellMooreRanks.Helpers.InducedTwist
public import Papers.PedersenFellMooreRanks.Helpers.MultiplicityUpperBound
public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicityBounds

/-!
# The Archbold–Kaniuth formula for upper multiplicity

Let G be a locally compact group whose irreducible unitary representations are finite-dimensional,
and let N be the subgroup of the elements with relatively compact conjugacy classes. It is open and
has finite index, and its commutator subgroup has compact closure. For an irreducible representation
π of G and an irreducible representation σ of N contained in the restriction of π, the upper
multiplicity of π equals the multiplicity of π in the representation induced from σ (Archbold and
Kaniuth, Upper and lower multiplicity for irreducible representations of SIN-groups, Illinois J.
Math. 43 (1999), Theorem 2.1).

For the lower bound, the representations induced from the twists of σ by generic characters of N
close to the trivial character are irreducible, converge to π in the dual, and contain approximate
copies of all the copies of π in the representation induced from σ. For the upper bound, irreducible
representations with n orthonormal vectors whose states approximate a vector state of π restrict to
N with a constituent that is a twist of σ, and a limit argument gives n linearly independent
intertwining operators.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace

/-- [A linear operator between two unitary representations belongs to the intertwiner space if and
only if it commutes with the group actions](goal). -/
lemma mem_intertwinerSpace_iff {G : Type u} [Group G] [TopologicalSpace G]
    {π σ : GroupUnitaryRepresentation G} {T : π.H →L[ℂ] σ.H} :
    T ∈ intertwinerSpace π σ ↔ ∀ g v, T (π.op g v) = σ.op g (T v) :=
  Classical.choose_spec (intertwinerSpace_exists π σ) T

section Orthonormal

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Let π be [an irreducible unitary representation](hyp:hπ) and ρ a unitary representation, both on
finite-dimensional spaces, and let ξ be [a unit vector in the space of π](hyp:hξ). [Then there is an
orthonormal family of vectors Sⱼξ, where the Sⱼ intertwine π and ρ, whose size is the dimension of
the space of all intertwining operators](goal). -/
theorem exists_orthonormal_intertwiners (π ρ : GroupUnitaryRepresentation G) (hπ : π.IsIrreducible)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ ρ.H] {ξ : π.H} (hξ : ‖ξ‖ = 1) :
    ∃ T : Fin (Module.finrank ℂ (intertwinerSpace π ρ)) → (π.H →L[ℂ] ρ.H),
      (∀ j g v, T j (π.op g v) = ρ.op g (T j v)) ∧ (Orthonormal ℂ fun j ↦ T j ξ) ∧
        ∀ j v w, ⟪T j v, T j w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have := intertwinerSpace_finiteDimensional π ρ
  have hξ0 : ξ ≠ 0 := by
    rw [← norm_ne_zero_iff, hξ]
    exact one_ne_zero
  let ev : intertwinerSpace π ρ →ₗ[ℂ] ρ.H :=
    { toFun := fun T ↦ T.1 ξ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro T hT
    have hT1 := mem_intertwinerSpace_iff.mp T.2
    have h1 : T.1.toLinearMap = 0 := by
      refine LinearMap.ext_on_range (span_translates_eq_top hπ hξ0) fun g ↦ ?_
      change T.1 (π.op g ξ) = 0
      rw [hT1, show T.1 ξ = 0 from hT, map_zero]
    exact Subtype.ext (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun h1 v)
  have hrank : Module.finrank ℂ (LinearMap.range ev) = Module.finrank ℂ (intertwinerSpace π ρ) :=
    LinearMap.finrank_range_of_inj hev
  let b := (stdOrthonormalBasis ℂ (LinearMap.range ev)).reindex (finCongr hrank)
  choose T hT using fun j ↦ (b j).2
  have hTξ (j) : (T j).1 ξ = (b j : ρ.H) := hT j
  have hTi (j) := mem_intertwinerSpace_iff.mp (T j).2
  have horth : Orthonormal ℂ fun j ↦ (T j).1 ξ := by
    simp only [hTξ]
    exact b.orthonormal.comp_linearIsometry (LinearMap.range ev).subtypeₗᵢ
  refine ⟨fun j ↦ (T j).1, hTi, horth, fun j v w ↦ ?_⟩
  have hadj := mem_intertwinerSpace_iff.mp (intertwiner_adjoint_mem π ρ (T j).1 (T j).2)
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one ((T j).1.adjoint.comp (T j).1) fun g v ↦ by
    rw [ContinuousLinearMap.comp_apply, hTi, hadj, ContinuousLinearMap.comp_apply]
  have h1 (v w : π.H) : ⟪(T j).1 v, (T j).1 w⟫_ℂ = c * ⟪v, w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hc,
      inner_smul_right]
  have h2 : c = 1 := by
    have h3 := h1 ξ ξ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hξ, horth.1 j] at h3
    simpa using h3.symm
  rw [h1, h2, one_mul]

end Orthonormal

section Frobenius

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.FiniteIndex] (hOpen : IsOpen (N : Set G))

/-- [Linearly independent operators T₁, …, Tₙ](hyp:hT) [that intertwine the restriction of π to an
open subgroup N of finite index and a representation σ of N](hyp:hTN) [show that the space of
operators intertwining π and the representation induced from σ has dimension at least n](goal). -/
theorem card_le_finrank_intertwinerSpace_induction (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (σ : GroupUnitaryRepresentation N) [FiniteDimensional ℂ σ.H] {n : ℕ}
    {T : Fin n → (π.H →L[ℂ] σ.H)} (hT : LinearIndependent ℂ T)
    (hTN : ∀ j h w, T j (π.op h.1 w) = σ.op h (T j w)) :
    n ≤ Module.finrank ℂ (intertwinerSpace π (openFiniteIndexHilbertInduction N hOpen σ)) := by
  classical
  have : FiniteDimensional ℂ (openFiniteIndexHilbertInduction N hOpen σ).H :=
    inferInstanceAs (FiniteDimensional ℂ (openFiniteIndexHilbertSpace N σ))
  have := intertwinerSpace_finiteDimensional π (openFiniteIndexHilbertInduction N hOpen σ)
  let Θ₀ (j : Fin n) : π.H →ₗ[ℂ] openFiniteIndexHilbertSpace N σ :=
    { toFun := fun w ↦ WithLp.toLp 2 fun q ↦ T j (π.op q.out w)
      map_add' := fun v w ↦ by
        ext q
        change T j (π.op q.out (v + w)) = T j (π.op q.out v) + T j (π.op q.out w)
        rw [map_add, map_add]
      map_smul' := fun c w ↦ by
        ext q
        change T j (π.op q.out (c • w)) = c • T j (π.op q.out w)
        rw [map_smul, map_smul] }
  have hΘ₀ (j w) (q : openInductionRightCosets N) : Θ₀ j w q = T j (π.op q.out w) := rfl
  let Θ (j : Fin n) : π.H →L[ℂ] (openFiniteIndexHilbertInduction N hOpen σ).H :=
    LinearMap.toContinuousLinearMap (Θ₀ j)
  have hΘ (j) : Θ j ∈ intertwinerSpace π (openFiniteIndexHilbertInduction N hOpen σ) := by
    refine mem_intertwinerSpace_iff.mpr fun g w ↦ ?_
    change Θ₀ j (π.op g w) = openFiniteIndexHilbertAction N hOpen σ g (Θ₀ j w)
    ext q
    rw [openFiniteIndexHilbertAction_apply, hΘ₀, hΘ₀, ← hTN, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← π.map_mul, ← π.map_mul]
    congr 3
    change q.out * g = q.out * g * (Quotient.mk (QuotientGroup.rightRel N) (q.out * g)).out⁻¹ *
      (Quotient.mk (QuotientGroup.rightRel N) (q.out * g)).out
    group
  let Θ' (j : Fin n) : intertwinerSpace π (openFiniteIndexHilbertInduction N hOpen σ) :=
    ⟨Θ j, hΘ j⟩
  have hind : LinearIndependent ℂ Θ' := by
    refine Fintype.linearIndependent_iff.mpr fun b hb ↦ Fintype.linearIndependent_iff.mp hT b ?_
    ext w
    let q₀ : openInductionRightCosets N := Quotient.mk _ 1
    have h1 : ∑ j, b j • Θ₀ j = 0 := by
      ext1 v
      have h2 := DFunLike.congr_fun (congrArg Subtype.val hb) v
      simp only [Θ', Θ, Submodule.coe_sum, Submodule.coe_smul, sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2
    have h2 := congrArg (fun x : openFiniteIndexHilbertSpace N σ ↦ x q₀)
      (LinearMap.congr_fun h1 (π.op q₀.out⁻¹ w))
    simpa [LinearMap.sum_apply, hΘ₀, π.op_op_inv, sum_apply] using h2
  simpa using hind.fintype_card_le_finrank

end Frobenius

section Bounds

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- For [an irreducible unitary representation π](hyp:hπ) and [a unit vector ξ in its
space](hyp:hξ), the [pure state of the full group C*-algebra](goal) given by the coefficient of
ξ. -/
noncomputable def groupPureState {π : GroupUnitaryRepresentation G} (hπ : π.IsIrreducible)
    {ξ : π.H} (hξ : ‖ξ‖ = 1) : PureStateRepresentative.{u, u} (FullGroupCStarAlgebra G) where
  representation :=
    ⟨integratedHilbertRepresentation G π, (isIrreducible_integrated_iff G π).mp hπ⟩
  vector := ξ
  vector_norm := hξ

/-- [If the subgroup N of relatively compact conjugacy classes is open, has finite index and has
relatively compact commutator subgroup](hyp:hOpen,hindex,hcomm), σ is a finite-dimensional
[irreducible representation of N](hyp:hσ) and π [an irreducible representation of G](hyp:hπ) on a
finite-dimensional space, then [the multiplicity of π in the representation induced from σ is at
most its upper multiplicity](goal). -/
theorem multiplicity_le_upperMultiplicity (hOpen : IsOpen (fcSubgroup G : Set G))
    [hindex : (fcSubgroup G).FiniteIndex] [(fcSubgroup G).Normal]
    (hcomm : IsCompact (closure (commutator (fcSubgroup G) : Set (fcSubgroup G))))
    (π : GroupUnitaryRepresentation G) (hπ : π.IsIrreducible) [FiniteDimensional ℂ π.H]
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) (hσ : σ.IsIrreducible)
    [FiniteDimensional ℂ σ.H] {ξ : π.H} (hξ : ‖ξ‖ = 1) :
    (Module.finrank ℂ (intertwinerSpace π
      (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ)) : ℕ∞) ≤
        upperMultiplicityOfPureState (groupPureState G hπ hξ) := by
  classical
  let N := fcSubgroup G
  let ρ := openFiniteIndexHilbertInduction N hOpen σ
  let ρ' (χ : PontryaginDual N) := openFiniteIndexHilbertInduction N hOpen (twistUnitary σ χ)
  let J (χ : PontryaginDual N) := inducedTwistEquiv N hOpen σ χ
  have : FiniteDimensional ℂ ρ.H :=
    inferInstanceAs (FiniteDimensional ℂ (openFiniteIndexHilbertSpace N σ))
  obtain ⟨T, hTN, hTξ, hTi⟩ := exists_orthonormal_intertwiners π ρ hπ hξ
  have hTa (j) (a : FullGroupCStarAlgebra G) (v : π.H) :
      T j (integratedForm G π a v) = integratedForm G ρ a (T j v) :=
    (integratedForm_intertwines_iff G π ρ (T j)).mp (hTN j) a v
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ (intertwinerSpace π ρ)) with h0 | hpos
  · rw [h0]
    exact zero_le
  let j₀ : Fin (Module.finrank ℂ (intertwinerSpace π ρ)) := ⟨0, hpos⟩
  refine le_upperMultiplicityOfPureState fun M U hU hπU ↦ ?_
  -- The induced twists converge to π in the dual.
  have hdual : ∀ᶠ χ in 𝓝 (1 : PontryaginDual N), ∀ hχ : (ρ' χ).IsIrreducible,
      (Quotient.mk (irreducibleRepresentationSetoid (FullGroupCStarAlgebra G))
        ⟨integratedHilbertRepresentation G (ρ' χ),
          (isIrreducible_integrated_iff G (ρ' χ)).mp hχ⟩) ∈ U := by
    induction hU with
    | basic V hV =>
      obtain ⟨a, rfl⟩ := hV
      have ha : integratedForm G π a ≠ 0 := hπU
      obtain ⟨v, hv⟩ : ∃ v, integratedForm G π a v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact ha (ContinuousLinearMap.ext hcon)
      have hTnorm (w : π.H) : ‖T j₀ w‖ = ‖w‖ := by
        rw [@norm_eq_sqrt_re_inner ℂ, hTi, ← @norm_eq_sqrt_re_inner ℂ]
      have hv0 : 0 < ‖integratedForm G π a v‖ := norm_pos_iff.mpr hv
      filter_upwards [eventually_norm_inducedTwist_sub_le N hOpen σ a
        (ε := ‖integratedForm G π a v‖ / (2 * (‖v‖ + 1))) (by positivity)] with χ hχ hirr
      change integratedForm G (ρ' χ) a ≠ 0
      intro hzero
      have h1 := hχ (T j₀ v)
      rw [← hTa] at h1
      change ‖J χ (T j₀ (integratedForm G π a v)) - integratedForm G (ρ' χ) a _‖ ≤ _ at h1
      rw [hzero, zero_apply, sub_zero, LinearIsometryEquiv.norm_map, hTnorm, hTnorm,
        div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
      nlinarith [norm_nonneg v]
    | univ => exact .of_forall fun _ _ ↦ mem_univ _
    | inter V W _ _ hV hW =>
      filter_upwards [hV hπU.1, hW hπU.2] with χ h1 h2 hχ
      exact ⟨h1 hχ, h2 hχ⟩
    | sUnion F _ hF =>
      obtain ⟨V, hV, hπV⟩ := hπU
      filter_upwards [hF V hV hπV] with χ h1 hχ
      exact ⟨V, hV, h1 hχ⟩
  have htests : ∀ᶠ χ in 𝓝 (1 : PontryaginDual N), ∀ a ∈ M.tests, ∀ v,
      ‖J χ (integratedForm G ρ a v) - integratedForm G (ρ' χ) a (J χ v)‖ ≤
        M.tolerance / 2 * ‖v‖ :=
    (Finset.eventually_all M.tests).mpr fun a _ ↦
      eventually_norm_inducedTwist_sub_le N hOpen σ a (half_pos M.tolerance_pos)
  let I := {p : openInductionRightCosets N × openInductionRightCosets N // p.1 ≠ p.2}
  obtain ⟨χ, ⟨h1, h2⟩, hgen⟩ := exists_generic_twist G hOpen hindex hcomm σ (ι := I)
    (g := fun p ↦ p.1.2.out * p.1.1.out⁻¹) (fun p hp ↦ p.2 (by
      rw [← Quotient.out_eq p.1.1, ← Quotient.out_eq p.1.2]
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hp)))
    (W := {χ | _ ∧ _}) (hdual.and htests)
  have hirr : (ρ' χ).IsIrreducible :=
    openFiniteIndexHilbertInduction_isIrreducible N hOpen (twistUnitary σ χ)
      (twistUnitary_isIrreducible hσ χ) fun q q' hq ↦ hgen ⟨(q, q'), hq⟩
  refine ⟨⟨integratedHilbertRepresentation G (ρ' χ),
    (isIrreducible_integrated_iff G (ρ' χ)).mp hirr⟩, h1 hirr, fun j ↦ J χ (T j ξ), fun j ↦ ?_,
    fun i j hij ↦ ?_, fun j a ha ↦ ?_⟩
  · exact ((J χ).norm_map _).trans (hTξ.1 j)
  · exact ((J χ).inner_map_map _ _).trans (hTξ.2 hij)
  · have h3 : (groupPureState G hπ hξ).value a =
        ⟪J χ (T j ξ), J χ (integratedForm G ρ a (T j ξ))⟫_ℂ := by
      rw [LinearIsometryEquiv.inner_map_map, ← hTa, hTi]
      rfl
    rw [h3]
    change ‖_ - ⟪J χ (T j ξ), integratedForm G (ρ' χ) a (J χ (T j ξ))⟫_ℂ‖ < _
    rw [← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    have h4 := h2 a ha (T j ξ)
    have h5 : ‖T j ξ‖ = 1 := hTξ.1 j
    rw [h5, mul_one] at h4
    rw [LinearIsometryEquiv.norm_map, h5, one_mul]
    exact h4.trans_lt (half_lt_self M.tolerance_pos)

/-- [For a group G whose irreducible unitary representations are finite-dimensional](hyp:hMoore),
[suppose that the subgroup N of relatively compact conjugacy classes is open, has finite index and
has relatively compact commutator subgroup](hyp:hOpen,hindex,hcomm). Let π be [an irreducible
representation of G](hyp:hπ), let σ be [an irreducible representation of N](hyp:hσ), let U be [an
isometry that intertwines σ and the restriction of π](hyp:hU), and let ζ be [a unit vector in the
space of σ](hyp:hζ). [Then the upper multiplicity of the vector state of Uζ is at most the
multiplicity of π in the representation induced from σ](goal). -/
theorem upperMultiplicity_le_multiplicity (hMoore : IsMooreGroup G)
    (hOpen : IsOpen (fcSubgroup G : Set G)) [hindex : (fcSubgroup G).FiniteIndex]
    [(fcSubgroup G).Normal]
    (hcomm : IsCompact (closure (commutator (fcSubgroup G) : Set (fcSubgroup G))))
    (π : GroupUnitaryRepresentation G) (hπ : π.IsIrreducible) [FiniteDimensional ℂ π.H]
    (σ : GroupUnitaryRepresentation (fcSubgroup G)) (hσ : σ.IsIrreducible)
    [FiniteDimensional ℂ σ.H] (U : σ.H →ₗᵢ[ℂ] π.H) (hU : ∀ h v, U (σ.op h v) = π.op h.1 (U v))
    {ζ : σ.H} (hζ : ‖ζ‖ = 1) :
    upperMultiplicityOfPureState (groupPureState G hπ ((U.norm_map ζ).trans hζ)) ≤
      (Module.finrank ℂ (intertwinerSpace π
        (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ)) : ℕ∞) := by
  classical
  let N := fcSubgroup G
  let m := Module.finrank ℂ (intertwinerSpace π (openFiniteIndexHilbertInduction N hOpen σ))
  have hξ : ‖U ζ‖ = 1 := (U.norm_map ζ).trans hζ
  let φ := groupPureState G hπ hξ
  by_contra hlt
  rw [not_le] at hlt
  -- Irreducible representations of G with m + 1 orthonormal vectors approximating the state.
  have happrox (M : PureStateNeighborhood (FullGroupCStarAlgebra G)) :
      ∃ (τ : GroupUnitaryRepresentation G) (v : Fin (m + 1) → τ.H), τ.IsIrreducible ∧
        Orthonormal ℂ v ∧ ∀ j, ∀ a ∈ M.tests,
          ‖⟪U ζ, integratedForm G π a (U ζ)⟫_ℂ - ⟪v j, integratedForm G τ a (v j)⟫_ℂ‖ <
            M.tolerance := by
    obtain ⟨ω, v, hv1, hv2, hv3⟩ := exists_approximation_of_lt_upperMultiplicity hlt M
    obtain ⟨r, hr, h1⟩ := exists_group_representation G ω.1
    have h2 : (integratedHilbertRepresentation G (unitaryOfContractive hr)).IsIrreducible := by
      refine ⟨ω.2.1, fun V hV hinv ↦ ω.2.2 V hV fun b x hx ↦ ?_⟩
      rw [← h1]
      exact hinv b x hx
    refine ⟨unitaryOfContractive hr, v, (isIrreducible_integrated_iff G _).mpr h2,
      ⟨hv1, fun i j ↦ hv2 i j⟩, fun j a ha ↦ ?_⟩
    rw [h1]
    exact hv3 j a ha
  let ι := Finset (FullGroupCStarAlgebra G) × ℕ
  let M (i : ι) : PureStateNeighborhood (FullGroupCStarAlgebra G) :=
    ⟨i.1, 1 / ((i.2 : ℝ) + 1), by positivity⟩
  choose τ v hτ hv hvM using fun i : ι ↦ happrox (M i)
  have hτfd (i : ι) : FiniteDimensional ℂ (τ i).H := hMoore ⟨τ i, hτ i⟩
  let l : Ultrafilter ι := Ultrafilter.of atTop
  have hl : (l : Filter ι) ≤ atTop := Ultrafilter.of_le atTop
  -- The coefficients converge uniformly on compact sets.
  have hcoef {Q : Set G} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ i in (l : Filter ι), ∀ j, ∀ g ∈ Q,
        ‖⟪U ζ, π.op g (U ζ)⟫_ℂ - ⟪v i j, (τ i).op g (v i j)⟫_ℂ‖ < ε := by
    obtain ⟨t, δ, hδ, ht⟩ :=
      CoefficientApproximation.exists_tests_of_coefficient.{u, u, u} π hξ hQ hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine hl ((eventually_ge_atTop ((t, k) : ι)).mono fun i hi j ↦ ?_)
    refine ht (τ i) (v i j) ((hv i).1 j) fun a ha ↦ ?_
    refine ((hvM i j a (hi.1 ha)).trans_le ?_).trans hk
    exact one_div_le_one_div_of_le (by positivity) (by simpa using hi.2)
  have hlim (j : Fin (m + 1)) (g : G) :
      Tendsto (fun i ↦ ⟪v i j, (τ i).op g (v i j)⟫_ℂ) l (𝓝 ⟪U ζ, π.op g (U ζ)⟫_ℂ) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hcoef (isCompact_singleton (x := g)) hε] with i hi
    rw [dist_comm, dist_eq_norm]
    exact hi j g rfl
  -- The restrictions to N contain twists of σ.
  let K : Subgroup N := (commutator N).topologicalClosure
  have hK : IsCompact (K : Set N) := hcomm
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hζ0 : ζ ≠ 0 := by
    rw [← norm_ne_zero_iff, hζ]
    exact one_ne_zero
  have htwist : ∀ᶠ i in (l : Filter ι), ∃ (χ : PontryaginDual N) (S : σ.H →L[ℂ] (τ i).H), S ≠ 0 ∧
      ∀ h w, (χ h : ℂ) • S (σ.op h w) = (τ i).op h.1 (S w) := by
    obtain ⟨δ, hδ, h⟩ := exists_intertwiner_of_coefficient_close
      (restrictUnitary σ K.subtype continuous_subtype_val) hζ0
    filter_upwards [hcoef (hK.image continuous_subtype_val) hδ] with i hi
    let τN := restrictUnitary (τ i) N.subtype continuous_subtype_val
    have : FiniteDimensional ℂ τN.H := hτfd i
    obtain ⟨T, hT, hTK⟩ := h (restrictUnitary τN K.subtype continuous_subtype_val) (v i 0)
      fun k ↦ by
        have h1 := hi 0 k.1.1 ⟨k.1, k.2, rfl⟩
        rw [← hU, U.inner_map_map] at h1
        exact h1
    exact exists_twist_intertwiner σ τN (T := T) hT fun k hk w ↦ hTK ⟨k, hk⟩ w
  obtain ⟨T, hT, hTN⟩ :=
    le_finrank_intertwiners_of_tendsto π hπ σ hσ U hU hζ l τ hτ v hv hlim htwist
  have h1 := card_le_finrank_intertwinerSpace_induction N hOpen π σ hT hTN
  exact absurd h1 (by simp [m, N])

end Bounds

section Statement

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- **The Archbold–Kaniuth formula.** [Let G be a locally compact group whose irreducible unitary
representations are finite-dimensional](hyp:hMoore), and suppose that [the subgroup N of the
elements with relatively compact conjugacy classes is open](hyp:hOpen) and [has finite
index](hyp:hindex). [If the irreducible representation σ of N is contained in the restriction of the
irreducible representation π of G](hyp:hcontains), [then the upper multiplicity of π equals the
multiplicity of π in the representation induced from σ](goal) (Archbold and Kaniuth, Illinois J.
Math. 43 (1999), Theorem 2.1). -/
theorem archboldKaniuthMultiplicityStatement (hMoore : IsMooreGroup G)
    (hOpen : IsOpen (fcSubgroup G : Set G)) (hindex : (fcSubgroup G).FiniteIndex)
    (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation (fcSubgroup G))
    (hcontains : ContainsSubrepresentation G π.1 σ.1) :
    groupUpperMultiplicity G π = fcInducedMultiplicity G π.1 σ.1 := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : FiniteDimensional ℂ π.1.H := hMoore π
  obtain ⟨U, hU⟩ := hcontains
  have : FiniteDimensional ℂ σ.1.H := FiniteDimensional.of_injective U.toLinearMap U.injective
  have : (fcSubgroup G).Normal := Toolkit.Tricks.Topology.IsTopologicallyCharacteristic.normal
    Toolkit.Tricks.Topology.isTopologicallyCharacteristic_relativelyCompactConjugacySubgroup
  have hcomm : IsCompact (closure (commutator (fcSubgroup G) : Set (fcSubgroup G))) :=
    Toolkit.Tricks.Topology.hasCompactCommutator_relativelyCompactConjugacySubgroup_of_isMoore
      (Toolkit.Tricks.Topology.legacy_isMoore_iff_paper_isMoore.mpr hMoore)
  obtain ⟨ζ, hζ⟩ := by
    have := σ.2.1
    exact exists_unit_vector_of_nontrivial σ.1.H
  have hξ : ‖U ζ‖ = 1 := (U.norm_map ζ).trans hζ
  have h1 : fcInducedMultiplicity G π.1 σ.1 = (Module.finrank ℂ (intertwinerSpace π.1
      (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ.1)) : ℕ∞) := by
    have : FiniteDimensional ℂ (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ.1).H :=
      inferInstanceAs (FiniteDimensional ℂ (openFiniteIndexHilbertSpace (fcSubgroup G) σ.1))
    have h2 := intertwinerSpace_finiteDimensional π.1
      (openFiniteIndexHilbertInduction (fcSubgroup G) hOpen σ.1)
    refine (openFiniteIndexHilbertMultiplicity_adjoint (fcSubgroup G) hOpen σ.1 π.1).trans ?_
    rw [unitaryMultiplicity, linearDimension, if_pos h2]
  have h3 : groupUpperMultiplicity G π =
      upperMultiplicityOfPureState (groupPureState G π.2 hξ) := by
    have hR : (groupIntegratedRepresentation G π.1).IsIrreducible :=
      (isIrreducible_integrated_iff G π.1).mp π.2
    rw [groupUpperMultiplicity]
    simp only [dif_pos hR]
    exact upperMultiplicityOfPureState_eq_of_unitary (A := FullGroupCStarAlgebra G)
      (canonicalPureStateRepresentative ⟨integratedHilbertRepresentation G π.1, hR⟩) _
      (HilbertRepresentation.unitaryEquivalent_refl _)
  rw [h1, h3]
  exact (upperMultiplicity_le_multiplicity G hMoore hOpen hcomm π.1 π.2 σ.1 σ.2 U hU hζ).antisymm
    (multiplicity_le_upperMultiplicity G hOpen hcomm π.1 π.2 σ.1 σ.2 hξ)

end Statement

end Papers.PedersenFellMooreRanks
