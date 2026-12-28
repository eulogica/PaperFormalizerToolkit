module

public import Papers.PedersenFellMooreRanks.Helpers.CharacterTwist
public import Papers.PedersenFellMooreRanks.Helpers.OpenFiniteIndexHilbertInduction
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryIntertwiners

/-!
# Limits of representations whose restrictions contain twists of a fixed representation

Let N be a normal subgroup of finite index in a group G, let π be an irreducible unitary
representation of G and σ an irreducible representation of N contained in the restriction of π.
Suppose that the irreducible representations τᵢ of G restrict to N with a constituent σ ⊗ χᵢ, where
χᵢ is a character of N, and that each contains n orthonormal vectors whose diagonal coefficients
converge pointwise to one and the same diagonal coefficient of π, given by a vector in the copy of
σ. Then the space of operators intertwining the restriction of π and σ has dimension at least n.

The projections of the τᵢ-orbits of the n vectors to the constituents σ ⊗ χᵢ lie in the
finite-dimensional space of σ. Their limits along an ultrafilter define n linearly independent
operators from π to the twist of σ by the limit χ of the χᵢ, a character that need not be
continuous. As the space of these operators is not zero, it is isomorphic to the space of operators
from π to σ.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace

/-- [Two vectors in the two families x and y have proportional Gram matrices, with ratio c](hyp:h).
[If the family x spans](hyp:hx), [then some linear map sends x to y](goal). -/
theorem exists_linearMap_of_gram {ι X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {x : ι → X} {y : ι → Y}
    (hx : Submodule.span ℂ (range x) = ⊤) {c : ℂ} (h : ∀ i j, ⟪y i, y j⟫_ℂ = c * ⟪x i, x j⟫_ℂ) :
    ∃ T : X →ₗ[ℂ] Y, ∀ i, T (x i) = y i := by
  classical
  let L := Finsupp.linearCombination ℂ x
  let M := Finsupp.linearCombination ℂ y
  have h1 (a : ι →₀ ℂ) : ⟪M a, M a⟫_ℂ = c * ⟪L a, L a⟫_ℂ := by
    simp only [M, L, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 (a : ι →₀ ℂ) (ha : L a = 0) : M a = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), h1, ha, inner_zero_left, mul_zero]
  have h3 : LinearMap.range L = ⊤ := by rw [Finsupp.range_linearCombination, hx]
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective h3
  refine ⟨M ∘ₗ R, fun i ↦ ?_⟩
  have h4 : M (R (x i) - Finsupp.single i 1) = 0 := h2 _ <| by
    rw [map_sub, ← LinearMap.comp_apply, hR, LinearMap.id_apply, sub_eq_zero]
    simp [L]
  rw [map_sub, sub_eq_zero] at h4
  rw [LinearMap.comp_apply, h4]
  simp [M]

section Constituent

variable {G : Type u} [Group G] [TopologicalSpace G] {N : Subgroup G} [N.FiniteIndex]

/-- Let τ be [an irreducible unitary representation of G](hyp:hτ) on a finite-dimensional space, and
let σ be [an irreducible representation of a subgroup N of finite index](hyp:hσ) for which [some
nonzero operator S intertwines σ and the restriction of τ](hyp:hS,hSN). [Then there are a
contraction P from the space of τ to the space of σ and a number c between 1 and the index of N such
that P intertwines the restriction of τ and σ and, for all v and w, the inner products of Pτ(q)v and
Pτ(q)w over representatives q of the right cosets have sum c⟨v, w⟩](goal). -/
theorem exists_constituent_projection (τ : GroupUnitaryRepresentation G) (hτ : τ.IsIrreducible)
    [FiniteDimensional ℂ τ.H] (σ : GroupUnitaryRepresentation N) (hσ : σ.IsIrreducible)
    [FiniteDimensional ℂ σ.H] {S : σ.H →L[ℂ] τ.H} (hS : S ≠ 0)
    (hSN : ∀ h v, S (σ.op h v) = τ.op h.1 (S v)) :
    ∃ (P : τ.H →L[ℂ] σ.H) (c : ℝ), 1 ≤ c ∧ c ≤ Fintype.card (openInductionRightCosets N) ∧
      (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ h v, P (τ.op h.1 v) = σ.op h (P v)) ∧
      ∀ v w, ∑ q : openInductionRightCosets N, ⟪P (τ.op q.out v), P (τ.op q.out w)⟫_ℂ =
        c * ⟪v, w⟫_ℂ := by
  have := hσ.1
  have := hτ.1
  have hadj (h : N) (v : τ.H) : S.adjoint (τ.op h.1 v) = σ.op h (S.adjoint v) := by
    refine ext_inner_left ℂ fun u ↦ ?_
    have h1 : σ.op h (S.adjoint v) = σ.op h⁻¹⁻¹ (S.adjoint v) := by rw [inv_inv]
    have h2 : τ.op h.1 v = τ.op (h⁻¹ : N).1⁻¹ v := by rw [Subgroup.coe_inv, inv_inv]
    rw [ContinuousLinearMap.adjoint_inner_right, h1, ← σ.inner_op_left,
      ContinuousLinearMap.adjoint_inner_right, hSN, τ.inner_op_left, ← h2]
  obtain ⟨a, ha⟩ := hσ.exists_eq_smul_one (S.adjoint.comp S) fun h v ↦ by
    rw [ContinuousLinearMap.comp_apply, hSN, hadj, ContinuousLinearMap.comp_apply]
  obtain ⟨u, hu⟩ : ∃ u, S u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS (ContinuousLinearMap.ext hcon)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (map_zero S)
  have hnorm (v : σ.H) : ((‖S v‖ ^ 2 : ℝ) : ℂ) = a * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪v, S.adjoint (S v)⟫_ℂ = a * ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.comp_apply, ha, inner_smul_right]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  let r : ℝ := ‖S u‖ / ‖u‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hu0)
  have har : a = ((r ^ 2 : ℝ) : ℂ) := by
    have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
    rw [div_pow, Complex.ofReal_div, eq_div_iff h1, hnorm]
  have hSv (v : σ.H) : ‖S v‖ = r * ‖v‖ := by
    have h1 := hnorm v
    rw [har, ← Complex.ofReal_mul, Complex.ofReal_inj, ← mul_pow] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1
  let P : τ.H →L[ℂ] σ.H := ((r⁻¹ : ℝ) : ℂ) • S.adjoint
  have hPS (v : σ.H) : P (((r⁻¹ : ℝ) : ℂ) • S v) = v := by
    change ((r⁻¹ : ℝ) : ℂ) • S.adjoint (((r⁻¹ : ℝ) : ℂ) • S v) = v
    have h1 := ha v
    rw [ContinuousLinearMap.comp_apply] at h1
    rw [map_smul, h1, har, smul_smul, smul_smul]
    have h2 : ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) = 1 := by
      norm_cast
      field_simp
    rw [← mul_assoc] at h2
    rw [h2, one_smul]
  have hPnorm (v : τ.H) : ‖P v‖ ≤ ‖v‖ := by
    change ‖((r⁻¹ : ℝ) : ℂ) • S.adjoint v‖ ≤ ‖v‖
    have h1 : ‖S.adjoint‖ ≤ r := by
      rw [LinearIsometryEquiv.norm_map]
      exact S.opNorm_le_bound hr.le fun v ↦ (hSv v).le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr]
    exact (S.adjoint.le_opNorm v).trans (by gcongr)
  have hPN (h : N) (v : τ.H) : P (τ.op h.1 v) = σ.op h (P v) := by
    change ((r⁻¹ : ℝ) : ℂ) • S.adjoint (τ.op h.1 v) = σ.op h (((r⁻¹ : ℝ) : ℂ) • S.adjoint v)
    rw [hadj, map_smul]
  -- The sum over the cosets is invariant under G.
  let B (v w : τ.H) : ℂ :=
    ∑ q : openInductionRightCosets N, ⟪P (τ.op q.out v), P (τ.op q.out w)⟫_ℂ
  let A : τ.H →L[ℂ] τ.H :=
    ∑ q : openInductionRightCosets N, (P.comp (τ.op q.out)).adjoint.comp (P.comp (τ.op q.out))
  have hA (v w : τ.H) : ⟪v, A w⟫_ℂ = B v w := by
    simp only [A, B, sum_apply, inner_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hB (g : G) (v w : τ.H) : B (τ.op g v) (τ.op g w) = B v w := by
    have h1 (q : openInductionRightCosets N) (v : τ.H) : P (τ.op q.out (τ.op g v)) =
        σ.op (openInductionCoefficient N (q.out * g))
          (P (τ.op (openInductionRightTranslate N g q).out v)) := by
      rw [← hPN, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← τ.map_mul, ← τ.map_mul,
        openInductionRightTranslate_apply]
      congr 3
      change q.out * g = q.out * g * (Quotient.mk (QuotientGroup.rightRel N) (q.out * g)).out⁻¹ *
        (Quotient.mk (QuotientGroup.rightRel N) (q.out * g)).out
      group
    simp only [B, h1, σ.inner_op_op]
    exact Equiv.sum_comp (openInductionRightTranslate N g)
      (fun q ↦ ⟪P (τ.op q.out v), P (τ.op q.out w)⟫_ℂ)
  obtain ⟨c, hc⟩ := hτ.exists_eq_smul_one A fun g w ↦ by
    refine ext_inner_left ℂ fun v ↦ ?_
    have h1 : τ.op g (A w) = τ.op g⁻¹⁻¹ (A w) := by rw [inv_inv]
    have h2 : v = τ.op g (τ.op g⁻¹ v) := (τ.op_op_inv g v).symm
    rw [hA, h1, ← τ.inner_op_left, hA]
    conv_lhs => rw [h2, hB]
  have hBc (v w : τ.H) : B v w = c * ⟪v, w⟫_ℂ := by rw [← hA, hc, inner_smul_right]
  have hBself (v : τ.H) :
      B v v = ((∑ q : openInductionRightCosets N, ‖P (τ.op q.out v)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [B, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  let q₀ : openInductionRightCosets N := Quotient.mk _ 1
  let e : σ.H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hu0
  let v₀ : τ.H := τ.op q₀.out⁻¹ (((r⁻¹ : ℝ) : ℂ) • S e)
  have hv₀ : ‖v₀‖ = 1 := by
    rw [τ.norm_op, norm_smul, hSv, he, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hr.ne']
  have hPv₀ : P (τ.op q₀.out v₀) = e := by rw [τ.op_op_inv, hPS]
  let d : ℝ := ∑ q : openInductionRightCosets N, ‖P (τ.op q.out v₀)‖ ^ 2
  have hcd : c = (d : ℂ) := by
    have h1 := hBc v₀ v₀
    rw [hBself, inner_self_eq_norm_sq_to_K, hv₀] at h1
    simpa [d] using h1.symm
  refine ⟨P, d, ?_, ?_, hPnorm, hPN, fun v w ↦ by rw [← hcd]; exact hBc v w⟩
  · calc (1 : ℝ) = ‖P (τ.op q₀.out v₀)‖ ^ 2 := by rw [hPv₀, he, one_pow]
      _ ≤ d := Finset.single_le_sum (f := fun q ↦ ‖P (τ.op (Quotient.out q) v₀)‖ ^ 2)
        (fun q _ ↦ by positivity) (Finset.mem_univ q₀)
  · calc d ≤ ∑ _q : openInductionRightCosets N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have h1 := hPnorm (τ.op q.out v₀)
          rw [τ.norm_op, hv₀] at h1
          exact pow_le_one₀ (norm_nonneg _) h1
      _ = Fintype.card (openInductionRightCosets N) := by simp

end Constituent

/-- [The translates of a nonzero vector ξ](hyp:hξ) in the finite-dimensional space of [an
irreducible unitary representation](hyp:hπ) [span the space](goal). -/
lemma span_translates_eq_top {G : Type u} [Group G] [TopologicalSpace G]
    {π : GroupUnitaryRepresentation G} (hπ : π.IsIrreducible) [FiniteDimensional ℂ π.H] {ξ : π.H}
    (hξ : ξ ≠ 0) : Submodule.span ℂ (range fun g ↦ π.op g ξ) = ⊤ := by
  let V : Submodule ℂ π.H := Submodule.span ℂ (range fun g ↦ π.op g ξ)
  have hV (g : G) (w : π.H) (hw : w ∈ V) : π.op g w ∈ V := by
    have h1 : V ≤ V.comap (π.op g).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g', rfl⟩
      refine Submodule.subset_span ⟨g * g', ?_⟩
      change π.op (g * g') ξ = π.op g (π.op g' ξ)
      rw [π.map_mul, mul_apply_eq_comp]
    exact h1 hw
  refine (hπ.2 V V.closed_of_finiteDimensional hV).resolve_left fun h ↦ hξ ?_
  have h1 : ξ ∈ V := Submodule.subset_span ⟨1, by simp [π.map_one]⟩
  rw [h] at h1
  exact (Submodule.mem_bot ℂ).mp h1

section Limit

variable {G : Type u} [Group G] [TopologicalSpace G] {N : Subgroup G} [N.Normal] [N.FiniteIndex]

/-- Let π be [an irreducible unitary representation of G](hyp:hπ), let σ be [an irreducible
representation of N](hyp:hσ), both on finite-dimensional spaces, and let U be [an isometry from the
space of σ to that of π that intertwines σ and the restriction of π](hyp:hU). Let τᵢ be [irreducible
unitary representations of G](hyp:hτ) on finite-dimensional spaces, indexed by a set with an
ultrafilter l, [each with n orthonormal vectors](hyp:hv). [If the diagonal coefficients of these
vectors converge pointwise along l to that of Uζ](hyp:hlim), where ζ is [a unit vector](hyp:hζ), and
[if for l-almost all i some nonzero operator intertwines the twist of σ by a character of N and the
restriction of τᵢ](hyp:htwist), [then the space of the operators that intertwine the restriction of
π and σ has dimension at least n](goal). -/
theorem le_finrank_intertwiners_of_tendsto (π : GroupUnitaryRepresentation G)
    (hπ : π.IsIrreducible) [FiniteDimensional ℂ π.H] (σ : GroupUnitaryRepresentation N)
    (hσ : σ.IsIrreducible) [FiniteDimensional ℂ σ.H] (U : σ.H →ₗᵢ[ℂ] π.H)
    (hU : ∀ h v, U (σ.op h v) = π.op h.1 (U v)) {ζ : σ.H} (hζ : ‖ζ‖ = 1)
    {ι : Type*} (l : Ultrafilter ι) (τ : ι → GroupUnitaryRepresentation G)
    (hτ : ∀ i, (τ i).IsIrreducible) [∀ i, FiniteDimensional ℂ (τ i).H] {n : ℕ}
    (v : ∀ i, Fin n → (τ i).H) (hv : ∀ i, Orthonormal ℂ (v i))
    (hlim : ∀ j g, Tendsto (fun i ↦ ⟪v i j, (τ i).op g (v i j)⟫_ℂ) l
      (𝓝 ⟪U ζ, π.op g (U ζ)⟫_ℂ))
    (htwist : ∀ᶠ i in (l : Filter ι), ∃ (χ : PontryaginDual N) (S : σ.H →L[ℂ] (τ i).H), S ≠ 0 ∧
      ∀ h w, (χ h : ℂ) • S (σ.op h w) = (τ i).op h.1 (S w)) :
    ∃ T : Fin n → (π.H →L[ℂ] σ.H), LinearIndependent ℂ T ∧
      ∀ j h w, T j (π.op h.1 w) = σ.op h (T j w) := by
  classical
  let m : ℝ := Fintype.card (openInductionRightCosets N)
  -- The projections of the representations to the constituents.
  have hproj (i : ι) : ∃ (χ : PontryaginDual N) (P : (τ i).H →L[ℂ] σ.H) (c : ℝ),
      (∀ w, ‖P w‖ ≤ ‖w‖) ∧
      ((∃ (χ : PontryaginDual N) (S : σ.H →L[ℂ] (τ i).H), S ≠ 0 ∧
        ∀ h w, (χ h : ℂ) • S (σ.op h w) = (τ i).op h.1 (S w)) →
      1 ≤ c ∧ c ≤ m ∧ (∀ h w, P ((τ i).op h.1 w) = (χ h : ℂ) • σ.op h (P w)) ∧
      ∀ w w', ∑ q : openInductionRightCosets N,
        ⟪P ((τ i).op q.out w), P ((τ i).op q.out w')⟫_ℂ = c * ⟪w, w'⟫_ℂ) := by
    by_cases hi : ∃ (χ : PontryaginDual N) (S : σ.H →L[ℂ] (τ i).H), S ≠ 0 ∧
        ∀ h w, (χ h : ℂ) • S (σ.op h w) = (τ i).op h.1 (S w)
    · obtain ⟨χ, S, hS, hSN⟩ := hi
      have : FiniteDimensional ℂ (twistUnitary σ χ).H := inferInstanceAs (FiniteDimensional ℂ σ.H)
      obtain ⟨P, c, h1, h2, h3, h4, h5⟩ := exists_constituent_projection (τ i) (hτ i)
        (twistUnitary σ χ) (twistUnitary_isIrreducible hσ χ) (S := S) hS fun h w ↦
          (map_smul S (χ h : ℂ) (σ.op h w)).trans (hSN h w)
      exact ⟨χ, P, c, h3, fun _ ↦ ⟨h1, h2, h4, h5⟩⟩
    · exact ⟨1, 0, 1, fun w ↦ by simp, fun h ↦ absurd h hi⟩
  choose χ P c hPn hP using hproj
  have hgood : ∀ᶠ i in (l : Filter ι), 1 ≤ c i ∧ c i ≤ m ∧
      (∀ h w, P i ((τ i).op h.1 w) = (χ i h : ℂ) • σ.op h (P i w)) ∧
      ∀ w w', ∑ q : openInductionRightCosets N,
        ⟪P i ((τ i).op q.out w), P i ((τ i).op q.out w')⟫_ℂ = c i * ⟪w, w'⟫_ℂ :=
    htwist.mono hP
  -- The limits along the ultrafilter.
  have hs (j : Fin n) (g : G) : ∃ s : σ.H,
      Tendsto (fun i ↦ P i ((τ i).op g (v i j))) l (𝓝 s) := by
    obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : σ.H) 1).ultrafilter_le_nhds'
      (l.map fun i ↦ P i ((τ i).op g (v i j))) (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun i ↦ by
        rw [mem_preimage, mem_closedBall_zero_iff]
        refine (hPn i _).trans ?_
        rw [(τ i).norm_op, (hv i).1]))
    exact ⟨s, hs⟩
  choose s hs using hs
  have hχ (h : N) : ∃ z : Circle, Tendsto (fun i ↦ χ i h) l (𝓝 z) := by
    obtain ⟨z, -, hz⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).ultrafilter_le_nhds'
      (l.map fun i ↦ χ i h) Filter.univ_mem
    exact ⟨z, hz⟩
  choose χ' hχ' using hχ
  obtain ⟨c', hc'1, hc'⟩ : ∃ c' : ℝ, 1 ≤ c' ∧ Tendsto c l (𝓝 c') := by
    obtain ⟨c', hc', h⟩ := (isCompact_Icc : IsCompact (Icc 1 m)).ultrafilter_le_nhds'
      (l.map c) (hgood.mono fun i hi ↦ ⟨hi.1, hi.2.1⟩)
    exact ⟨c', hc'.1, h⟩
  have hs1 (j : Fin n) (h : N) (g : G) : s j (h.1 * g) = (χ' h : ℂ) • σ.op h (s j g) := by
    refine tendsto_nhds_unique (hs j (h.1 * g)) (Tendsto.congr' ?_
      (((continuous_subtype_val.tendsto _).comp (hχ' h)).smul
        (((σ.op h).continuous.tendsto _).comp (hs j g))))
    filter_upwards [hgood] with i hi
    rw [(τ i).map_mul, mul_apply_eq_comp, hi.2.2.1]
    rfl
  have hs2 (j k : Fin n) (g g' : G) {z : ℂ}
      (hz : Tendsto (fun i ↦ ⟪(τ i).op g (v i j), (τ i).op g' (v i k)⟫_ℂ) l (𝓝 z)) :
      ∑ q : openInductionRightCosets N, ⟪s j (q.out * g), s k (q.out * g')⟫_ℂ = c' * z := by
    have h1 : Tendsto (fun i ↦ ∑ q : openInductionRightCosets N,
        ⟪P i ((τ i).op (q.out * g) (v i j)), P i ((τ i).op (q.out * g') (v i k))⟫_ℂ) l
        (𝓝 (∑ q : openInductionRightCosets N, ⟪s j (q.out * g), s k (q.out * g')⟫_ℂ)) :=
      tendsto_finsetSum _ fun q _ ↦ (hs j _).inner (hs k _)
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_
      (((Complex.continuous_ofReal.tendsto _).comp hc').mul hz))
    filter_upwards [hgood] with i hi
    simp only [(τ i).map_mul, mul_apply_eq_comp, hi.2.2.2]
    rfl
  let ξ := U ζ
  have hξ : ξ ≠ 0 := by
    rw [← norm_ne_zero_iff, U.norm_map, hζ]
    exact one_ne_zero
  let y (j : Fin n) (g : G) : PiLp 2 fun _ : openInductionRightCosets N ↦ σ.H :=
    WithLp.toLp 2 fun q ↦ s j (q.out * g)
  have hy (j : Fin n) (g g' : G) : ⟪y j g, y j g'⟫_ℂ = c' * ⟪π.op g ξ, π.op g' ξ⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine hs2 j j g g' ?_
    rw [π.inner_op_left, ← mul_apply_eq_comp, ← π.map_mul]
    refine (hlim j (g⁻¹ * g')).congr fun i ↦ ?_
    rw [(τ i).inner_op_left, ← mul_apply_eq_comp, ← (τ i).map_mul]
  have horth (j k : Fin n) : ⟪y j 1, y k 1⟫_ℂ = c' * if j = k then 1 else 0 := by
    rw [PiLp.inner_apply]
    refine hs2 j k 1 1 (tendsto_const_nhds.congr fun i ↦ ?_)
    rw [(τ i).inner_op_op]
    exact ((orthonormal_iff_ite.mp (hv i)) j k).symm
  have hspan := span_translates_eq_top hπ hξ
  choose T₁ hT₁ using fun j ↦ exists_linearMap_of_gram hspan (hy j)
  let q₀ : openInductionRightCosets N := Quotient.mk _ 1
  let T₀ (j : Fin n) : π.H →ₗ[ℂ] σ.H :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : openInductionRightCosets N ↦ σ.H) q₀).toLinearMap ∘ₗ
      T₁ j ∘ₗ (π.op q₀.out⁻¹).toLinearMap
  have hT₀ (j : Fin n) (g : G) : T₀ j (π.op g ξ) = s j g := by
    change T₁ j (π.op q₀.out⁻¹ (π.op g ξ)) q₀ = _
    rw [← mul_apply_eq_comp, ← π.map_mul, hT₁]
    change s j (q₀.out * (q₀.out⁻¹ * g)) = s j g
    rw [mul_inv_cancel_left]
  have hT₀N (j : Fin n) (h : N) (w : π.H) :
      T₀ j (π.op h.1 w) = (χ' h : ℂ) • σ.op h (T₀ j w) := by
    have h1 : T₀ j ∘ₗ (π.op h.1).toLinearMap =
        (χ' h : ℂ) • ((σ.op h).toLinearMap ∘ₗ T₀ j) := by
      refine LinearMap.ext_on_range hspan fun g ↦ ?_
      change T₀ j (π.op h.1 (π.op g ξ)) = (χ' h : ℂ) • σ.op h (T₀ j (π.op g ξ))
      rw [← mul_apply_eq_comp, ← π.map_mul, hT₀, hT₀, hs1]
    exact LinearMap.congr_fun h1 w
  have hT₀ind (b : Fin n → ℂ) (hb : ∀ w, ∑ j, b j • T₀ j w = 0) (k : Fin n) : b k = 0 := by
    have h1 : ∑ j, b j • y j 1 = 0 := by
      ext q
      have h2 : (∑ j, b j • y j 1) q = ∑ j, b j • s j (q.out * 1) :=
        map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : openInductionRightCosets N ↦ σ.H) q)
          (fun j ↦ b j • y j 1) Finset.univ
      rw [h2]
      have h3 := hb (π.op (q.out * 1) ξ)
      simp only [hT₀] at h3
      exact h3
    have h2 : ⟪y k 1, ∑ j, b j • y j 1⟫_ℂ = b k * c' := by
      simp only [inner_sum, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, inner_zero_right] at h2
    have h3 : (c' : ℂ) ≠ 0 := by exact_mod_cast (by linarith : c' ≠ 0)
    exact (mul_eq_zero.mp h2.symm).resolve_right h3
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j ↦ j.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  let j₀ : Fin n := ⟨0, hn⟩
  -- One of the operators gives an equivalence between σ and a conjugate of its twist.
  obtain ⟨g, hg⟩ : ∃ g, T₀ j₀ (π.op g ξ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : T₀ j₀ = 0 := LinearMap.ext_on_range hspan hcon
    have h2 := hT₀ind (Pi.single j₀ 1) (fun w ↦ by simp [Pi.single_apply, h1]) j₀
    simp at h2
  let κ (h : N) : N := ⟨g * h.1 * g⁻¹, (inferInstance : N.Normal).conj_mem h.1 h.2 g⟩
  have hκ (h : N) (w : π.H) : π.op g (π.op h.1 w) = π.op (κ h).1 (π.op g w) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← π.map_mul, ← π.map_mul]
    congr 2
    change g * h.1 = g * h.1 * g⁻¹ * g
    group
  let R : σ.H →ₗ[ℂ] σ.H := T₀ j₀ ∘ₗ (π.op g).toLinearMap ∘ₗ U.toLinearMap
  have hR (h : N) (w : σ.H) : R (σ.op h w) = (χ' (κ h) : ℂ) • σ.op (κ h) (R w) := by
    change T₀ j₀ (π.op g (U (σ.op h w))) = (χ' (κ h) : ℂ) • σ.op (κ h) (T₀ j₀ (π.op g (U w)))
    rw [hU, hκ, hT₀N]
  have hRker : LinearMap.ker R = ⊥ := by
    refine (hσ.2 (LinearMap.ker R) (Submodule.closed_of_finiteDimensional _)
      fun h w hw ↦ ?_).resolve_right fun h ↦ hg ?_
    · rw [LinearMap.mem_ker] at hw ⊢
      rw [hR, hw, map_zero, smul_zero]
    · have h1 : ζ ∈ LinearMap.ker R := by rw [h]; exact Submodule.mem_top
      exact h1
  let Re : σ.H ≃ₗ[ℂ] σ.H := LinearEquiv.ofInjectiveEndo R (LinearMap.ker_eq_bot.mp hRker)
  have hRe (h : N) (w : σ.H) : Re (σ.op h w) = (χ' (κ h) : ℂ) • σ.op (κ h) (Re w) := hR h w
  let T (j : Fin n) : π.H →L[ℂ] σ.H := LinearMap.toContinuousLinearMap
    (Re.symm.toLinearMap ∘ₗ T₀ j ∘ₗ (π.op g).toLinearMap)
  have hT (j : Fin n) (w : π.H) : T j w = Re.symm (T₀ j (π.op g w)) := rfl
  refine ⟨T, Fintype.linearIndependent_iff.mpr fun b hb k ↦ hT₀ind b (fun w ↦ ?_) k,
    fun j h w ↦ ?_⟩
  · have h1 := congrArg Re (DFunLike.congr_fun hb (π.op g⁻¹ w))
    simpa [sum_apply, hT, π.op_op_inv] using h1
  · apply Re.injective
    rw [hRe, hT, hT, Re.apply_symm_apply, Re.apply_symm_apply, hκ, hT₀N]

end Limit

end Papers.PedersenFellMooreRanks
