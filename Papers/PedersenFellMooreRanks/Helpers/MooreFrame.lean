module

public import Papers.PedersenFellMooreRanks.Helpers.ApproximateUnitaryEquivalence
public import Papers.PedersenFellMooreRanks.Helpers.GroupMultipliers
public import Papers.PedersenFellMooreRanks.Helpers.MinimalProjection
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage

/-!
# Representations of Moore groups near a representation of locally maximal dimension

Let A be a C*-algebra whose irreducible representations have finite dimension, and let φ be a
nonzero representation of A. The irreducible representations of dimension at most n form a closed
subset of the dual. By Baire's theorem there are an irreducible representation π₀ whose kernel
contains that of φ and an open neighbourhood of π₀ in which all such representations have dimension
at most that of π₀.

For a locally compact group G whose irreducible unitary representations have finite dimension, this
gives an approximate form of all representations close to π₀: on a given compact subset of G and on
a given finite subset of the group C*-algebra they agree with π₀ up to a small error and a unitary
change of the space. Here the representations close to π₀ are those that do not annihilate a given
element a of the group C*-algebra, with φ(a) ≠ 0.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set Filter Topology
open scoped InnerProductSpace CStarAlgebra

section Algebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- [A finite-dimensional irreducible representation of a C*-algebra](hyp:π) [maps the algebra onto
all operators](goal). -/
lemma irreducible_surjective (π : IrreducibleHilbertRepresentation.{u, v} A)
    [hπ : FiniteDimensional ℂ π.1.H] (S : π.1.H →L[ℂ] π.1.H) : ∃ a, π.1.ρ a = S :=
  let _ : FiniteDimensional ℂ π.toLiminary.H := hπ
  LiminaryCharacterization20261113.finiteDimensional_representation_surjective π.toLiminary S

/-- [In a C*-algebra whose irreducible representations have finite dimension](hyp:hfin), [the
irreducible representations of dimension at most n form a closed subset of the dual](goal). -/
theorem isClosed_finrank_le (hfin : IsPreliminaryAlgebra A) (n : ℕ) :
    IsClosed {t : AlgebraDual.{u, u} A | Module.finrank ℂ t.out.1.H ≤ n} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro s hs
  by_contra hcon
  push Not at hcon
  have := hfin s.out
  have hs' : ¬ Module.finrank ℂ s.out.1.H ≤ n := hs
  -- Every element that s does not annihilate is not annihilated by some representation of
  -- dimension at most n.
  have h1 (a : A) (ha : ∀ t : AlgebraDual.{u, u} A, Module.finrank ℂ t.out.1.H ≤ n →
      t.out.1.ρ a = 0) : s.out.1.ρ a = 0 := by
    by_contra hsa
    have hmem (t : AlgebraDual.{u, u} A) : t ∈ kernelOpen a ↔ t.out.1.ρ a ≠ 0 := by
      conv_lhs => rw [← Quotient.out_eq t]
      rfl
    refine hcon (kernelOpen a) (fun t ht htn ↦ (hmem t).mp ht (ha t htn))
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩) ((hmem s).mpr hsa)
  have hsurj := irreducible_surjective s.out
  have : Nontrivial s.out.1.H := s.out.2.1
  obtain ⟨a₀, ha₀⟩ := hsurj 1
  obtain ⟨a, ha, h2⟩ := exists_approximate_unitaryEquivalence
    (ρ := fun t : AlgebraDual.{u, u} A ↦ t.out.1.ρ) hsurj
    (p := fun t ↦ Module.finrank ℂ t.out.1.H ≤ n) (a₀ := a₀) (by rw [ha₀]; exact one_ne_zero)
    (fun t ht _ ↦ ⟨hfin t.out, ht.trans (not_le.mp hs').le⟩) ∅ one_pos
  refine ha (h1 a fun t ht ↦ ?_)
  by_contra hta
  obtain ⟨U, -⟩ := h2 t ht hta
  have h3 := U.toLinearEquiv.finrank_eq
  exact hs (h3.trans_le ht)

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- [A nonzero representation φ](hyp:h0) of [a C*-algebra whose irreducible representations have
finite dimension](hyp:hfin) has [an irreducible representation π and an element a with π(a) ≠ 0 such
that ker φ is contained in ker π, and the dimension of σ is at most that of π for every irreducible
representation σ with σ(a) ≠ 0 whose kernel contains ker φ](goal). -/
theorem exists_irreducible_locally_maximal_finrank (h0 : ∃ a, φ a ≠ 0)
    (hfin : IsPreliminaryAlgebra A) :
    ∃ (π : IrreducibleHilbertRepresentation.{u, u} A) (a : A), (∀ b, φ b = 0 → π.1.ρ b = 0) ∧
      π.1.ρ a ≠ 0 ∧ ∀ σ : IrreducibleHilbertRepresentation.{u, u} A,
        (∀ b, φ b = 0 → σ.1.ρ b = 0) → σ.1.ρ a ≠ 0 →
          Module.finrank ℂ σ.1.H ≤ Module.finrank ℂ π.1.H := by
  classical
  let C := kernelHull φ
  have hB : BaireSpace C := algebraDual_baireSpace isClosed_kernelHull
  have hCn : C.Nonempty := by
    obtain ⟨a, ha⟩ := h0
    obtain ⟨t, ht, _⟩ := kernelHull_inter_nonempty ha
    exact ⟨t, ht⟩
  have : Nonempty C := hCn.to_subtype
  let dim (t : AlgebraDual.{u, u} A) : ℕ := Module.finrank ℂ t.out.1.H
  let F (n : ℕ) : Set C := {t | dim t.1 ≤ n}
  have hF (n : ℕ) : IsClosed (F n) := (isClosed_finrank_le hfin n).preimage continuous_subtype_val
  have hcover : ⋃ n, F n = univ :=
    eq_univ_iff_forall.mpr fun t ↦ mem_iUnion.mpr ⟨dim t.1, le_refl (dim t.1)⟩
  obtain ⟨n, ⟨t, ht⟩⟩ := nonempty_interior_of_iUnion_of_closed hF hcover
  obtain ⟨V, hVF, ⟨V', hV', rfl⟩, htV⟩ := mem_interior.mp ht
  -- A point of the open set with the largest dimension.
  let P (k : ℕ) : Prop := ∃ s : C, s.1 ∈ V' ∧ dim s.1 = k
  have hP : ∃ k, P k := ⟨dim t.1, t, htV, rfl⟩
  have hPn (k : ℕ) (hk : P k) : k ≤ n := by
    obtain ⟨s, hs, rfl⟩ := hk
    exact hVF hs
  obtain ⟨s, hs, hsk⟩ := Nat.findGreatest_spec (P := P) (hPn _ hP.choose_spec) hP.choose_spec
  obtain ⟨a, hsa, haV⟩ := exists_kernelOpen_subset hV' hs
  have hmem (t : AlgebraDual.{u, u} A) (b : A) : b ∈ algebraKernel t ↔ t.out.1.ρ b = 0 := by
    conv_lhs => rw [← Quotient.out_eq t]
    rfl
  refine ⟨s.1.out, a, fun b hb ↦ (hmem _ b).mp (s.2 b hb), fun h ↦ hsa ((hmem _ a).mpr h),
    fun σ hσ hσa ↦ ?_⟩
  let q : AlgebraDual.{u, u} A := Quotient.mk _ σ
  have hq : dim q = Module.finrank ℂ σ.1.H := by
    obtain ⟨U, -⟩ : (q.out).1.UnitaryEquivalent σ.1 := Quotient.exact (Quotient.out_eq q)
    exact U.toLinearEquiv.finrank_eq
  have h2 : P (dim q) := ⟨⟨q, fun b hb ↦ hσ b hb⟩, haV hσa, rfl⟩
  have h3 := Nat.le_findGreatest (hPn _ h2) h2
  rw [← hsk, hq] at h3
  exact h3

end Algebra

section Group

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- For [unitary representations λ and σ of G](hyp:lam,σ), [every element of the group C*-algebra
that λ annihilates is annihilated by σ](goal). -/
def KernelLE (lam σ : GroupUnitaryRepresentation G) : Prop :=
  ∀ a, integratedForm G lam a = 0 → integratedForm G σ a = 0

/-- [Every irreducible representation of the group C*-algebra](hyp:π) [is the integrated form of an
irreducible unitary representation of the group on the same space](goal). -/
lemma exists_irreducible_group_representation
    (π : IrreducibleHilbertRepresentation.{u, u} (FullGroupCStarAlgebra G)) :
    ∃ (ρ : G → π.1.H →L[ℂ] π.1.H) (hρ : HaarConvolution.IsContractiveRepresentation ρ),
      (unitaryOfContractive hρ).IsIrreducible ∧
        integratedForm G (unitaryOfContractive hρ) = π.1.ρ := by
  obtain ⟨ρ, hρ, h1⟩ := exists_group_representation G π.1
  refine ⟨ρ, hρ, (isIrreducible_integrated_iff G _).mpr ?_, h1⟩
  refine ⟨π.2.1, fun V hV hinv ↦ π.2.2 V hV fun b ξ hξ ↦ ?_⟩
  rw [← h1]
  exact hinv b ξ hξ

/-- [The group C*-algebra is mapped onto all operators](goal) by the integrated form of [a
finite-dimensional irreducible unitary representation](hyp:π). -/
lemma integratedForm_surjective (π : GroupIrreducibleRepresentation G)
    [hπ : FiniteDimensional ℂ π.1.H] (S : π.1.H →L[ℂ] π.1.H) : ∃ a, integratedForm G π.1 a = S :=
  @irreducible_surjective _ _ ⟨integratedHilbertRepresentation G π.1,
    (isIrreducible_integrated_iff G _).mp π.2⟩ hπ S

/-- [The irreducible representations whose kernels contain the kernel of a unitary representation
λ](hyp:h) [determine that kernel](goal). -/
lemma integratedForm_eq_zero_of_irreducible (lam : GroupUnitaryRepresentation G)
    {a : FullGroupCStarAlgebra G} (h : ∀ σ : GroupIrreducibleRepresentation G,
      KernelLE lam σ.1 → integratedForm G σ.1 a = 0) : integratedForm G lam a = 0 := by
  refine (apply_eq_zero_iff_kernelHull a).mpr fun t ht ↦ ?_
  induction t using Quotient.inductionOn with
  | h π =>
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_irreducible_group_representation π
    have h3 := h ⟨unitaryOfContractive hρ, h1⟩ fun b hb ↦ by
      rw [h2]
      exact ht b hb
    rw [h2] at h3
    exact h3

/-- [An inequality between sums of squares of norms of vectors given by multipliers](hyp:h) that
holds in the irreducible representations σ whose kernels contain the kernel of λ and that do not
annihilate an element a [holds in λ on the range of λ(a)](goal). -/
theorem sum_norm_sq_multiplier_le (lam : GroupUnitaryRepresentation G)
    (a : FullGroupCStarAlgebra G) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ι → ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H}
    {m' : κ → ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H}
    (hm : ∀ i, IsGroupMultiplier (m i)) (hm' : ∀ i, IsGroupMultiplier (m' i))
    (h : ∀ σ : GroupIrreducibleRepresentation G, KernelLE lam σ.1 → integratedForm G σ.1 a ≠ 0 →
      ∀ w : σ.1.H, ∑ j, ‖m j σ.1 w‖ ^ 2 ≤ ∑ k, ‖m' k σ.1 w‖ ^ 2) (v : lam.H) :
    ∑ j, ‖m j lam (integratedForm G lam a v)‖ ^ 2 ≤
      ∑ k, ‖m' k lam (integratedForm G lam a v)‖ ^ 2 := by
  choose b hb using fun i ↦ hm i a
  choose c hc using fun i ↦ hm' i a
  have h1 := sum_norm_sq_le_of_kernel
    (ρ := fun σ : GroupIrreducibleRepresentation G ↦ integratedForm G σ.1)
    (τ := integratedForm G lam) (p := fun σ ↦ KernelLE lam σ.1)
    (fun a ha ↦ integratedForm_eq_zero_of_irreducible lam ha) b c (fun σ hσ w ↦ by
      simp only [hb, hc]
      by_cases hσa : integratedForm G σ.1 a = 0
      · simp [hσa]
      · exact h σ hσ hσa _) v
  simpa only [hb, hc] using h1

/-- [An inequality ‖m_σw‖ ≤ r‖m'_σw‖ between norms of vectors given by multipliers](hyp:h) that
holds in the irreducible representations σ whose kernels contain the kernel of λ and that do not
annihilate an element a [holds in λ on the range of λ(a)](goal). -/
theorem norm_multiplier_le (lam : GroupUnitaryRepresentation G)
    (a : FullGroupCStarAlgebra G) {m m' : ∀ σ : GroupUnitaryRepresentation G, σ.H →L[ℂ] σ.H}
    (hm : IsGroupMultiplier m) (hm' : IsGroupMultiplier m') {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : GroupIrreducibleRepresentation G, KernelLE lam σ.1 → integratedForm G σ.1 a ≠ 0 →
      ∀ w : σ.1.H, ‖m σ.1 w‖ ≤ r * ‖m' σ.1 w‖) (v : lam.H) :
    ‖m lam (integratedForm G lam a v)‖ ≤ r * ‖m' lam (integratedForm G lam a v)‖ := by
  have h1 (σ : GroupUnitaryRepresentation G) (w : σ.H) :
      ‖((r : ℂ) • m' σ) w‖ = r * ‖m' σ w‖ := by
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
  have h2 := sum_norm_sq_multiplier_le lam a (m := fun _ : Unit ↦ m)
    (m' := fun _ : Unit ↦ fun σ ↦ (r : ℂ) • m' σ) (fun _ ↦ hm) (fun _ ↦ hm'.smul _)
    (fun σ hσ hσa w ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (h σ hσ hσa w) 2) v
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, h1] at h2
  exact le_of_sq_le_sq h2 (by positivity)

/-- Let [G be a locally compact group whose irreducible unitary representations have finite
dimension](hyp:hMoore) and let [λ be a unitary representation of G on a nonzero space](hyp:lam).
[There is an irreducible representation π₀ whose kernel contains that of λ with the following
property. For every compact subset Q of G, every finite subset X of the group C*-algebra and every ε
> 0 there is an element a with λ(a) ≠ 0 such that every irreducible representation σ with σ(a) ≠ 0
whose kernel contains that of λ is unitarily equivalent to π₀ up to an error ε on Q and on
X](goal). -/
theorem exists_group_frame (hMoore : IsMooreGroup G) (lam : GroupUnitaryRepresentation G)
    [Nontrivial lam.H] :
    ∃ π₀ : GroupIrreducibleRepresentation G, KernelLE lam π₀.1 ∧
      ∀ (Q : Set G), IsCompact Q → ∀ (X : Finset (FullGroupCStarAlgebra G)) (ε : ℝ), 0 < ε →
        ∃ a, integratedForm G lam a ≠ 0 ∧ ∀ σ : GroupIrreducibleRepresentation G,
          KernelLE lam σ.1 → integratedForm G σ.1 a ≠ 0 → ∃ U : π₀.1.H ≃ₗᵢ[ℂ] σ.1.H,
            (∀ x ∈ X, ∀ v, ‖integratedForm G σ.1 x (U v) - U (integratedForm G π₀.1 x v)‖ ≤
              ε * ‖v‖) ∧
            ∀ q ∈ Q, ∀ v, ‖σ.1.op q (U v) - U (π₀.1.op q v)‖ ≤ ε * ‖v‖ := by
  classical
  have hfin : IsPreliminaryAlgebra (FullGroupCStarAlgebra G) := fun π ↦ by
    obtain ⟨ρ, hρ, h1, -⟩ := exists_irreducible_group_representation π
    exact hMoore ⟨unitaryOfContractive hρ, h1⟩
  have h0 : ∃ a, integratedForm G lam a ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := blackadar_integrated_form_nondegenerate G lam
    have h2 : (⨆ a : FullGroupCStarAlgebra G,
        LinearMap.range (integratedForm G lam a).toLinearMap) = ⊥ := by
      refine iSup_eq_bot.mpr fun a ↦ ?_
      rw [h a]
      exact LinearMap.range_zero
    rw [h2, IsClosed.submodule_topologicalClosure_eq (by simp)] at h1
    exact bot_ne_top h1
  obtain ⟨π, a₀, hπ, hπa, hmax⟩ := exists_irreducible_locally_maximal_finrank h0 hfin
  obtain ⟨ρ₀, hρ₀, hirr, hint⟩ := exists_irreducible_group_representation π
  let π₀ : GroupIrreducibleRepresentation G := ⟨unitaryOfContractive hρ₀, hirr⟩
  have hfd₀ : FiniteDimensional ℂ π₀.1.H := hfin π
  have hint' : integratedForm G π₀.1 = π.1.ρ := hint
  have hle : KernelLE lam π₀.1 := fun a ha ↦ by
    rw [hint']
    exact hπ a ha
  have hsurj := integratedForm_surjective π₀
  refine ⟨π₀, hle, fun Q hQ X ε hε ↦ ?_⟩
  -- An element that π₀ maps to the identity, and its translates by a finite subset of Q.
  obtain ⟨f₀, hf₀⟩ := hsurj 1
  obtain ⟨t, ht⟩ := exists_finset_norm_op_sub_le f₀ hQ (show 0 < ε / 4 by positivity)
  choose b hb using fun g : G ↦ IsGroupMultiplier.of_group g f₀
  obtain ⟨a, ha, hframe⟩ := exists_approximate_unitaryEquivalence
    (ρ := fun σ : GroupIrreducibleRepresentation G ↦ integratedForm G σ.1) hsurj
    (p := fun σ ↦ KernelLE lam σ.1) (a₀ := a₀) (by rw [hint']; exact hπa)
    (fun σ hσ hσa ↦ ⟨hMoore σ, hmax ⟨integratedHilbertRepresentation G σ.1,
      (isIrreducible_integrated_iff G _).mp σ.2⟩ hσ hσa⟩)
    (insert f₀ (X ∪ t.image b)) (show 0 < ε / 4 by positivity)
  refine ⟨a, fun h ↦ ha (hle a h), fun σ hσ hσa ↦ ?_⟩
  obtain ⟨U, hU⟩ := hframe σ hσ hσa
  refine ⟨U, fun x hx v ↦ (hU x (by simp [hx]) v).trans ?_, fun q hq v ↦ ?_⟩
  · have := norm_nonneg v
    nlinarith
  obtain ⟨g, hg, hgq⟩ := ht q hq
  have h1 := hU f₀ (by simp) v
  have h2 := hU (b g) (by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
                          exact .inr (.inr ⟨g, hg, rfl⟩)) v
  have h3 := hgq σ.1 (U v)
  have h4 := hgq π₀.1 v
  rw [hf₀, one_apply_eq_self] at h1 h4
  rw [hb, hb, hf₀, one_apply_eq_self] at h2
  rw [LinearIsometryEquiv.norm_map] at h3
  have h5 : σ.1.op q (U v) - U (π₀.1.op q v) =
      -σ.1.op q (integratedForm G σ.1 f₀ (U v) - U v) +
      (σ.1.op q (integratedForm G σ.1 f₀ (U v)) - σ.1.op g (integratedForm G σ.1 f₀ (U v))) +
      (σ.1.op g (integratedForm G σ.1 f₀ (U v)) - U (π₀.1.op g v)) -
      U (π₀.1.op q v - π₀.1.op g v) := by
    rw [map_sub, map_sub]
    abel
  rw [h5]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [norm_neg, norm_op_apply, LinearIsometryEquiv.norm_map]
  linarith

end Group

end Papers.PedersenFellMooreRanks
