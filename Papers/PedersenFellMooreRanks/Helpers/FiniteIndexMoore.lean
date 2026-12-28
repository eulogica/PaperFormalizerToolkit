module
public import Papers.PedersenFellMooreRanks.Helpers.SchurLemma
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Irreducible representations and subgroups of finite index

Let H be a subgroup of finite index in G, and let π be an irreducible unitary representation of G,
of any dimension. For every closed H-invariant subspace V, the average over G/H of the projections
onto the translates of V is a scalar, and it is at least 1 when V is not zero. Hence the restriction
of π to H has a minimal closed invariant subspace V, and π acts on the finite sum of the translates
of V. If every irreducible representation of H is finite-dimensional, so is π.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Set
open scoped InnerProductSpace

namespace StronglyContinuousUnitaryRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For [a unitary representation π](hyp:π) and [a complete subspace V](hyp:V) [invariant under
π](hyp:hV), the [subrepresentation on V](goal). -/
noncomputable def subrepresentation (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (V : Submodule ℂ π.H) [CompleteSpace V] (hV : ∀ x, ∀ ξ ∈ V, π.op x ξ ∈ V) :
    StronglyContinuousUnitaryRepresentation.{u, v} G where
  H := V
  op := fun x ↦ ((π.op x).comp V.subtypeL).codRestrict V fun ξ ↦ hV x ξ ξ.2
  map_one := by
    ext ξ
    exact congrArg (fun A : π.H →L[ℂ] π.H ↦ A ξ) π.map_one
  map_mul := fun x y ↦ by
    ext ξ
    exact congrArg (fun A : π.H →L[ℂ] π.H ↦ A ξ) (π.map_mul x y)
  isUnitary := fun x ↦ by
    have h1 : star (((π.op x).comp V.subtypeL).codRestrict V fun ξ ↦ hV x ξ ξ.2) =
        ((π.op x⁻¹).comp V.subtypeL).codRestrict V fun ξ ↦ hV x⁻¹ ξ ξ.2 := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun ξ η ↦ ?_) |>.symm
      change ⟪π.op x⁻¹ (ξ : π.H), (η : π.H)⟫_ℂ = ⟪(ξ : π.H), π.op x (η : π.H)⟫_ℂ
      rw [π.inner_op_left, inv_inv]
    rw [h1]
    constructor
    · ext ξ
      exact π.op_inv_op x ξ
    · ext ξ
      exact π.op_op_inv x ξ
  stronglyContinuous := fun ξ ↦ (π.stronglyContinuous ξ).subtype_mk _

/-- [The subrepresentation on a nonzero closed invariant subspace V](hyp:hV,hVc,hV0) [without proper
nonzero closed invariant subspaces](hyp:hmin) [is irreducible](goal). -/
lemma isIrreducible_subrepresentation (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (V : Submodule ℂ π.H) [CompleteSpace V] (hV : ∀ x, ∀ ξ ∈ V, π.op x ξ ∈ V)
    (hVc : IsClosed (V : Set π.H)) (hV0 : V ≠ ⊥)
    (hmin : ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ x, ∀ ξ ∈ W, π.op x ξ ∈ W) →
      W ≤ V → W = ⊥ ∨ W = V) : (π.subrepresentation V hV).IsIrreducible := by
  refine ⟨(Submodule.nontrivial_iff_ne_bot).mpr hV0, fun (W : Submodule ℂ V) hW hinv ↦ ?_⟩
  have h1 : IsClosed ((W.map V.subtype : Submodule ℂ π.H) : Set π.H) := by
    change IsClosed ((V.subtype : V → π.H) '' (W : Set V))
    exact hVc.isClosedEmbedding_subtypeVal.isClosedMap _ hW
  have h3 : ∀ x, ∀ ξ ∈ W.map V.subtype, π.op x ξ ∈ W.map V.subtype := by
    rintro x _ ⟨w, hw, rfl⟩
    exact ⟨(π.subrepresentation V hV).op x w, hinv x w hw, rfl⟩
  rcases hmin (W.map V.subtype) h1 h3 (Submodule.map_subtype_le V W) with h2 | h2
  · left
    exact Submodule.map_injective_of_injective V.injective_subtype
      (h2.trans (Submodule.map_bot _).symm)
  · right
    exact Submodule.map_injective_of_injective V.injective_subtype
      (h2.trans (Submodule.map_subtype_top V).symm)

/-- For [a unitary representation π of G](hyp:π) and [a subgroup H](hyp:H), the [restriction of π to
H](goal). -/
def restrictSubgroup (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (H : Subgroup G) :
    StronglyContinuousUnitaryRepresentation.{u, v} H where
  H := π.H
  op := fun h ↦ π.op h
  map_one := π.map_one
  map_mul := fun a b ↦ π.map_mul a b
  isUnitary := fun h ↦ π.isUnitary h
  stronglyContinuous := fun ξ ↦ (π.stronglyContinuous ξ).comp continuous_subtype_val

end StronglyContinuousUnitaryRepresentation

namespace FiniteIndexClifford

variable {G : Type u} [Group G] [TopologicalSpace G]
  (π : StronglyContinuousUnitaryRepresentation.{u, v} G) (H : Subgroup G) [H.FiniteIndex]

/-- For [an operator P](hyp:P), the [sum of its conjugates by representatives of the cosets of
H](goal). -/
noncomputable def cosetSum (P : π.H →L[ℂ] π.H) : π.H →L[ℂ] π.H :=
  ∑ᶠ q : G ⧸ H, π.op q.out * P * π.op q.out⁻¹

/-- [For an operator P that commutes with H](hyp:hP), [the sum of its conjugates over the cosets of
H commutes with G](goal). -/
lemma cosetSum_op {P : π.H →L[ℂ] π.H} (hP : ∀ h ∈ H, P * π.op h = π.op h * P) (x : G) :
    cosetSum π H P * π.op x = π.op x * cosetSum π H P := by
  have := H.fintypeQuotientOfFiniteIndex
  have h1 (g : G) : π.op g * P * π.op g⁻¹ =
      π.op (g : G ⧸ H).out * P * π.op (g : G ⧸ H).out⁻¹ := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [hh, π.map_mul, mul_inv_rev, π.map_mul]
    have h2 : π.op (h : G) * π.op (h : G)⁻¹ = 1 := by rw [← π.map_mul, mul_inv_cancel, π.map_one]
    calc π.op g * P * π.op g⁻¹ = π.op g * P * (π.op h * π.op (h : G)⁻¹) * π.op g⁻¹ := by
          rw [h2, mul_one]
      _ = π.op g * (P * π.op h) * π.op (h : G)⁻¹ * π.op g⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [hP h h.2]; simp only [mul_assoc]
  have h2 : π.op x * cosetSum π H P * π.op x⁻¹ = cosetSum π H P := by
    rw [cosetSum, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp (MulAction.toPerm x : Equiv.Perm (G ⧸ H)) fun q : G ⧸ H ↦
      π.op q.out * P * π.op q.out⁻¹]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h3 : (MulAction.toPerm x : Equiv.Perm (G ⧸ H)) q = ((x * q.out : G) : G ⧸ H) := by
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out]
      rfl
    rw [h3, ← h1, mul_inv_rev, π.map_mul, π.map_mul]
    simp only [mul_assoc]
  have h3 : π.op x⁻¹ * π.op x = 1 := by rw [← π.map_mul, inv_mul_cancel, π.map_one]
  calc cosetSum π H P * π.op x = π.op x * cosetSum π H P * (π.op x⁻¹ * π.op x) := by
        conv_lhs => rw [← h2]
        simp only [mul_assoc]
    _ = π.op x * cosetSum π H P := by rw [h3, mul_one]

/-- For [a subspace V](hyp:V) and [a vector ξ](hyp:ξ), the [energy](goal) is the sum over the cosets
of H of the squared norms of the projections onto V of the translates of ξ. -/
noncomputable def energy (V : Submodule ℂ π.H) [V.HasOrthogonalProjection] (ξ : π.H) : ℝ :=
  ∑ᶠ q : G ⧸ H, ‖V.starProjection (π.op q.out⁻¹ ξ)‖ ^ 2

variable {π H}

/-- [In an irreducible representation](hyp:hπ), [the energy of an H-invariant subspace](hyp:hV) [is
the same at all unit vectors](goal). -/
lemma energy_eq (hπ : π.IsIrreducible) {V : Submodule ℂ π.H} [V.HasOrthogonalProjection]
    (hV : ∀ h ∈ H, ∀ ξ ∈ V, π.op h ξ ∈ V) {ξ η : π.H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    energy π H V ξ = energy π H V η := by
  have := H.fintypeQuotientOfFiniteIndex
  have h1 (h : G) (hh : h ∈ H) : V.starProjection * π.op h = π.op h * V.starProjection := by
    ext ζ
    change V.starProjection (π.op h ζ) = π.op h (V.starProjection ζ)
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hV h hh _ (Submodule.starProjection_apply_mem _ _)) fun w hw ↦ ?_)
    rw [← map_sub, π.inner_op_left]
    exact Submodule.starProjection_inner_eq_zero ζ _ (hV h⁻¹ (H.inv_mem hh) w hw)
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (cosetSum π H V.starProjection) fun x ζ ↦
    congrArg (fun A : π.H →L[ℂ] π.H ↦ A ζ) (cosetSum_op π H h1 x)
  have h2 (ζ : π.H) : (energy π H V ζ : ℂ) = ⟪ζ, cosetSum π H V.starProjection ζ⟫_ℂ := by
    rw [energy, cosetSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change _ = ⟪ζ, π.op q.out (V.starProjection (π.op q.out⁻¹ ζ))⟫_ℂ
    have h3 (v : π.H) : ⟪ζ, π.op q.out v⟫_ℂ = ⟪π.op q.out⁻¹ ζ, v⟫_ℂ := by
      rw [π.inner_op_left, inv_inv]
    rw [h3, ← Submodule.starProjection_eq_self_iff.mpr
      (V.starProjection_apply_mem (π.op q.out⁻¹ ζ)), ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem (π.op q.out⁻¹ ζ)),
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h3 (ζ : π.H) (hζ : ‖ζ‖ = 1) : (energy π H V ζ : ℂ) = c := by
    rw [h2, hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hζ]
    simp
  exact Complex.ofReal_injective ((h3 ξ hξ).trans (h3 η hη).symm)

/-- [The energy of a nonzero H-invariant subspace](hyp:hV,hV0) [of an irreducible
representation](hyp:hπ) [is at least 1 at every unit vector](goal). -/
lemma one_le_energy (hπ : π.IsIrreducible) {V : Submodule ℂ π.H} [V.HasOrthogonalProjection]
    (hV : ∀ h ∈ H, ∀ ξ ∈ V, π.op h ξ ∈ V) (hV0 : V ≠ ⊥) {ξ : π.H} (hξ : ‖ξ‖ = 1) :
    1 ≤ energy π H V ξ := by
  have := H.fintypeQuotientOfFiniteIndex
  obtain ⟨η₀, hη₀, hη₀0⟩ := V.ne_bot_iff.mp hV0
  let η : π.H := ((‖η₀‖ : ℂ)⁻¹) • η₀
  have hη : ‖η‖ = 1 := by
    simp only [η, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη₀0)
  have hηV : η ∈ V := V.smul_mem _ hη₀
  rw [energy_eq hπ hV hξ hη, energy, finsum_eq_sum_of_fintype]
  let q : G ⧸ H := QuotientGroup.mk 1
  have hq : q.out ∈ H := by
    have h1 : (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk q.out :=
      (QuotientGroup.out_eq' q).symm
    rw [QuotientGroup.eq] at h1
    simpa using h1
  have h1 : ‖V.starProjection (π.op q.out⁻¹ η)‖ ^ 2 = 1 := by
    rw [V.starProjection_eq_self_iff.mpr (hV _ (H.inv_mem hq) η hηV), π.norm_op, hη, one_pow]
  rw [← h1]
  exact Finset.single_le_sum (f := fun q : G ⧸ H ↦ ‖V.starProjection (π.op q.out⁻¹ η)‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ q)

/-- [For orthogonal subspaces W and Z of V](hyp:hW,hZ,hWZ), [the squared norms of the projections of
a vector onto W and Z add up to at most the squared norm of its projection onto V](goal). -/
lemma norm_starProjection_sq_add_le {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V W Z : Submodule ℂ E} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] (hW : W ≤ V) (hZ : Z ≤ V) (hWZ : Z ≤ Wᗮ) (η : E) :
    ‖W.starProjection η‖ ^ 2 + ‖Z.starProjection η‖ ^ 2 ≤ ‖V.starProjection η‖ ^ 2 := by
  have h1 : W.starProjection (V.starProjection η) = W.starProjection η :=
    congrArg (fun A : E →L[ℂ] E ↦ A η) (Submodule.starProjection_comp_starProjection_of_le hW)
  have h2 : Z.starProjection (V.starProjection η) = Z.starProjection η :=
    congrArg (fun A : E →L[ℂ] E ↦ A η) (Submodule.starProjection_comp_starProjection_of_le hZ)
  generalize V.starProjection η = ζ at h1 h2 ⊢
  have h3 : Z.starProjection (W.starProjection ζ) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Z).mpr fun z hz ↦
      Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem ζ) (hWZ hz)
  have h4 : Z.starProjection η = Z.starProjection (ζ - W.starProjection ζ) := by
    rw [map_sub, h3, sub_zero, h2]
  have h5 : ‖Z.starProjection η‖ ≤ ‖ζ - W.starProjection ζ‖ := by
    rw [h4]
    exact Submodule.norm_starProjection_apply_le Z _
  have h6 : ‖ζ‖ ^ 2 = ‖W.starProjection ζ‖ ^ 2 + ‖ζ - W.starProjection ζ‖ ^ 2 := by
    rw [← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_sq_eq_add_norm_sq_starProjection ζ W
  rw [h6, ← h1]
  gcongr

/-- [In an irreducible representation](hyp:hπ), [the energy of a proper nonzero H-invariant closed
subspace W of an H-invariant subspace V](hyp:hW,hV,hWV,hne) [is smaller than the energy of V by at
least 1](goal). -/
lemma energy_add_one_le (hπ : π.IsIrreducible) {V W : Submodule ℂ π.H}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hVc : IsClosed (V : Set π.H))
    (hV : ∀ h ∈ H, ∀ ξ ∈ V, π.op h ξ ∈ V)
    (hW : ∀ h ∈ H, ∀ ξ ∈ W, π.op h ξ ∈ W) (hWV : W ≤ V) (hne : W ≠ V) {ξ : π.H}
    (hξ : ‖ξ‖ = 1) : energy π H W ξ + 1 ≤ energy π H V ξ := by
  have := H.fintypeQuotientOfFiniteIndex
  let Z : Submodule ℂ π.H := Wᗮ ⊓ V
  have hZc : IsClosed (Z : Set π.H) := (Submodule.isClosed_orthogonal W).inter hVc
  have : CompleteSpace Z := hZc.completeSpace_coe
  have hZ : ∀ h ∈ H, ∀ ξ ∈ Z, π.op h ξ ∈ Z := fun h hh ζ hζ ↦ by
    refine ⟨fun w hw ↦ ?_, hV h hh ζ hζ.2⟩
    have h1 := hζ.1 _ (hW h⁻¹ (H.inv_mem hh) w hw)
    rwa [π.inner_op_left, inv_inv] at h1
  have hZ0 : Z ≠ ⊥ := fun h ↦ hne (by
    have h1 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWV
    change W ⊔ Z = V at h1
    rwa [h, sup_bot_eq] at h1)
  have h1 := one_le_energy hπ hZ hZ0 hξ
  have h2 : energy π H W ξ + energy π H Z ξ ≤ energy π H V ξ := by
    rw [energy, energy, energy, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ ↦
      norm_starProjection_sq_add_le hWV inf_le_right inf_le_left _
  linarith

/-- [In an irreducible representation of G](hyp:hπ), [some nonzero closed subspace invariant under a
subgroup H of finite index has no proper nonzero closed H-invariant subspace](goal). -/
lemma exists_minimal (hπ : π.IsIrreducible) :
    ∃ V : Submodule ℂ π.H, IsClosed (V : Set π.H) ∧ (∀ h ∈ H, ∀ ξ ∈ V, π.op h ξ ∈ V) ∧ V ≠ ⊥ ∧
      ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) → (∀ h ∈ H, ∀ ξ ∈ W, π.op h ξ ∈ W) →
        W ≤ V → W = ⊥ ∨ W = V := by
  classical
  have := hπ.1
  obtain ⟨ξ, hξ⟩ := exists_norm_eq π.H zero_le_one
  let P (n : ℕ) : Prop := ∃ (V : Submodule ℂ π.H) (hV : IsClosed (V : Set π.H)),
    (∀ h ∈ H, ∀ ξ ∈ V, π.op h ξ ∈ V) ∧ V ≠ ⊥ ∧
      have : CompleteSpace V := hV.completeSpace_coe
      ⌊energy π H V ξ⌋₊ = n
  have hex : ∃ n, P n := ⟨_, ⊤, isClosed_univ, fun _ _ _ _ ↦ trivial, top_ne_bot, rfl⟩
  obtain ⟨V, hVc, hV, hV0, hn⟩ := Nat.find_spec hex
  refine ⟨V, hVc, hV, hV0, fun W hWc hW hWV ↦ ?_⟩
  by_contra! hcon
  have : CompleteSpace V := hVc.completeSpace_coe
  have : CompleteSpace W := hWc.completeSpace_coe
  have h1 := energy_add_one_le hπ hVc hV hW hWV hcon.2 hξ
  have h2 : ⌊energy π H W ξ⌋₊ < Nat.find hex := by
    rw [← hn]
    change _ < ⌊energy π H V ξ⌋₊
    have h3 : 0 ≤ energy π H W ξ := zero_le_one.trans (one_le_energy hπ hW hcon.1 hξ)
    rw [Nat.lt_iff_add_one_le, ← Nat.floor_add_one h3]
    exact Nat.floor_mono h1
  exact Nat.find_min hex h2 ⟨W, hWc, hW, hcon.1, rfl⟩

/-- [If a subgroup H of finite index has only finite-dimensional irreducible unitary
representations](hyp:hH), then [every irreducible unitary representation of G](hyp:hπ) [is
finite-dimensional](goal). -/
theorem finiteDimensional (hπ : π.IsIrreducible)
    (hH : ∀ σ : StronglyContinuousUnitaryRepresentation.{u, v} H, σ.IsIrreducible →
      FiniteDimensional ℂ σ.H) : FiniteDimensional ℂ π.H := by
  have := H.fintypeQuotientOfFiniteIndex
  obtain ⟨V, hVc, hV, hV0, hmin⟩ := exists_minimal (H := H) hπ
  have hfin : FiniteDimensional ℂ V := by
    let V' : Submodule ℂ (π.restrictSubgroup H).H := V
    have : CompleteSpace V' := hVc.completeSpace_coe
    exact hH _ ((π.restrictSubgroup H).isIrreducible_subrepresentation V'
      (fun h ξ hξ ↦ hV h h.2 ξ hξ) hVc hV0 fun W hW hinv ↦ hmin W hW fun h hh ↦ hinv ⟨h, hh⟩)
  let M : Submodule ℂ π.H := ⨆ q : G ⧸ H, V.map (π.op q.out).toLinearMap
  have hM : FiniteDimensional ℂ M := Submodule.finiteDimensional_iSup _
  have h1 (g : G) (ξ : π.H) (hξ : ξ ∈ V) : π.op g ξ ∈ M := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    have h2 : g = (g : G ⧸ H).out * (h : G)⁻¹ := by rw [hh, mul_inv_cancel_right]
    refine Submodule.mem_iSup_of_mem (g : G ⧸ H) ⟨π.op (h : G)⁻¹ ξ, hV _ (H.inv_mem h.2) ξ hξ, ?_⟩
    change π.op (g : G ⧸ H).out (π.op (h : G)⁻¹ ξ) = π.op g ξ
    rw [← mul_apply_eq_comp, ← π.map_mul, ← h2]
  have h2 : ∀ g x, x ∈ M → π.op g x ∈ M := fun g ↦ by
    change M ≤ M.comap (π.op g).toLinearMap
    refine iSup_le fun q ↦ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    change π.op g (π.op q.out ξ) ∈ M
    rw [← mul_apply_eq_comp, ← π.map_mul]
    exact h1 _ ξ hξ
  have h3 : M = ⊤ := by
    refine (hπ.2 M (Submodule.closed_of_finiteDimensional M) h2).resolve_left fun h ↦ hV0 ?_
    refine (Submodule.eq_bot_iff V).mpr fun ξ hξ ↦ ?_
    have h4 := h1 1 ξ hξ
    rwa [h, Submodule.mem_bot, π.map_one, one_apply_eq_self] at h4
  rw [h3] at hM
  exact Module.finite_def.mpr (Module.Finite.iff_fg.mp hM)

end FiniteIndexClifford

/-- [If a subgroup H of finite index](hyp:hindex) [is a Moore group](hyp:hH), then [G is a Moore
group](goal). -/
theorem isMooreGroup_of_finiteIndex (G : Type u) [Group G] [TopologicalSpace G] (H : Subgroup G)
    (hindex : H.FiniteIndex) (hH : IsMooreGroup H) : IsMooreGroup G := fun π ↦
  FiniteIndexClifford.finiteDimensional (H := H) π.2 fun σ hσ ↦ hH ⟨σ, hσ⟩

/-- [Every commutative topological group](hyp:hG) [is a Moore group](goal). -/
theorem isMooreGroup_of_commute (G : Type u) [Group G] [TopologicalSpace G]
    (hG : ∀ x y : G, x * y = y * x) :
    IsMooreGroup G := fun π ↦
  Module.finite_of_finrank_eq_succ (π.2.finrank_eq_one_of_commute hG)

end Papers.PedersenFellMooreRanks
