module

public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters
public import Papers.PedersenFellMooreRanks.Helpers.SchurLemma
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Twisting unitary representations by characters

Let σ and τ be finite-dimensional unitary representations of a topological group N, and let K be the
closure of the commutator subgroup. If some nonzero operator intertwines the restrictions of σ and τ
to K, then some nonzero operator intertwines σ ⊗ χ and τ for a continuous character χ of N: the
operators intertwining the restrictions form a finite-dimensional representation of the abelian
group N/K, which contains an invariant line. For given σ and τ the set of these characters χ is
finite, because distinct characters are linearly independent.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

variable {N : Type u} [Group N] [TopologicalSpace N]

/-- [A representation of an abelian group on a nonzero finite-dimensional complex vector space has a
common eigenvector](goal). -/
lemma abelian_exists_eigenvector {B V : Type*} [CommGroup B] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ B V) :
    ∃ v : V, v ≠ 0 ∧ ∀ b, ∃ c : ℂ, ρ b v = c • v := by
  obtain ⟨W, hW, hWinv⟩ := abelian_invariantLine ρ
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hW
  refine ⟨v, fun h ↦ hv0 (Subtype.ext h), fun b ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨ρ b v, hWinv b v v.2⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- For [a unitary representation σ of N](hyp:σ) and [a continuous character χ of N](hyp:χ), the
[twist of σ by χ](goal) acts by χ(h)σ(h). -/
noncomputable def twistUnitary (σ : GroupUnitaryRepresentation N) (χ : PontryaginDual N) :
    GroupUnitaryRepresentation N where
  H := σ.H
  op h := (χ h : ℂ) • σ.op h
  map_one := by simp [σ.map_one]
  map_mul g h := by
    rw [map_mul, Circle.coe_mul, σ.map_mul, smul_mul_smul_comm]
  isUnitary h := by
    have h1 : star (χ h : ℂ) * (χ h : ℂ) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
        Complex.ofReal_one]
    constructor
    · rw [star_smul, smul_mul_smul_comm, h1, (σ.isUnitary h).1, one_smul]
    · rw [star_smul, smul_mul_smul_comm, mul_comm, h1, (σ.isUnitary h).2, one_smul]
  stronglyContinuous ξ :=
    (continuous_subtype_val.comp (map_continuous χ)).smul (σ.stronglyContinuous ξ)

/-- [The twist acts by χ(h)σ(h)](goal). -/
lemma twistUnitary_op (σ : GroupUnitaryRepresentation N) (χ : PontryaginDual N) (h : N) (v : σ.H) :
    (twistUnitary σ χ).op h v = (χ h : ℂ) • σ.op h v := rfl

/-- [The twist of an irreducible representation](hyp:hσ) [is irreducible](goal). -/
lemma twistUnitary_isIrreducible {σ : GroupUnitaryRepresentation N} (hσ : σ.IsIrreducible)
    (χ : PontryaginDual N) : (twistUnitary σ χ).IsIrreducible := by
  refine ⟨hσ.1, fun V hV hinv ↦ hσ.2 V hV fun h x hx ↦ ?_⟩
  exact (Submodule.smul_mem_iff (p := (V : Submodule ℂ σ.H)) (Circle.coe_ne_zero (χ h))).mp
    (hinv h x hx)

variable [IsTopologicalGroup N]

/-- [If a nonzero operator T intertwines the restrictions of σ and τ to the closed commutator
subgroup](hyp:hT,hTK), then [a nonzero operator intertwines the twist of σ by some continuous
character χ and τ](goal). -/
theorem exists_twist_intertwiner (σ τ : GroupUnitaryRepresentation N) [FiniteDimensional ℂ σ.H]
    [FiniteDimensional ℂ τ.H] {T : σ.H →L[ℂ] τ.H} (hT : T ≠ 0)
    (hTK : ∀ k ∈ (commutator N).topologicalClosure, ∀ v, T (σ.op k v) = τ.op k (T v)) :
    ∃ (χ : PontryaginDual N) (S : σ.H →L[ℂ] τ.H), S ≠ 0 ∧
      ∀ h v, (χ h : ℂ) • S (σ.op h v) = τ.op h (S v) := by
  classical
  let K := (commutator N).topologicalClosure
  let E : Submodule ℂ (σ.H →L[ℂ] τ.H) :=
    { carrier := {S | ∀ k ∈ K, ∀ v, S (σ.op k v) = τ.op k (S v)}
      zero_mem' := fun k _ v ↦ by simp
      add_mem' := fun {S S'} hS hS' k hk v ↦ by
        rw [add_apply, add_apply, hS k hk, hS' k hk, map_add]
      smul_mem' := fun c S hS k hk v ↦ by
        rw [smul_apply, smul_apply, hS k hk, map_smul] }
  have hE : Nontrivial E := ⟨⟨T, hTK⟩, 0, fun h ↦ hT (congrArg Subtype.val h)⟩
  have hσ1 (h : N) : σ.op h * σ.op h⁻¹ = 1 := by rw [← σ.map_mul, mul_inv_cancel, σ.map_one]
  have hτ1 (h : N) : τ.op h * τ.op h⁻¹ = 1 := by rw [← τ.map_mul, mul_inv_cancel, τ.map_one]
  -- The action of N on E by conjugation.
  let act (h : N) : (σ.H →L[ℂ] τ.H) →ₗ[ℂ] (σ.H →L[ℂ] τ.H) :=
    { toFun := fun S ↦ τ.op h ∘L S ∘L σ.op h⁻¹
      map_add' := fun S S' ↦ by ext v; simp
      map_smul' := fun c S ↦ by ext v; simp }
  have hact (h : N) (S : E) : act h S ∈ E := fun k hk v ↦ by
    have hk' : h⁻¹ * k * h ∈ K := by
      simpa using (inferInstance : K.Normal).conj_mem k hk h⁻¹
    change τ.op h (S.1 (σ.op h⁻¹ (σ.op k v))) = τ.op k (τ.op h (S.1 (σ.op h⁻¹ v)))
    have h1 : σ.op h⁻¹ (σ.op k v) = σ.op (h⁻¹ * k * h) (σ.op h⁻¹ v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← σ.map_mul, ← σ.map_mul]
      congr 2
      group
    rw [h1, S.2 _ hk', ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← τ.map_mul, ← τ.map_mul]
    congr 2
    group
  let φ : N →* Module.End ℂ E :=
    { toFun := fun h ↦ (act h).restrict fun S hS ↦ hact h ⟨S, hS⟩
      map_one' := by
        ext S v
        change τ.op 1 (S.1 (σ.op 1⁻¹ v)) = S.1 v
        rw [inv_one, τ.map_one, σ.map_one]
        rfl
      map_mul' := fun g h ↦ by
        ext S v
        change τ.op (g * h) (S.1 (σ.op (g * h)⁻¹ v)) =
          τ.op g (τ.op h (S.1 (σ.op h⁻¹ (σ.op g⁻¹ v))))
        rw [mul_inv_rev, τ.map_mul, σ.map_mul]
        rfl }
  have hφ : ∀ k ∈ K, φ k = 1 := fun k hk ↦ by
    ext S v
    change τ.op k (S.1 (σ.op k⁻¹ v)) = S.1 v
    rw [← S.2 k hk, ← mul_apply_eq_comp, hσ1]
    rfl
  obtain ⟨S, hS0, hS⟩ := abelian_exists_eigenvector (B := TopologicalAbelianization N)
    (QuotientGroup.lift K φ hφ)
  have hS1 : S.1 ≠ 0 := fun h ↦ hS0 (Subtype.ext h)
  have hex (h : N) : ∃ c : ℂ, ∀ v, τ.op h (S.1 (σ.op h⁻¹ v)) = c • S.1 v := by
    obtain ⟨c, hc⟩ := hS (QuotientGroup.mk h)
    exact ⟨c, fun v ↦ congrArg (fun R : E ↦ R.1 v) hc⟩
  choose c hc using hex
  obtain ⟨v₀, hv₀⟩ : ∃ v, S.1 v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS1 (ContinuousLinearMap.ext hcon)
  have hcS (h : N) (v : σ.H) : c h • S.1 (σ.op h v) = τ.op h (S.1 v) := by
    rw [← hc, ← mul_apply_eq_comp (σ.op h⁻¹), ← σ.map_mul, inv_mul_cancel, σ.map_one]
    rfl
  have hc1 : c 1 = 1 := by
    have h1 := hc 1 v₀
    rw [inv_one, τ.map_one, σ.map_one] at h1
    have h2 : (c 1 - 1) • S.1 v₀ = 0 := by
      rw [sub_smul, one_smul, ← h1]
      exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)
  have hcmul (g h : N) : c (g * h) = c g * c h := by
    have h1 := hc (g * h) v₀
    rw [mul_inv_rev, τ.map_mul, σ.map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hc h, map_smul,
      hc g, smul_smul, mul_comm (c h)] at h1
    have h2 : (c (g * h) - c g * c h) • S.1 v₀ = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)
  have hle (h : N) : ‖c h‖ ≤ 1 := by
    have h1 : ‖c h • S.1‖ ≤ ‖S.1‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      change ‖c h • S.1 v‖ ≤ _
      rw [← hc, τ.norm_op]
      refine (S.1.le_opNorm _).trans_eq ?_
      rw [σ.norm_op]
    rw [norm_smul] at h1
    exact le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) (norm_pos_iff.mpr hS1)
  have hnorm (h : N) : ‖c h‖ = 1 := by
    refine le_antisymm (hle h) ?_
    have h1 : ‖c h‖ * ‖c h⁻¹‖ = 1 := by rw [← norm_mul, ← hcmul, mul_inv_cancel, hc1, norm_one]
    nlinarith [hle h, hle h⁻¹, norm_nonneg (c h), norm_nonneg (c h⁻¹)]
  have hcont : Continuous c := by
    have h1 : Continuous fun h ↦ τ.op h ∘L S.1 ∘L σ.op h⁻¹ := by
      refine (continuous_clm_apply.mpr τ.stronglyContinuous).clm_comp (continuous_const.clm_comp ?_)
      exact (continuous_clm_apply.mpr σ.stronglyContinuous).comp continuous_inv
    have h2 : Continuous fun h ↦ ⟪S.1 v₀, c h • S.1 v₀⟫_ℂ := by
      simp only [← hc]
      exact continuous_const.inner (h1.clm_apply continuous_const)
    have h3 : c = fun h ↦ ⟪S.1 v₀, c h • S.1 v₀⟫_ℂ / ⟪S.1 v₀, S.1 v₀⟫_ℂ := by
      ext h
      rw [inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv₀)]
    rw [h3]
    exact h2.div_const _
  let χ : N →ₜ* Circle :=
    { toFun := fun h ↦ ⟨c h, mem_sphere_zero_iff_norm.mpr (hnorm h)⟩
      map_one' := Circle.ext hc1
      map_mul' := fun g h ↦ Circle.ext (hcmul g h)
      continuous_toFun := hcont.subtype_mk _ }
  refine ⟨χ, S.1, hS1, fun h v ↦ ?_⟩
  exact hcS h v

omit [IsTopologicalGroup N] in
/-- [For finite-dimensional unitary representations σ and τ, only finitely many characters χ admit a
nonzero operator intertwining the twist of σ by χ and τ](goal). -/
theorem finite_twist_intertwiners (σ τ : GroupUnitaryRepresentation N) [FiniteDimensional ℂ σ.H]
    [FiniteDimensional ℂ τ.H] :
    {χ : PontryaginDual N | ∃ S : σ.H →L[ℂ] τ.H, S ≠ 0 ∧
      ∀ h v, (χ h : ℂ) • S (σ.op h v) = τ.op h (S v)}.Finite := by
  classical
  let E := σ.H →L[ℂ] τ.H
  let act (h : N) : E →ₗ[ℂ] E :=
    { toFun := fun S ↦ τ.op h ∘L S ∘L σ.op h⁻¹
      map_add' := fun S S' ↦ by ext v; simp
      map_smul' := fun c S ↦ by ext v; simp }
  -- The matrix coefficients of the representation on E form a finite-dimensional space.
  let coeff : Module.Dual ℂ (E →ₗ[ℂ] E) →ₗ[ℂ] (N → ℂ) :=
    { toFun := fun l h ↦ l (act h)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toHom (χ : PontryaginDual N) : N →* ℂ := Circle.coeHom.comp (χ : N →* Circle)
  have hinj : Function.Injective toHom := fun χ ψ h ↦ by
    ext a
    exact DFunLike.congr_fun h a
  set A := {χ : PontryaginDual N | ∃ S : σ.H →L[ℂ] τ.H, S ≠ 0 ∧
      ∀ h v, (χ h : ℂ) • S (σ.op h v) = τ.op h (S v)} with hA
  have hmem (χ : A) : (toHom χ.1 : N → ℂ) ∈ LinearMap.range coeff := by
    obtain ⟨S, hS0, hS⟩ := χ.2
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hS0
    refine ⟨(l S)⁻¹ • (l ∘ₗ LinearMap.applyₗ S), funext fun h ↦ ?_⟩
    have h1 : act h S = (χ.1 h : ℂ) • S := by
      ext v
      change τ.op h (S (σ.op h⁻¹ v)) = (χ.1 h : ℂ) • S v
      rw [← hS, ← mul_apply_eq_comp, ← σ.map_mul, mul_inv_cancel, σ.map_one]
      rfl
    change (l S)⁻¹ • l (act h S) = (χ.1 h : ℂ)
    rw [h1, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (χ.1 h : ℂ), inv_mul_cancel_left₀ hl]
  have hli : LinearIndependent ℂ fun χ : A ↦ (⟨toHom χ.1, hmem χ⟩ : LinearMap.range coeff) := by
    refine LinearIndependent.of_comp (LinearMap.range coeff).subtype ?_
    exact (linearIndependent_monoidHom N ℂ).comp (fun χ : A ↦ toHom χ.1)
      (hinj.comp Subtype.val_injective)
  exact Set.finite_coe_iff.mp hli.finite_of_isNoetherian

end Papers.PedersenFellMooreRanks
