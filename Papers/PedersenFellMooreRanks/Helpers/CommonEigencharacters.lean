module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
public import Mathlib.RingTheory.Artinian.Module

/-!
# Common eigencharacters for abelian unitary representations

A finite-dimensional nonzero complex representation of an arbitrary abelian group has
an invariant line: the group-algebra module is Artinian and has a simple submodule, whose
complex dimension is one. For a strongly continuous unitary representation the scalar
on this line is a continuous circle-valued character. No finiteness of the group is assumed.
-/

@[expose] public section

open scoped MonoidAlgebra
namespace Papers.PedersenFellMooreRanks

/-- [Every representation of an abelian group on a nonzero finite-dimensional complex
vector space has a one-dimensional subspace preserved by every group element](goal). -/
theorem abelian_invariantLine
    {H V : Type*} [CommGroup H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ H V) :
    ∃ W : Submodule ℂ V, Module.finrank ℂ W = 1 ∧
      ∀ h v, v ∈ W → ρ h v ∈ W := by
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  have : FiniteDimensional ℂ ρ.asModule := inferInstance
  have : IsArtinian (ℂ[H]) ρ.asModule := isArtinian_of_tower ℂ inferInstance
  obtain ⟨m, hm⟩ := IsAtomic.exists_atom (Submodule (ℂ[H]) ρ.asModule)
  have : IsSimpleModule (ℂ[H]) m := isSimpleModule_iff_isAtom.mpr hm
  let : Module ℂ m := inferInstanceAs (Module ℂ (m.restrictScalars ℂ))
  have : FiniteDimensional ℂ m :=
    inferInstanceAs (FiniteDimensional ℂ (m.restrictScalars ℂ))
  have hd : Module.finrank ℂ m = 1 :=
    IsSimpleModule.finrank_eq_one_of_isMulCommutative (A := ℂ[H]) (V := m) (k := ℂ)
  let f : m →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (m.restrictScalars ℂ).subtype
  have hf : Function.Injective f :=
    ρ.asModuleEquiv.injective.comp Subtype.coe_injective
  refine ⟨f.range, ?_, ?_⟩
  · exact (LinearMap.finrank_range_of_inj hf).trans hd
  · intro h v hv
    obtain ⟨x, rfl⟩ := hv
    refine ⟨MonoidAlgebra.of ℂ H h • x, ?_⟩
    apply ρ.asModuleEquiv.symm.injective
    change (MonoidAlgebra.of ℂ H h) • (x : ρ.asModule) =
      ρ.asModuleEquiv.symm (ρ h (ρ.asModuleEquiv x))
    simpa only [LinearEquiv.symm_apply_apply] using
      (ρ.asModuleEquiv_symm_map_rho h (ρ.asModuleEquiv x)).symm

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks

/-- Suppose [a complex representation of a semidirect product is irreducible](hyp:hi),
[w is a nonzero vector](hyp:hwne), and [each element n of the normal factor acts on w
by multiplication by the scalar c(n)](hyp:hc). Then [the translates of w by the
complementary factor span the entire representation space](goal).

Neither factor is required to be finite. -/
theorem semidirect_irreducible_span_eigenvector
    {N F V : Type*} [Group N] [Group F] [AddCommGroup V] [Module ℂ V]
    (φ : F →* MulAut N) (ρ : Representation ℂ (SemidirectProduct N F φ) V)
    (hi : ρ.IsIrreducible) (w : V) (hwne : w ≠ 0)
    (c : N → ℂ) (hc : ∀ n, ρ (SemidirectProduct.inl n) w = c n • w) :
    Submodule.span ℂ (Set.range (fun f : F ↦ ρ (SemidirectProduct.inr f) w)) = ⊤ := by
  have : ρ.IsIrreducible := hi
  let b : F → V := fun f ↦ ρ (SemidirectProduct.inr f) w
  let U := Submodule.span ℂ (Set.range b)
  have hinv (g : SemidirectProduct N F φ) (x : V) (hx : x ∈ U) : ρ g x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      let n := (φ (g.right * t))⁻¹ g.left
      have hg : g * SemidirectProduct.inr t =
          SemidirectProduct.inr (g.right * t) * SemidirectProduct.inl n := by
        ext <;> simp [n]
      have heq : ρ g (ρ (SemidirectProduct.inr t) w) =
          ρ (SemidirectProduct.inr (g.right * t)) (ρ (SemidirectProduct.inl n) w) := by
        simpa only [map_mul, Module.End.mul_apply] using
          congrArg (fun a ↦ ρ a w) hg
      change ρ g (ρ (SemidirectProduct.inr t) w) ∈ U
      rw [heq, hc, map_smul]
      exact U.smul_mem _ (Submodule.subset_span ⟨g.right * t, rfl⟩)
    | zero => simpa only [map_zero] using U.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using U.add_mem ihx ihy
    | smul a x hx ih => simpa only [map_smul] using U.smul_mem a ih
  have hwU : w ∈ U := by
    have hm : b 1 ∈ U := Submodule.subset_span ⟨1, rfl⟩
    simpa only [b, map_one, Module.End.one_apply] using hm
  let T : Subrepresentation ρ := ⟨U, hinv⟩
  have hTne : T ≠ ⊥ := by
    intro he
    have hz : w = 0 := by
      have hmem : w ∈ T.toSubmodule := hwU
      simpa only [he, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] using hmem
    exact hwne hz
  have ht : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
  exact congrArg Subrepresentation.toSubmodule ht

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open scoped InnerProductSpace
/-- [Every unitary representation of an abelian topological group on a nonzero
finite-dimensional complex space has a nonzero vector on which every group element acts
by multiplication by the value of a single continuous circle-valued character](goal). -/
theorem abelianUnitary_exists_eigencharacter
    {H : Type*} [CommGroup H] [TopologicalSpace H]
    (π : GroupUnitaryRepresentation H) [FiniteDimensional ℂ π.H] [Nontrivial π.H] :
    ∃ (χ : PontryaginDual H) (v : π.H), v ≠ 0 ∧
      ∀ h, π.op h v = (χ h : ℂ) • v := by
  classical
  obtain ⟨W, hWd, hWi⟩ := abelian_invariantLine π.toAlgebraicRepresentation
  have hWne : W ≠ ⊥ := by
    intro he
    have hz : Module.finrank ℂ W = 0 := by simp [he]
    omega
  obtain ⟨v, hv, hvne⟩ := W.ne_bot_iff.mp hWne
  have hWspan := eq_span_singleton_of_mem_of_finrank_eq_one hWd hv hvne
  have heigen : ∀ h : H, ∃ c : ℂ, π.op h v = c • v := by
    intro h
    have hmem := hWi h v hv
    rw [hWspan] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  let c : H → ℂ := fun h ↦ Classical.choose (heigen h)
  have hc (h : H) : π.op h v = c h • v := Classical.choose_spec (heigen h)
  have hc1 : c 1 = 1 := by
    apply smul_left_injective ℂ hvne
    simpa only [π.map_one, one_apply_eq_self, one_smul] using (hc 1).symm
  have hcmul (h k : H) : c (h * k) = c h * c k := by
    apply smul_left_injective ℂ hvne
    change c (h * k) • v = (c h * c k) • v
    rw [← hc, π.map_mul, mul_apply_eq_comp, hc, map_smul, hc, smul_smul]
    rw [mul_comm]
  have hcnorm (h : H) : ‖c h‖ = 1 := by
    have hn := ContinuousLinearMap.norm_map_of_mem_unitary
      (show π.op h ∈ unitary (π.H →L[ℂ] π.H) from π.isUnitary h) v
    rw [hc, norm_smul] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hvne) (hn.trans (one_mul ‖v‖).symm)
  have hinner : inner ℂ v v ≠ 0 := fun hz ↦ hvne (inner_self_eq_zero.mp hz)
  have hcformula (h : H) : c h = inner ℂ v (π.op h v) / inner ℂ v v := by
    rw [hc, inner_smul_right, mul_div_cancel_right₀ _ hinner]
  have hcc : Continuous c := by
    have h : Continuous (fun h : H ↦ inner ℂ v (π.op h v) / inner ℂ v v) :=
      (continuous_const.inner (π.stronglyContinuous v)).div_const _
    exact h.congr (fun h ↦ (hcformula h).symm)
  let χ : PontryaginDual H := {
    toFun := fun h ↦ ⟨c h, mem_sphere_zero_iff_norm.mpr (hcnorm h)⟩
    map_one' := Circle.coe_injective hc1
    map_mul' h k := Circle.coe_injective (hcmul h k)
    continuous_toFun := hcc.subtype_mk _ }
  exact ⟨χ, v, hvne, hc⟩
end Papers.PedersenFellMooreRanks
