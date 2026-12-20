module
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur

/-! # Normal-subgroup constituents form one conjugacy orbit

The proof uses the actual unitary adjoint and irreducibility on a finite Hilbert carrier.
No literature axiom or finite-group assumption is introduced.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) [H.Normal]

-- @node: helper:normalSubgroupConjugationHom
/-- For [a normal subgroup H of a group G](hyp:H) and [an element g of G](hyp:g),
the [conjugation homomorphism on H](goal) sends each element h to the product of the
inverse of g, h, and g, in that order. -/
def normalSubgroupConjugationHom (g : G) : H →* H where
  toFun h := ⟨g⁻¹ * h.1 * g,
    Subgroup.Normal.conj_mem' (inferInstance : H.Normal) h.1 h.2 g⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by
    apply Subtype.ext
    change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g)
    group

-- @node: helper:normalSubgroupConjugationHom-continuous
/-- For a normal subgroup H of a topological group and [a group element
g](hyp:g), [conjugation on H by the inverse of g is continuous](goal). -/
lemma normalSubgroupConjugationHom_continuous (g : G) :
    Continuous (normalSubgroupConjugationHom H g) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

omit [TopologicalSpace G] [IsTopologicalGroup G] in
-- @node: helper:normalSubgroupConjugationHom-surjective
/-- For a normal subgroup H of a group and [a group element g](hyp:g),
[conjugation on H by the inverse of g is surjective](goal): every element of H is the
image of some element of H. -/
lemma normalSubgroupConjugationHom_surjective (g : G) :
    Function.Surjective (normalSubgroupConjugationHom H g) := by
  intro h
  refine ⟨⟨g * h.1 * g⁻¹,
    Subgroup.Normal.conj_mem (inferInstance : H.Normal) h.1 h.2 g⟩, ?_⟩
  apply Subtype.ext
  change g⁻¹ * (g * h.1 * g⁻¹) * g = h.1
  group

-- @node: helper:normalConjugateUnitaryRepresentation
/-- For [a normal subgroup H of a topological group](hyp:H), [a group element
g](hyp:g), and [a unitary representation of H](hyp:σ), the [conjugate unitary
representation](goal) acts at h as the original representation acts at the product of
the inverse of g, h, and g. -/
noncomputable def normalConjugateUnitaryRepresentation (g : G)
    (σ : GroupUnitaryRepresentation H) : GroupUnitaryRepresentation H :=
  restrictUnitary σ (normalSubgroupConjugationHom H g)
    (normalSubgroupConjugationHom_continuous H g)

-- @node: helper:normalConjugateUnitaryRepresentation-irreducible
/-- For a normal subgroup H of a topological group, [a group element
g](hyp:g), and [a unitary representation of H](hyp:σ), if [the representation is
irreducible](hyp:hσ), then [its conjugate by g is irreducible as well](goal). -/
lemma normalConjugateUnitaryRepresentation_irreducible (g : G)
    (σ : GroupUnitaryRepresentation H) (hσ : σ.IsIrreducible) :
    (normalConjugateUnitaryRepresentation H g σ).IsIrreducible := by
  refine ⟨hσ.1, ?_⟩
  intro W hclosed hW
  apply hσ.2 W hclosed
  intro h ξ hξ
  obtain ⟨h', hh'⟩ := normalSubgroupConjugationHom_surjective H g h
  have ht := hW h' ξ hξ
  change σ.op (normalSubgroupConjugationHom H g h') ξ ∈ W at ht
  rw [hh'] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:normal-restriction-constituents-one-orbit
/-- For a normal subgroup H of a topological group G, let [π be an irreducible
unitary representation of G on a finite-dimensional complex Hilbert space](hyp:π) and
let [σ and ρ be irreducible unitary representations of H](hyp:σ,ρ) with [linear
isometric embeddings into the space of π](hyp:U,V). If [the embedding of σ respects
the action of H](hyp:hU) and [the embedding of ρ respects the action of H](hyp:hV),
then [some element of G conjugates σ to a representation unitarily equivalent to
ρ](goal). -/
lemma normal_restriction_constituents_one_orbit
    (π : GroupIrreducibleRepresentation G) [FiniteDimensional ℂ π.1.H]
    (σ ρ : GroupIrreducibleRepresentation H)
    (U : σ.1.H →ₗᵢ[ℂ] π.1.H) (V : ρ.1.H →ₗᵢ[ℂ] π.1.H)
    (hU : ∀ h ξ, U (σ.1.op h ξ) = π.1.op h.1 (U ξ))
    (hV : ∀ h η, V (ρ.1.op h η) = π.1.op h.1 (V η)) :
    ∃ g : G, GroupRepresentationUnitaryEquivalent H
      (normalConjugateUnitaryRepresentation H g σ.1) ρ.1 := by
  classical
  let : FiniteDimensional ℂ σ.1.H := FiniteDimensional.of_injective U.toLinearMap U.injective
  let : FiniteDimensional ℂ ρ.1.H := FiniteDimensional.of_injective V.toLinearMap V.injective
  let u := U.toContinuousLinearMap
  let v := V.toContinuousLinearMap
  let T (g : G) := v.adjoint.comp ((π.1.op g).comp u)
  have hnonzero : ∃ g : G, T g ≠ 0 := by
    by_contra hall
    push Not at hall
    let E : Submodule ℂ π.1.H :=
      ⨅ g : G, LinearMap.ker (v.adjoint.comp (π.1.op g)).toLinearMap
    have hEinv : ∀ g ξ, ξ ∈ E → π.1.op g ξ ∈ E := by
      intro g ξ hξ
      simp only [E, Submodule.mem_iInf, LinearMap.mem_ker] at hξ ⊢
      intro a
      have ht := hξ (a * g)
      change v.adjoint (π.1.op (a*g) ξ) = 0 at ht
      change v.adjoint (π.1.op a (π.1.op g ξ)) = 0
      rw [← mul_apply_eq_comp, ← π.1.map_mul]
      exact ht
    let : Nontrivial σ.1.H := σ.2.1
    obtain ⟨ξ, hξ⟩ := exists_ne (0 : σ.1.H)
    have huξ : u ξ ≠ 0 := by
      intro hz
      exact hξ (U.injective (hz.trans (map_zero U).symm))
    have huE : u ξ ∈ E := by
      simp only [E, Submodule.mem_iInf, LinearMap.mem_ker]
      intro g
      exact congrArg (fun A : σ.1.H →L[ℂ] ρ.1.H ↦ A ξ) (hall g)
    have hEne : E ≠ ⊥ := by
      intro hb
      exact huξ (by simpa [hb] using huE)
    have hEtop : E = ⊤ :=
      (π.2.2 E E.closed_of_finiteDimensional hEinv).resolve_left hEne
    let : Nontrivial ρ.1.H := ρ.2.1
    obtain ⟨η, hη⟩ := exists_ne (0 : ρ.1.H)
    have hzero : v.adjoint (v η) = 0 := by
      have hmem : v η ∈ E := by rw [hEtop]; trivial
      simp only [E, Submodule.mem_iInf, LinearMap.mem_ker] at hmem
      have hz := hmem (1 : G)
      simpa only [ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, π.1.map_one, one_apply_eq_self] using hz
    have hi : inner ℂ (v η) (v η) = 0 := by
      rw [← v.adjoint_inner_right, hzero, inner_zero_right]
    have hvzero : v η = 0 := inner_self_eq_zero.mp hi
    exact hη (V.injective (hvzero.trans (map_zero V).symm))
  obtain ⟨g, hg⟩ := hnonzero
  let θ := normalConjugateUnitaryRepresentation H g σ.1
  let : FiniteDimensional ℂ θ.H := by change FiniteDimensional ℂ σ.1.H; infer_instance
  have hvMem := (Classical.choose_spec (intertwinerSpace_exists ρ.1
    (restrictUnitary π.1 H.subtype continuous_subtype_val)) v).mpr hV
  have hvAdj := (Classical.choose_spec (intertwinerSpace_exists
    (restrictUnitary π.1 H.subtype continuous_subtype_val) ρ.1) v.adjoint).mp
      (intertwiner_adjoint_mem ρ.1
        (restrictUnitary π.1 H.subtype continuous_subtype_val) v hvMem)
  refine ⟨g, groupUnitaryEquivalent_of_nonzero_intertwiner θ ρ.1
    (normalConjugateUnitaryRepresentation_irreducible H g σ.1 σ.2) ρ.2 (T g) hg ?_⟩
  intro h ξ
  change v.adjoint (π.1.op g (U (σ.1.op (normalSubgroupConjugationHom H g h) ξ))) =
    ρ.1.op h (v.adjoint (π.1.op g (U ξ)))
  rw [hU]
  change v.adjoint (π.1.op g (π.1.op (g⁻¹ * h.1 * g) (U ξ))) =
    ρ.1.op h (v.adjoint (π.1.op g (U ξ)))
  have hfactor : g * (g⁻¹ * h.1 * g) = h.1 * g := by group
  have hcomp (a b : G) (ζ : π.1.H) :
      π.1.op a (π.1.op b ζ) = π.1.op (a*b) ζ := by
    rw [π.1.map_mul, mul_apply_eq_comp]
  calc
    _ = v.adjoint (π.1.op (g * (g⁻¹ * h.1 * g)) (U ξ)) := by
      exact congrArg v.adjoint (hcomp g (g⁻¹ * h.1 * g) (U ξ))
    _ = v.adjoint (π.1.op (h.1*g) (U ξ)) := by rw [hfactor]
    _ = v.adjoint (π.1.op h.1 (π.1.op g (U ξ))) := by
      exact congrArg v.adjoint (hcomp h.1 g (U ξ)).symm
    _ = _ := hvAdj h _
end Papers.PedersenFellMooreRanks

