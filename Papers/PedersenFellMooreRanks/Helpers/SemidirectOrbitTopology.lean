module
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectTopology
public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryRepresentationTools
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupExhaustion
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! # Finite character orbits, supported bumps, and compact cluster control -/
@[expose] public section
noncomputable section
universe u
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology ZeroAtInfty
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [the abelian group](hyp:B), [the finite group](hyp:F), and [the continuous action defining
their semidirect product](hyp:φ), the [homeomorphism from the semidirect product to the Cartesian
product](goal) sends each group element to its two coordinates. -/
noncomputable def semidirectHomeomorphProd : SemidirectGroup B F φ ≃ₜ B × F where
  toEquiv := SemidirectProduct.equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng (f := fun g : SemidirectGroup B F φ ↦ (g.left, g.right))]
    exact continuous_id

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B]
  [SecondCountableTopology B] [Finite F] in
/-- [The inclusion of the abelian group into the semidirect product is a topological embedding
with open image](goal). -/
lemma semidirect_inl_isOpenEmbedding :
    @Topology.IsOpenEmbedding B (SemidirectGroup B F φ) inferInstance inferInstance
      (fun b : B ↦ (SemidirectProduct.inl b : SemidirectGroup B F φ)) := by
  have hp : Topology.IsOpenEmbedding (fun b : B ↦ (b, (1 : F))) := by
    refine ⟨isEmbedding_prodMkLeft (1 : F), ?_⟩
    have hr : Set.range (fun b : B ↦ (b, (1 : F))) = Set.univ ×ˢ ({1} : Set F) := by
      ext ⟨b, f⟩
      simp [eq_comm]
    rw [hr]
    exact isOpen_univ.prod (isOpen_discrete _)
  exact (semidirectHomeomorphProd B F φ).symm.isOpenEmbedding.comp hp

/-- If [a vector transforms under the abelian subgroup by the character](hyp:hξ), then
[translating the vector by the finite-group element makes it transform, at the specified abelian
group element, by the correspondingly translated character](goal). -/
lemma semidirect_weight_translate (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (ξ : π.H)
    (hξ : ∀ b, π.op (SemidirectProduct.inl b) ξ = (x b : ℂ) • ξ) (f : F) (b : B) :
    π.op (SemidirectProduct.inl b) (π.op (SemidirectProduct.inr f) ξ) =
      ((f • x) b : ℂ) • π.op (SemidirectProduct.inr f) ξ := by
  have hprod : (SemidirectProduct.inl b : SemidirectGroup B F φ) * SemidirectProduct.inr f =
      SemidirectProduct.inr f * SemidirectProduct.inl (φ.1 f⁻¹ b) := by ext <;> simp
  calc
    _ = π.op (SemidirectProduct.inl b * SemidirectProduct.inr f) ξ :=
      (congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (π.map_mul _ _)).symm
    _ = π.op (SemidirectProduct.inr f * SemidirectProduct.inl (φ.1 f⁻¹ b)) ξ :=
      congrArg (fun g : SemidirectGroup B F φ ↦ π.op g ξ) hprod
    _ = π.op (SemidirectProduct.inr f) (π.op (SemidirectProduct.inl (φ.1 f⁻¹ b)) ξ) :=
      congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (π.map_mul _ _)
    _ = π.op (SemidirectProduct.inr f) ((x (φ.1 f⁻¹ b) : ℂ) • ξ) :=
      congrArg (π.op (SemidirectProduct.inr f)) (hξ _)
    _ = _ := by
      rw [map_smul]
      exact congrArg (fun z : Circle ↦ (z : ℂ) • π.op (SemidirectProduct.inr f) ξ)
        (Classical.choose_spec (dualAction_exists B F φ) f x b).symm

/-- If [an irreducible representation lies over a character](hyp:hx), then [it also lies over
the character translated by any given finite-group element](goal). -/
lemma semidirect_liesOver_orbit (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) (f : F) :
    liesOver B F φ π (f • x) := by
  obtain ⟨ξ, hξ, hχ⟩ := hx
  refine ⟨π.1.op (SemidirectProduct.inr f) ξ, ?_, semidirect_weight_translate B F φ π.1 x ξ hχ f⟩
  intro hz
  have h := congrArg (fun v : π.1.H ↦ star (π.1.op (SemidirectProduct.inr f)) v) hz
  change (star (π.1.op (SemidirectProduct.inr f)) * π.1.op (SemidirectProduct.inr f)) ξ = _ at h
  have hid : (star (π.1.op (SemidirectProduct.inr f)) * π.1.op (SemidirectProduct.inr f)) ξ = ξ :=
    congrArg (fun T : π.1.H →L[ℂ] π.1.H ↦ T ξ) (π.1.isUnitary _).1
  exact hξ (hid.symm.trans (h.trans (map_zero _)))

/-- If [a vector is nonzero](hyp:hξ) and [transforms under the abelian subgroup by the given
character](hyp:hχ), then [its translates by the finite group span the entire space of the
irreducible representation](goal). -/
lemma semidirect_liesOver_span (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (ξ : π.1.H) (hξ : ξ ≠ 0)
    (hχ : ∀ b, π.1.op (SemidirectProduct.inl b) ξ = (x b : ℂ) • ξ) :
    Submodule.span ℂ (Set.range (fun f : F ↦ π.1.op (SemidirectProduct.inr f) ξ)) = ⊤ := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirect_irreducible_span_eigenvector φ.1 π.1.toAlgebraicRepresentation
    (toAlgebraicRepresentation_isIrreducible π.1 π.2) ξ hξ (fun b ↦ (x b : ℂ)) hχ

/-- If [a set of characters is open](hyp:hU) and [contains the entire orbit of the given
character](hyp:hOrbit), then [there is a continuous complex-valued function vanishing at infinity
on the character space that equals one at the inverse of the given character and vanishes at
the inverse of every translate of every character outside the open set](goal). -/
lemma semidirect_orbit_bump (x : SemidirectCharacters B F φ)
    (U : Set (SemidirectCharacters B F φ)) (hU : IsOpen U)
    (hOrbit : Set.range (fun f : F ↦ f • x) ⊆ U) :
    ∃ h : C₀(PontryaginDual B, ℂ),
      h (show PontryaginDual B from x)⁻¹ = 1 ∧
      ∀ (z : SemidirectCharacters B F φ), z ∉ U → ∀ f : F,
        h (show PontryaginDual B from f • z)⁻¹ = 0 := by
  let : CommGroup (SemidirectCharacters B F φ) := inferInstanceAs (CommGroup (PontryaginDual B))
  let W : Set (SemidirectCharacters B F φ) := ⋂ f : F, (fun z ↦ f • z) ⁻¹' U
  have hW : IsOpen W := isOpen_iInter_of_finite (fun f ↦ hU.preimage (semidirectCharacterAction_continuous B F φ f))
  have hxW : x ∈ W := Set.mem_iInter.mpr (fun f ↦ hOrbit (Set.mem_range_self f))
  let V : Set (PontryaginDual B) := {χ | (show SemidirectCharacters B F φ from χ⁻¹) ∈ W}
  have hV : IsOpen V := by
    change IsOpen ((fun χ : PontryaginDual B ↦ χ⁻¹) ⁻¹' W)
    exact hW.preimage (show Continuous (fun χ : PontryaginDual B ↦ χ⁻¹) from continuous_inv)
  have hxV : (show PontryaginDual B from x)⁻¹ ∈ V := by
    change (show SemidirectCharacters B F φ from ((show PontryaginDual B from x)⁻¹)⁻¹) ∈ W
    simpa only [inv_inv] using hxW
  obtain ⟨f, hf1, hfc, hfs, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := (show PontryaginDual B from x)⁻¹)) hV (singleton_subset_iff.mpr hxV)
  let h : C₀(PontryaginDual B, ℂ) :=
    { toFun := fun χ ↦ (f χ : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp f.continuous
      zero_at_infty' := (HasCompactSupport.comp_left hfc Complex.ofReal_zero).is_zero_at_infty }
  refine ⟨h, ?_, ?_⟩
  · change (f ((show PontryaginDual B from x)⁻¹) : ℂ) = 1
    rw [hf1 (mem_singleton _)]
    rfl
  · intro z hz g
    have hnV : (show PontryaginDual B from g • z)⁻¹ ∉ V := by
      intro hv
      have hv' : g • z ∈ W := by
        change (show SemidirectCharacters B F φ from
          ((show PontryaginDual B from g • z)⁻¹)⁻¹) ∈ W at hv
        simpa only [inv_inv] using hv
      have hvU := Set.mem_iInter.mp hv' g⁻¹
      change g⁻¹ • (g • z) ∈ U at hvU
      exact hz (by simpa only [inv_smul_smul] using hvU)
    have hzero : f ((show PontryaginDual B from g • z)⁻¹) = 0 := by
      exact image_eq_zero_of_notMem_tsupport (fun hs ↦ hnV (hfs hs))
    change (f ((show PontryaginDual B from g • z)⁻¹) : ℂ) = 0
    rw [hzero]
    rfl

section CompactControl
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
/-- If [a set is compact](hyp:hS) and [a sequence eventually belongs to every open set containing
it](hyp:h), then [the sequence has a cluster point and all its cluster points belong to the
compact set](goal), in a locally compact Hausdorff space. -/
lemma compact_cluster_of_open_control (S : Set X) (hS : IsCompact S) (z : ℕ → X)
    (h : ∀ U : Set X, IsOpen U → S ⊆ U → ∀ᶠ i in atTop, z i ∈ U) :
    (∃ x, MapClusterPt x atTop z) ∧ ∀ x, MapClusterPt x atTop z → x ∈ S := by
  have hmem (x : X) (hx : MapClusterPt x atTop z) : x ∈ S := by
    by_contra hxS
    obtain ⟨U, V, hU, hV, hSU, hxV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isClosed hS isClosed_singleton (by simpa using hxS)
    have hUevent := h U hU hSU
    have hVfreq : ∃ᶠ i in atTop, z i ∈ V := hx.frequently (hV.mem_nhds (hxV (mem_singleton x)))
    obtain ⟨i, hiU, hiV⟩ := (hVfreq.and_eventually hUevent).exists
    exact Set.disjoint_left.mp hUV hiV hiU
  refine ⟨?_, hmem⟩
  obtain ⟨U, hU, hSU, -, hUc⟩ :=
    exists_open_between_and_isCompact_closure hS isOpen_univ (subset_univ S)
  have hUevent := h U hU hSU
  obtain ⟨x, -, hx⟩ := hUc.exists_mapClusterPt_of_frequently
    ((hUevent.mono (fun i hi ↦ subset_closure hi)).frequently)
  exact ⟨x, hx⟩

end CompactControl


end Papers.PedersenFellMooreRanks
