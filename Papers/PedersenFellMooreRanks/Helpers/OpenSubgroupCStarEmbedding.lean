module
public import Papers.PedersenFellMooreRanks.Helpers.StarHomFamily
public import Papers.PedersenFellMooreRanks.Helpers.OpenSubgroupInduction
public import Papers.PedersenFellMooreRanks.Helpers.GroupAlgebras

/-!
# The full C*-algebra of an open subgroup

An open embedding of locally compact groups B → G induces an isometric embedding of full group
C*-algebras. The map extends integrable functions by zero, up to the scalar relating the two
chosen Haar measures. It is isometric because every unitary representation of B occurs in the
restriction of a unitary representation of G, the induced one. In consequence every irreducible
representation of B occurs in the restriction of an irreducible representation of G.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Measure Set
open scoped InnerProductSpace CStarAlgebra

namespace OpenSubgroupEmbedding

variable {B G : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {ι : B →* G}

/-- For [a unitary representation π of G](hyp:π) and [a continuous homomorphism ι from B to
G](hyp:hι), the [restriction of π along ι](goal). -/
def comp {B G : Type u} [Group B] [TopologicalSpace B] [Group G] [TopologicalSpace G]
    (π : StronglyContinuousUnitaryRepresentation.{u, v} G) {ι : B →* G} (hι : Continuous ι) :
    StronglyContinuousUnitaryRepresentation.{u, v} B where
  H := π.H
  op := fun b ↦ π.op (ι b)
  map_one := by rw [map_one, π.map_one]
  map_mul := fun a b ↦ by rw [map_mul, π.map_mul]
  isUnitary := fun b ↦ π.isUnitary (ι b)
  stronglyContinuous := fun ξ ↦ (π.stronglyContinuous ξ).comp hι

omit [T2Space B] [T2Space G] in
/-- For [an open embedding ι](hyp:hι) of locally compact groups and [an integrable function f on
B](hyp:f), [some integrable function on G has the same integral as f against every bounded
function on G](goal), up to restriction along ι. -/
lemma exists_extension (hι : Topology.IsOpenEmbedding ι) (f : HaarL1 B) :
    ∃ F : HaarL1 G, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : G → E),
      ∫ x, F x • g x ∂haar = ∫ b, f b • g (ι b) ∂haar := by
  let ν : Measure B := (haar : Measure G).comap ι
  have hν1 : ν.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) (haar : Measure G) hι
  have hν2 : ν.Regular := Measure.Regular.comap' (haar : Measure G) hι
  let c : NNReal := haarScalarFactor ν (haar : Measure B)
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure ν (haar : Measure B)).ne'
  have hνc : ν = c • (haar : Measure B) := isMulLeftInvariant_eq_smul_of_regular ν haar
  have hm : MeasurableEmbedding ι := hι.measurableEmbedding
  let F₀ : G → ℂ := Function.extend ι (fun b ↦ ((c : ℂ)⁻¹) * f b) 0
  have h1 (b : B) : F₀ (ι b) = (c : ℂ)⁻¹ * f b := hι.injective.extend_apply _ _ b
  have h2 (x : G) (hx : x ∉ range ι) : F₀ x = 0 := by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨b, rfl⟩
    exact hx ⟨b, rfl⟩
  have h3 : (ν.map ι) = (haar : Measure G).restrict (range ι) := hm.map_comap _
  have h4 : Integrable F₀ (haar : Measure G) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := range ι) fun x hx ↦ ?_).mp ?_
    · by_contra h
      exact hx (h2 x h)
    · rw [IntegrableOn, ← h3, hm.integrable_map_iff]
      refine Integrable.congr (f := fun b ↦ (c : ℂ)⁻¹ * f b) ?_ (.of_forall fun b ↦ (h1 b).symm)
      rw [hνc]
      exact ((L1.integrable_coeFn f).const_mul _).smul_measure_nnreal
  refine ⟨h4.toL1 F₀, fun {E} _ _ g ↦ ?_⟩
  calc ∫ x, (h4.toL1 F₀) x • g x ∂haar = ∫ x, F₀ x • g x ∂haar := by
        refine integral_congr_ae ?_
        filter_upwards [h4.coeFn_toL1] with x hx
        rw [hx]
    _ = ∫ x in range ι, F₀ x • g x ∂haar :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [h2 x hx, zero_smul]).symm
    _ = ∫ b, F₀ (ι b) • g (ι b) ∂ν := by rw [← h3, hm.integral_map]
    _ = (c : ℂ) • ∫ b, F₀ (ι b) • g (ι b) ∂haar := by
        rw [hνc, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul]
    _ = ∫ b, f b • g (ι b) ∂haar := by
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun b ↦ ?_)
        change (c : ℂ) • F₀ (ι b) • g (ι b) = f b • g (ι b)
        rw [h1, smul_smul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hc), one_mul]

/-- [An open embedding ι from B to G](hyp:hι) [induces a *-homomorphism J of the full group
C*-algebras such that the integrated form of every unitary representation of G, composed with J, is
the integrated form of its restriction along ι](goal). -/
theorem exists_starHom (hι : Topology.IsOpenEmbedding ι) :
    ∃ J : FullGroupCStarAlgebra B →⋆ₙₐ[ℂ] FullGroupCStarAlgebra G,
      ∀ (π : StronglyContinuousUnitaryRepresentation.{u, u} G) b,
        integratedForm G π (J b) = integratedForm B (comp π hι.continuous) b := by
  refine exists_starHom_of_family (fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
    integratedForm G π) (fun π ↦ integratedForm B (comp π hι.continuous))
    (fun a C hC h ↦ norm_le_of_forall_irreducible G hC fun π ↦ h π.1)
    (fullGroupCStarL1_denseRange B) ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨F, hF⟩ := exists_extension hι f
  refine ⟨_, fun π ↦ (integratedForm_canonical G π F).trans ?_⟩
  refine Eq.trans ?_ (integratedForm_canonical B (comp π hι.continuous) f).symm
  ext ξ
  exact hF fun x ↦ π.op x ξ

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Let [ι be an open embedding from B to G](hyp:hι). [Every unitary representation of B occurs in
the restriction along ι of a unitary representation of G](goal). -/
theorem exists_isometry (hι : Topology.IsOpenEmbedding ι)
    (σ : StronglyContinuousUnitaryRepresentation.{u, u} B) :
    ∃ (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (V : σ.H →ₗᵢ[ℂ] π.H),
      ∀ b ξ, V (σ.op b ξ) = π.op (ι b) (V ξ) := by
  let e : B ≃* ι.range := MonoidHom.ofInjective hι.injective
  have he (b : B) : ((e b : ι.range) : G) = ι b := rfl
  have hopen : IsOpen (ι.range : Set G) := hι.isOpen_range
  have hcont : Continuous e.symm := by
    have h1 : Continuous hι.isEmbedding.toHomeomorph.symm :=
      hι.isEmbedding.toHomeomorph.symm.continuous
    refine h1.congr fun x ↦ ?_
    apply hι.isEmbedding.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext ((congrArg Subtype.val (e.apply_symm_apply x)).symm)
  let τ : StronglyContinuousUnitaryRepresentation.{u, u} ι.range :=
    comp σ (ι := e.symm.toMonoidHom) hcont
  obtain ⟨V, hV⟩ := exists_isometry_inducedUnitary ι.range τ hopen
  refine ⟨inducedUnitary ι.range τ hopen, V, fun b ξ ↦ ?_⟩
  have h1 := hV (e b) ξ
  have h2 : τ.op (e b) ξ = σ.op b ξ := by
    change σ.op (e.symm (e b)) ξ = _
    rw [e.symm_apply_apply]
  rwa [h2] at h1

/-- [A *-homomorphism J compatible with restriction of unitary representations along an open
embedding ι](hyp:hι,hJ) [is isometric](goal). -/
theorem isometry_of_forall (hι : Topology.IsOpenEmbedding ι)
    (J : FullGroupCStarAlgebra B →⋆ₙₐ[ℂ] FullGroupCStarAlgebra G)
    (hJ : ∀ (π : StronglyContinuousUnitaryRepresentation.{u, u} G) b,
      integratedForm G π (J b) = integratedForm B (comp π hι.continuous) b) : Isometry J := by
  refine NonUnitalStarAlgHom.isometry J ((injective_iff_map_eq_zero J).mpr fun b hb ↦ ?_)
  by_contra hb0
  obtain ⟨σ, hσ⟩ := exists_irreducible_unitary_norm_eq B hb0
  obtain ⟨π, V, hV⟩ := exists_isometry hι σ.1
  refine norm_ne_zero_iff.mpr hb0 (hσ.symm.trans ?_)
  rw [norm_eq_zero]
  ext ξ
  apply V.injective
  have h1 := (integratedForm_intertwines_iff B σ.1 (comp π hι.continuous)
    V.toContinuousLinearMap).mp hV b ξ
  have h2 : integratedForm B (comp π hι.continuous) b = 0 := by
    rw [← hJ, hb, map_zero]
    rfl
  rw [h2] at h1
  exact h1.trans V.map_zero.symm

/-- Let [ι be an open embedding from B to G](hyp:hι). [Every irreducible unitary representation of B
occurs in the restriction along ι of an irreducible unitary representation of G](goal). -/
theorem exists_irreducible_isometry (hι : Topology.IsOpenEmbedding ι)
    (σ : IrreducibleGroupRepresentation.{u, u} B) :
    ∃ (π : IrreducibleGroupRepresentation.{u, u} G) (V : σ.1.H →ₗᵢ[ℂ] π.1.H),
      ∀ b ξ, V (σ.1.op b ξ) = π.1.op (ι b) (V ξ) := by
  obtain ⟨J, hJ⟩ := exists_starHom hι
  obtain ⟨π₀, V₀, hV₀⟩ := exists_isometry hι σ.1
  let σ' : IrreducibleHilbertRepresentation.{u, u} (FullGroupCStarAlgebra B) :=
    ⟨integratedHilbertRepresentation B σ.1, (isIrreducible_integrated_iff B σ.1).mp σ.2⟩
  obtain ⟨τ, V, hV⟩ := exists_irreducible_dilation J σ' (integratedForm G π₀) V₀ fun b ξ ↦ by
    rw [hJ]
    exact (integratedForm_intertwines_iff B σ.1 (comp π₀ hι.continuous)
      V₀.toContinuousLinearMap).mp hV₀ b ξ
  obtain ⟨ρ, hρ, h1⟩ := exists_group_representation G τ.1
  let π := unitaryOfContractive hρ
  have h2 : (integratedHilbertRepresentation G π).IsIrreducible := by
    refine ⟨τ.2.1, fun W hW hinv ↦ τ.2.2 W hW fun b ξ hξ ↦ ?_⟩
    rw [← h1]
    exact hinv b ξ hξ
  refine ⟨⟨π, (isIrreducible_integrated_iff G π).mpr h2⟩, V, ?_⟩
  refine (integratedForm_intertwines_iff B σ.1 (comp π hι.continuous)
    V.toContinuousLinearMap).mpr fun b ξ ↦ ?_
  rw [← hJ]
  refine (hV b ξ).trans ?_
  rw [← h1]
  rfl

end OpenSubgroupEmbedding

end Papers.PedersenFellMooreRanks
