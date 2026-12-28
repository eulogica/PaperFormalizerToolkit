module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryIrreducibility
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryTopology
public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessiveQuotientStrata
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage
public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources
public import Papers.LiminaryCharacterization20261113.Helpers.BlackadarStrictPositive
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryCorners
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryInduction
public import Papers.LiminaryCharacterization20261113.Helpers.SupportTraceUpper
public import Papers.LiminaryCharacterization20261113.Helpers.StrictPositiveWeights
public import Papers.LiminaryCharacterization20261113.Helpers.RankCutoffs
public import Papers.LiminaryCharacterization20261113.Helpers.HereditarySupport
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryTopology
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.IdealOpenSets
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumCountability
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.Filtrations
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLocality
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenPointLocality
public import Papers.LiminaryCharacterization20261113.Helpers.SupportInvariants
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedSpectrumBaire
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenLengthOne
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessiveQuotientStrata
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Papers.LiminaryCharacterization20261113.Helpers.HereditaryIrreducibility
public import Papers.LiminaryCharacterization20261113.Helpers.IdealSpectrumCorrespondence
public import Papers.LiminaryCharacterization20261113.Helpers.FiniteRepresentationImage

/-! # Target adapter for the hereditary section -/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped CStarAlgebra NNReal Topology

variable {A : Type u} [NonUnitalCStarAlgebra A]

namespace Helpers

private lemma starAlgHom_map_nonneg {B I : Type u}
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra I]
    (φ : B →⋆ₙₐ[ℂ] I) {x : B}
    (hx : (CStarAlgebra.spectralOrder B).le 0 x) :
    (CStarAlgebra.spectralOrder I).le 0 (φ x) := by
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  have hB := CStarAlgebra.spectralOrderedRing B
  letI : PartialOrder I := CStarAlgebra.spectralOrder I
  have hI := CStarAlgebra.spectralOrderedRing I
  rw [StarOrderedRing.nonneg_iff] at hx ⊢
  induction hx using AddSubmonoid.closure_induction with
  | zero => simpa only [map_zero] using (AddSubmonoid.zero_mem _)
  | add x y hx hy ihx ihy => simpa only [map_add] using add_mem ihx ihy
  | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      exact AddSubmonoid.subset_closure ⟨φ w, by simp [map_star]⟩

private lemma starAlgHom_map_le {B I : Type u}
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra I]
    (φ : B →⋆ₙₐ[ℂ] I) {x y : B}
    (hxy : (CStarAlgebra.spectralOrder B).le x y) :
    (CStarAlgebra.spectralOrder I).le (φ x) (φ y) := by
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  have hB := CStarAlgebra.spectralOrderedRing B
  letI : PartialOrder I := CStarAlgebra.spectralOrder I
  have hI := CStarAlgebra.spectralOrderedRing I
  have hnonneg : (CStarAlgebra.spectralOrder B).le 0 (y - x) := by
    exact sub_nonneg.mpr hxy
  have hmap := starAlgHom_map_nonneg φ hnonneg
  have hmap' : (CStarAlgebra.spectralOrder I).le 0 (φ y - φ x) := by
    simpa only [map_sub] using hmap
  exact sub_nonneg.mp hmap'

/-- Given [a set U of spectral points](hyp:U) and [an element a of A](hyp:a),
[the section inclusion sends each element of the hereditary section algebra to the same
element in the ideal supported on U](goal). -/
noncomputable def sectionHereditaryToIdeal (U : Set (Spectrum A)) (a : A) :
    sectionHereditaryAlgebra U a →⋆ₙₐ[ℂ]
      idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) where
  toFun b := ⟨(b : A), b.property.1⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- If [a defines a local section on U around t](hyp:hs), then [every product b x c,
with b and c in its section algebra and x in A, belongs to that section algebra](goal). -/
-- @node: sectionHereditaryAlgebra_corner
lemma sectionHereditaryAlgebra_corner {t : Spectrum A} {U : Set (Spectrum A)} {a : A}
    (hs : LocalSection A t U a) (b c : sectionHereditaryAlgebra U a) (x : A) :
    (b : A) * x * (c : A) ∈ sectionHereditaryAlgebra U a := by
  let I := idealOfSet U
  have hself : IsSelfAdjoint a := by
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    exact IsSelfAdjoint.of_nonneg hs.positive
  have hset : (hereditaryAlgebra a : Set A) =
      closure (Set.range fun s : A ↦ a * s * a) :=
    hereditaryAlgebra_coe_eq_closure_sandwiches_corner hself
  have hb : (b : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    rw [← hset]
    exact b.property.2
  have hc : (c : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    rw [← hset]
    exact c.property.2
  refine ⟨I.mul_mem_right ((b : A) * x) (c : A) (I.mul_mem_right (b : A) x b.property.1), ?_⟩
  change ((b : A) * x * (c : A)) ∈ (hereditaryAlgebra a : Set A)
  rw [hset]
  have hcore (r : A) : ∀ d ∈ closure (Set.range fun s : A ↦ a * s * a),
      (a * r * a) * x * d ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    intro d hd
    have hclosed : IsClosed (closure (Set.range fun s : A ↦ a * s * a)) := isClosed_closure
    have hp : IsClosed {d : A | (a * r * a) * x * d ∈
        closure (Set.range fun s : A ↦ a * s * a)} :=
      hclosed.preimage (continuous_const.mul continuous_id)
    apply (closure_minimal (s := Set.range fun s : A ↦ a * s * a) ?_ hp) hd
    rintro _ ⟨s, rfl⟩
    change (a * r * a) * x * (a * s * a) ∈ closure (Set.range fun q : A ↦ a * q * a)
    have hsand : a * (r * a * x * a * s) * a ∈ hereditaryAlgebra a := by
      apply NonUnitalStarSubalgebra.le_topologicalClosure
      exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨r * a * x * a * s, rfl⟩
    change (a * (r * a * x * a * s) * a) ∈ (hereditaryAlgebra a : Set A) at hsand
    rw [hset] at hsand
    simpa only [mul_assoc] using hsand
  have hclosed : IsClosed (closure (Set.range fun s : A ↦ a * s * a)) := isClosed_closure
  have hp : IsClosed {b : A | b * x * (c : A) ∈
      closure (Set.range fun s : A ↦ a * s * a)} :=
    hclosed.preimage ((continuous_id.mul continuous_const).mul continuous_const)
  have hresult : (b : A) * x * (c : A) ∈ closure (Set.range fun s : A ↦ a * s * a) := by
    apply (closure_minimal (s := Set.range fun s : A ↦ a * s * a) ?_ hp) hb
    rintro _ ⟨r, rfl⟩
    exact hcore r (c : A) hc
  exact hresult
/-- If [a defines a local section on U around t](hyp:hs), then [the range of the
section inclusion contains every positive element of the supporting ideal dominated by
a positive element in that range](goal). -/
theorem sectionHereditaryToIdeal_hereditary {t : Spectrum A} {U : Set (Spectrum A)}
    {a : A} (hs : LocalSection A t U a) :
    IsHereditaryInclusion (sectionHereditaryToIdeal U a) := by
  intro x y hx hy hxy hxrange
  obtain ⟨b, hb⟩ := hxrange
  have hxHer : (x : A) ∈ hereditaryAlgebra a := by
    have heq : (x : A) = (b : A) := by
      simpa [sectionHereditaryToIdeal] using
        congrArg (fun z : idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) => (z : A))
          hb.symm
    rw [heq]
    exact b.property.2
  have hxyA := starAlgHom_map_le
    (NonUnitalStarSubalgebraClass.subtype
      (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U))) hxy
  have hxA : Positive (x : A) := starAlgHom_map_nonneg
    (NonUnitalStarSubalgebraClass.subtype
      (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U))) hx
  have hyA : Positive (y : A) := starAlgHom_map_nonneg
    (NonUnitalStarSubalgebraClass.subtype
      (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U))) hy
  have hHereditary : IsHereditarySubalgebra (hereditaryAlgebra a) :=
    closed_corner_implies_positive_hereditary (hereditaryAlgebra a)
      (NonUnitalStarSubalgebra.isClosed_topologicalClosure _)
      (fun b c z hb hc => hereditaryAlgebra_corner hs.positive (⟨b, hb⟩ : hereditaryAlgebra a) (⟨c, hc⟩ : hereditaryAlgebra a) z)
  have hyH := hHereditary hxA hyA hxyA hxHer
  refine ⟨⟨(y : A), y.property, hyH⟩, ?_⟩
  apply Subtype.ext
  rfl

/-- If [a defines a local section on U around t](hyp:hs), then [every closed
two-sided ideal of the supporting ideal that contains the section algebra is the entire
supporting ideal](goal). -/
theorem sectionHereditaryToIdeal_full {t : Spectrum A} {U : Set (Spectrum A)}
    {a : A} (hs : LocalSection A t U a) :
    IsFullInclusion (sectionHereditaryToIdeal U a) := by
  let I := idealOfSet U
  let hI := idealOfSet_isClosed U
  let S := idealSubalgebra I hI
  have hIopen : idealOpenSet I = U := by
    simpa [I] using idealOpenSet_idealOfSet_eq hs.neighborhood.1
  intro J hJ hRange
  have hopen : idealOpenSet J = Set.univ := by
    ext q
    change (¬ (J : Set S) ⊆ algebraKernel q) ↔ q ∈ Set.univ
    constructor
    · intro _
      trivial
    · intro _
      refine Quotient.inductionOn q ?_
      intro σ hkill
      obtain ⟨c, hc⟩ := HilbertRepresentation.exists_nonzero_action σ
      let π : HilbertRepresentation A := idealExtensionRepresentation I hI σ
      have hπc : π.ρ (c : A) ≠ 0 := by
        change (idealExtensionRepresentation I hI σ).ρ (c : A) ≠ 0
        rw [idealExtensionRepresentation_on_ideal]
        exact hc
      have hInot : ¬ (I : Set A) ⊆ π.kernel := by
        intro hIπ
        have hc0 : (c : A) ∈ π.kernel := hIπ c.property
        change π.ρ (c : A) = 0 at hc0
        apply hπc
        exact hc0
      have hπI : (Quotient.mk _ π : Spectrum A) ∈ idealOpenSet I := by
        change ¬ (I : Set A) ⊆ algebraKernel (Quotient.mk _ π)
        rw [algebraKernel_mk]
        exact hInot
      have hπU : (Quotient.mk _ π : Spectrum A) ∈ U := hIopen ▸ hπI
      have hπa_pos := (hs.finiteSupport (Quotient.mk _ π) hπU).1
      have hπa : π.ρ a ≠ 0 := (π.closedRangeDimension_pos_iff_nonzero a).mp hπa_pos
      have haOpen : (Quotient.mk _ π : Spectrum A) ∈ kernelOpen a := by
        change π.ρ a ≠ 0
        exact hπa
      obtain ⟨b, hbOpen, _⟩ := sectionHereditary_kernelOpen_refinement.{u, u}
        hs hπU haOpen
      have hbRange :
          (sectionHereditaryToIdeal U a b : S) ∈ J := hRange ⟨b, rfl⟩
      have hbKill :
          σ.ρ (sectionHereditaryToIdeal U a b : S) = 0 := by
        have h := hkill hbRange
        change σ.ρ (sectionHereditaryToIdeal U a b : S) = 0 at h
        exact h
      have hπb : π.ρ (b : A) ≠ 0 := by
        change π.ρ (b : A) ≠ 0 at hbOpen
        exact hbOpen
      have hπbEq :
          π.ρ (b : A) = σ.ρ (sectionHereditaryToIdeal U a b : S) := by
        exact idealExtensionRepresentation_on_ideal I hI σ
          (sectionHereditaryToIdeal U a b)
      apply hπb
      rw [hπbEq]
      exact hbKill
  have htopIdeal : idealOfSet (Set.univ : Set (Spectrum S)) =
      (⊤ : TwoSidedIdeal S) := by
    simp [idealOfSet]
  have htopOpen : idealOpenSet (⊤ : TwoSidedIdeal S) = Set.univ := by
    rw [← htopIdeal]
    exact idealOpenSet_idealOfSet_eq isOpen_univ
  let topIdeal : ClosedIdeal S := ⟨⊤, by simp⟩
  have hclosed : (⟨J, hJ⟩ : ClosedIdeal S) = topIdeal := by
    apply closedIdeal_eq_of_idealOpenSet_eq
    rw [hopen]
    simpa [topIdeal] using htopOpen.symm
  have hJtop : J = (⊤ : TwoSidedIdeal S) := by
    have h := congrArg (fun K : ClosedIdeal S => K.1) hclosed
    simpa [topIdeal] using h
  exact hJtop

/-- [The inclusion of the section algebra associated with U and a into its supporting
ideal is injective](goal). -/
theorem sectionHereditaryToIdeal_injective (U : Set (Spectrum A)) (a : A) :
    Function.Injective (sectionHereditaryToIdeal U a) := by
  intro b c h
  apply Subtype.ext
  exact congrArg
    (fun x : idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) => (x : A)) h

/-- [The inclusion of the section algebra associated with U and a has closed range in
its supporting ideal](goal). -/
theorem sectionHereditaryToIdeal_closedRange (U : Set (Spectrum A)) (a : A) :
    IsClosed (Set.range (sectionHereditaryToIdeal U a)) := by
  let I := idealOfSet U
  let hI := idealOfSet_isClosed U
  let S := idealSubalgebra I hI
  have hrange : Set.range (sectionHereditaryToIdeal U a) =
      Subtype.val ⁻¹' (sectionHereditaryAlgebra U a : Set A) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro hx
      refine ⟨⟨(x : A), hx⟩, ?_⟩
      apply Subtype.ext
      rfl
  rw [hrange]
  exact (sectionHereditaryAlgebra_isClosed U a).preimage continuous_subtype_val

/-- If [a defines a local section on U around t](hyp:hs), then [its section inclusion
is injective with closed range, is hereditary, and generates the entire supporting ideal
as a closed two-sided ideal](goal). -/
theorem sectionHereditaryToIdeal_fullHereditary {t : Spectrum A} {U : Set (Spectrum A)}
    {a : A} (hs : LocalSection A t U a) :
    FullHereditaryInclusion (sectionHereditaryToIdeal U a) := by
  exact ⟨sectionHereditaryToIdeal_injective U a,
    sectionHereditaryToIdeal_closedRange U a,
    sectionHereditaryToIdeal_hereditary hs,
    sectionHereditaryToIdeal_full hs⟩

/-- If [a defines a local section on U around t](hyp:hs), then [every irreducible
Hilbert-space representation of its section algebra admits a representation of the
supporting ideal and a linear isometry onto the section algebra's essential space that
intertwines the two actions](goal). -/
theorem sectionHereditaryToIdeal_induction {t : Spectrum A} {U : Set (Spectrum A)}
    {a : A} (hs : LocalSection A t U a)
    (σ : HilbertRepresentation.{u, v} (sectionHereditaryAlgebra U a)) :
    ∃ π : HilbertRepresentation.{u, u}
        (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U)),
      ∃ Uσ : σ.H →ₗᵢ[ℂ] π.H,
        Set.range Uσ =
          (hereditaryEssentialSpace (sectionHereditaryToIdeal U a) π : Set π.H) ∧
          ∀ (b : sectionHereditaryAlgebra U a) (x : σ.H),
            Uσ (σ.ρ b x) = π.ρ (sectionHereditaryToIdeal U a b) (Uσ x) := by
  exact blackadar_full_hereditary_representation_induction
    (sectionHereditaryToIdeal U a) (sectionHereditaryToIdeal_fullHereditary hs) σ

/-- Suppose [a defines a local section on U around t](hyp:hs), [the isometry from
the section representation into the ideal representation has range equal to the section
algebra's essential space](hyp:hUσ), and [it intertwines their actions](hyp:he).
If [the ambient extension acts nontrivially on the supporting ideal](hyp:hnonzero)
and [its value at a is nonzero](hyp:haπ), then [the section representation is unitarily
equivalent to the compression of that extension to the closed range of a](goal). -/
theorem sectionHereditary_inducedUnitaryEquivalent_compression {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (σ : HilbertRepresentation.{u, u} (sectionHereditaryAlgebra U a))
    (πI : HilbertRepresentation.{u, u}
      (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U)))
    (Uσ : σ.H →ₗᵢ[ℂ] πI.H)
    (hUσ : Set.range Uσ =
      (hereditaryEssentialSpace (sectionHereditaryToIdeal U a) πI : Set πI.H))
    (he : ∀ (b : sectionHereditaryAlgebra U a) (x : σ.H),
      Uσ (σ.ρ b x) = πI.ρ (sectionHereditaryToIdeal U a b) (Uσ x))
    (hnonzero : ∃ c ∈ idealOfSet U,
      (idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI).ρ c ≠ 0)
    (haπ : (idealExtensionRepresentation (idealOfSet U)
      (idealOfSet_isClosed U) πI).ρ a ≠ 0) :
    σ.UnitaryEquivalent
      (idealHereditary_compressedRepresentation (idealOfSet U)
        (idealOfSet_isClosed U)
        (idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI)
        hnonzero hs.positive haπ) := by
  let πA := idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI
  let ι := sectionHereditaryToIdeal U a
  let E := hereditaryEssentialSpace ι πI
  let R : Submodule ℂ πI.H :=
    (LinearMap.range (πA.ρ a).toLinearMap).topologicalClosure
  have hAct (b : sectionHereditaryAlgebra U a) :
      πA.ρ (b : A) = πI.ρ (ι b) := by
    simpa [πA, ι, sectionHereditaryToIdeal] using
      (idealExtensionRepresentation_on_ideal (idealOfSet U)
        (idealOfSet_isClosed U) πI (ι b))
  have hIspace :
      (⨆ b : sectionHereditaryAlgebra U a,
        LinearMap.range (πI.ρ (ι b)).toLinearMap) =
      ⨆ b : sectionHereditaryAlgebra U a,
        LinearMap.range (πA.ρ (b : A)).toLinearMap := by
    apply iSup_congr
    intro b
    exact congrArg (fun T : πA.H →L[ℂ] πA.H => LinearMap.range T.toLinearMap) (hAct b).symm
  have hER : E = R := by
    change
      (⨆ b : sectionHereditaryAlgebra U a,
        LinearMap.range (πI.ρ (ι b)).toLinearMap).topologicalClosure =
      (LinearMap.range (πA.ρ a).toLinearMap).topologicalClosure
    rw [hIspace]
    convert (idealHereditary_represented_essentialSpace (idealOfSet U)
      (idealOfSet_isClosed U) πA hnonzero hs.positive) using 1 <;> rfl
  have hUσR : Set.range Uσ = (R : Set πI.H) := by
    rw [hUσ]
    exact congrArg (fun S : Submodule ℂ πI.H => (S : Set πI.H)) hER
  have hUx (x : σ.H) : Uσ x ∈ R := by
    have hx : Uσ x ∈ Set.range Uσ := ⟨x, rfl⟩
    rw [hUσR] at hx
    exact hx
  let g : σ.H →ₗ[ℂ] R := Uσ.toLinearMap.codRestrict R hUx
  have hgNorm (x : σ.H) : ‖g x‖ = ‖x‖ := by
    change ‖Uσ x‖ = ‖x‖
    exact Uσ.norm_map x
  have hgIsometry : Isometry g := AddMonoidHomClass.isometry_of_norm g hgNorm
  let gIso : σ.H →ₗᵢ[ℂ] R := g.toLinearIsometry hgIsometry
  have hgSurj : Function.Surjective gIso := by
    intro y
    have hy : (y : πI.H) ∈ Set.range Uσ := by
      rw [hUσR]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx
  let eR : σ.H ≃ₗᵢ[ℂ] R := LinearIsometryEquiv.ofSurjective gIso hgSurj
  refine ⟨eR, ?_⟩
  intro b x
  apply Subtype.ext
  change Uσ (σ.ρ b x) = πA.ρ (b : A) (Uσ x)
  rw [hAct b]
  exact he b x

/-- If [I is a closed ideal](hyp:hI), [the ambient representations π and τ are
unitarily equivalent](hyp:hπτ), [π acts nontrivially on I](hyp:hnonzeroπ),
[τ acts nontrivially on I](hyp:hnonzeroτ), [a is positive](hyp:ha),
[π sends a to a nonzero operator](hyp:haπ), and [τ sends a to a nonzero
operator](hyp:haτ), then [their hereditary compressions to the respective closed
ranges of a are unitarily equivalent](goal). -/
theorem idealHereditary_compressedRepresentation_unitaryEquivalent
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (π τ : HilbertRepresentation.{u, u} A) (hπτ : π.UnitaryEquivalent τ)
    (hnonzeroπ : ∃ c ∈ I, π.ρ c ≠ 0) (hnonzeroτ : ∃ c ∈ I, τ.ρ c ≠ 0)
    {a : A} (ha : Positive a) (haπ : π.ρ a ≠ 0) (haτ : τ.ρ a ≠ 0) :
    (idealHereditary_compressedRepresentation I hI π hnonzeroπ ha haπ).UnitaryEquivalent
      (idealHereditary_compressedRepresentation I hI τ hnonzeroτ ha haτ) := by
  obtain ⟨U, hU⟩ := hπτ
  let P := LinearMap.range (π.ρ a).toLinearMap
  let Q := LinearMap.range (τ.ρ a).toLinearMap
  have hrange : P.map U.toLinearEquiv.toLinearMap = Q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨U z, (hU a z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨π.ρ a (U.symm z), ⟨U.symm z, rfl⟩, ?_⟩
      simpa using hU a (U.symm z)
  have hclosure : P.topologicalClosure.map U.toLinearEquiv.toLinearMap =
      Q.topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change U.toHomeomorph '' closure (P : Set π.H) = closure (Q : Set τ.H)
    rw [U.toHomeomorph.image_closure]
    have hrangeSet : (U : π.H → τ.H) '' (P : Set π.H) = (Q : Set τ.H) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hrange]
        exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
      · intro hy
        rw [← hrange] at hy
        rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
        exact ⟨x, hx, hxy⟩
    have hrangeHomeo : U.toHomeomorph '' (P : Set π.H) = (Q : Set τ.H) := by
      simpa only [LinearIsometryEquiv.coe_toHomeomorph] using hrangeSet
    exact congrArg closure hrangeHomeo
  let eR : P.topologicalClosure ≃ₗᵢ[ℂ] Q.topologicalClosure :=
    (U.submoduleMap P.topologicalClosure).trans
      (LinearIsometryEquiv.ofEq _ _ hclosure)
  refine ⟨eR, ?_⟩
  intro b x
  apply Subtype.ext
  change U (π.ρ (b : A) x.1) = τ.ρ (b : A) (U x.1)
  exact hU (b : A) x.1

/-- If [a defines a local section on U around t](hyp:hs), then [every irreducible
representation of its section algebra admits an ideal representation and an intertwining
isometry onto its essential space, whose ambient extension acts nontrivially on the ideal
and on a, represents a point of U, and has hereditary compression unitarily equivalent to
the original section representation](goal). -/
theorem sectionHereditary_induction_point {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (σ : HilbertRepresentation.{u, u} (sectionHereditaryAlgebra U a)) :
    ∃ πI : HilbertRepresentation.{u, u}
        (idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U)),
      ∃ Uσ : σ.H →ₗᵢ[ℂ] πI.H,
        ∃ hUσ : Set.range Uσ =
          (hereditaryEssentialSpace (sectionHereditaryToIdeal U a) πI : Set πI.H),
        ∃ he : ∀ (b : sectionHereditaryAlgebra U a) (x : σ.H),
          Uσ (σ.ρ b x) = πI.ρ (sectionHereditaryToIdeal U a b) (Uσ x),
        ∃ hnonzero : ∃ c ∈ idealOfSet U,
          (idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI).ρ c ≠ 0,
        ∃ haπ : (idealExtensionRepresentation (idealOfSet U)
          (idealOfSet_isClosed U) πI).ρ a ≠ 0,
        ∃ s : U,
          s.1 = Quotient.mk _
            (idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI) ∧
          σ.UnitaryEquivalent (idealHereditary_compressedRepresentation (idealOfSet U)
            (idealOfSet_isClosed U)
            (idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI)
            hnonzero hs.positive haπ) := by
  obtain ⟨πI, Uσ, hUσ, he⟩ := sectionHereditaryToIdeal_induction hs σ
  let πA := idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI
  have hnonzero : ∃ c ∈ idealOfSet U, πA.ρ c ≠ 0 := by
    apply (ideal_not_annihilated_iff (idealOfSet U) πA).mp
    intro hsubset
    have hzero (b : idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U)) :
        πI.ρ b = 0 := by
      have hb := hsubset b.property
      change πA.ρ (b : A) = 0 at hb
      rw [idealExtensionRepresentation_on_ideal] at hb
      exact hb
    have hspan : Submodule.span ℂ
        (Set.range fun p : idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) × πI.H ↦
          πI.ρ p.1 p.2) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, x⟩, rfl⟩
      simp [hzero b]
    have hspanClosure : (Submodule.span ℂ
        (Set.range fun p : idealSubalgebra (idealOfSet U) (idealOfSet_isClosed U) × πI.H ↦
          πI.ρ p.1 p.2)).topologicalClosure ≤ ⊥ := by
      calc
        _ ≤ (⊥ : Submodule ℂ πI.H).topologicalClosure :=
          Submodule.topologicalClosure_mono hspan
        _ = ⊥ := by simp
    have htop : (⊤ : Submodule ℂ πI.H) ≤ ⊥ := by
      rw [← πI.nondegenerate]
      exact hspanClosure
    have htopbot : (⊤ : Submodule ℂ πI.H) = ⊥ := (top_le_iff.mp htop).symm
    letI : Nontrivial πI.H := πI.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : πI.H)
    have hxTop : x ∈ (⊤ : Submodule ℂ πI.H) := Submodule.mem_top
    rw [htopbot] at hxTop
    have hx0 : x = 0 := by simpa using hxTop
    exact hx hx0
  have hpoint : (Quotient.mk _ πA : Spectrum A) ∈ U := by
    rw [← idealOpenSet_idealOfSet_eq hs.neighborhood.1]
    exact (ideal_not_annihilated_iff (idealOfSet U) πA).mpr hnonzero
  have hpos : 0 < πA.closedRangeDimension a := by
    rw [← elementRank_mk a πA]
    exact (hs.finiteSupport (Quotient.mk _ πA) hpoint).1
  have haπ : πA.ρ a ≠ 0 :=
    (πA.closedRangeDimension_pos_iff_nonzero a).mp hpos
  refine ⟨πI, Uσ, hUσ, he, hnonzero, haπ, ⟨Quotient.mk _ πA, hpoint⟩, rfl, ?_⟩
  exact sectionHereditary_inducedUnitaryEquivalent_compression hs σ πI Uσ hUσ he
    hnonzero haπ

/-- If [a defines a local section on U around t](hyp:hs), then [the chosen
representative of any point s in U acts nontrivially on the supporting ideal and sends a
to a nonzero operator](goal). -/
theorem sectionHereditary_canonicalCompression_data {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) (s : U) :
    (∃ c ∈ idealOfSet U, (Quotient.out s.1).ρ c ≠ 0) ∧
      (Quotient.out s.1).ρ a ≠ 0 := by
  let q : AlgebraDual.{u, u} A := s.1
  let π : HilbertRepresentation.{u, u} A := Quotient.out q
  have hclass : Quotient.mk _ π = q := Quotient.out_eq q
  have hpoint : (Quotient.mk _ π : Spectrum A) ∈ U := hclass ▸ s.2
  have hIopen : idealOpenSet (idealOfSet U) = U :=
    idealOpenSet_idealOfSet_eq hs.neighborhood.1
  have hnot : ¬ (idealOfSet U : Set A) ⊆ π.kernel := by
    rw [← algebraKernel_mk π]
    change (Quotient.mk _ π : Spectrum A) ∈ idealOpenSet (idealOfSet U)
    rw [hIopen]
    exact hpoint
  have hnonzero : ∃ c ∈ idealOfSet U, π.ρ c ≠ 0 :=
    (ideal_not_annihilated_iff (idealOfSet U) π).mp hnot
  have hpos : 0 < π.closedRangeDimension a := by
    have hf := (hs.finiteSupport (Quotient.mk _ π) hpoint).1
    simpa [elementWeight, elementRank_mk] using hf
  exact ⟨hnonzero, π.closedRangeDimension_pos_iff_nonzero a |>.mp hpos⟩

/-- Given [a local section defined by a on U around t](hyp:hs) and [a spectral
point s in U](hyp:s), [the canonical compression restricts the chosen representative
of s to the closed range of its value at a, yielding a representation of the section
algebra](goal). -/
@[irreducible] noncomputable def sectionHereditary_canonicalCompression {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) (s : U) :
    HilbertRepresentation.{u, u} (sectionHereditaryAlgebra U a) :=
  idealHereditary_compressedRepresentation (idealOfSet U)
    (idealOfSet_isClosed U)
    (Quotient.out (s.1 : AlgebraDual.{u, u} A))
    (sectionHereditary_canonicalCompression_data hs s).1 hs.positive
    (sectionHereditary_canonicalCompression_data hs s).2

/-- If [a defines a local section on U around t](hyp:hs), then [the Hilbert-space
dimension of the canonical compression at any point s in U equals the element weight of
a at s](goal). -/
theorem sectionHereditary_canonicalCompression_dimension {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) (s : U) :
    hilbertDimension (sectionHereditary_canonicalCompression hs s).H =
      elementWeight a s.1 := by
  let q : AlgebraDual.{u, u} A := s.1
  let π : HilbertRepresentation.{u, u} A := Quotient.out q
  have hclass : Quotient.mk _ π = q := Quotient.out_eq q
  have hclass' : Quotient.mk _ π = s.1 := by simpa [q] using hclass
  unfold sectionHereditary_canonicalCompression
  change π.closedRangeDimension a = elementWeight a s.1
  rw [← elementRank_mk a π]
  change elementRank a (Quotient.mk _ π) = elementRank a s.1
  exact congrArg (elementRank a) hclass'

/-- Given [a local section defined by a on U around t](hyp:hs), [the canonical
spectral map sends each point of U to the unitary-equivalence class of its canonical
compression to the section algebra](goal). -/
noncomputable def sectionHereditary_canonicalMap {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) :
    U → Spectrum (sectionHereditaryAlgebra U a) :=
  fun s ↦ Quotient.mk _ (sectionHereditary_canonicalCompression hs s)

set_option maxHeartbeats 400000
/-- If [a defines a local section on U around t](hyp:hs), then [an element b of
the section algebra belongs to the kernel at the canonical image of s exactly when its
ambient value belongs to the kernel at s](goal). -/
theorem sectionHereditary_canonicalMap_kernel {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (s : U) (b : sectionHereditaryAlgebra U a) :
    b ∈ algebraKernel (sectionHereditary_canonicalMap hs s) ↔
      (b : A) ∈ algebraKernel s.1 := by
  change b ∈ algebraKernel (Quotient.mk _ (sectionHereditary_canonicalCompression hs s)) ↔ _
  rw [algebraKernel_mk]
  change (sectionHereditary_canonicalCompression hs s).ρ b = 0 ↔ _
  let π : HilbertRepresentation.{u, u} A := Quotient.out s.1
  have hclass : Quotient.mk _ π = s.1 := Quotient.out_eq s.1
  have hdata := sectionHereditary_canonicalCompression_data hs s
  unfold sectionHereditary_canonicalCompression
  change (idealHereditary_compressedRepresentation (idealOfSet U)
    (idealOfSet_isClosed U) π hdata.1 hs.positive hdata.2).ρ b = 0 ↔ _
  have hker := idealHereditary_compressedRepresentation_kernel
    (idealOfSet U) (idealOfSet_isClosed U) π hdata.1 hs.positive hdata.2 b
  have hrhs : (b : A) ∈ algebraKernel s.1 ↔ π.ρ (b : A) = 0 := by
    rw [← hclass, algebraKernel_mk]
    change π.ρ (b : A) = 0 ↔ π.ρ (b : A) = 0
    exact Iff.rfl
  exact hker.trans hrhs.symm
set_option maxHeartbeats 200000

/-- If [a defines a local section on U around t](hyp:hs), then [every spectral
point of the section algebra is the canonical image of some point of U](goal). -/
theorem sectionHereditary_canonicalMap_surjective {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) :
    Function.Surjective (sectionHereditary_canonicalMap hs) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro σ
  obtain ⟨πI, Uσ, hUσ, he, hnonzero, haπ, s, hsπ, hσcomp⟩ :=
    sectionHereditary_induction_point hs σ
  let πA := idealExtensionRepresentation (idealOfSet U) (idealOfSet_isClosed U) πI
  let π0 : HilbertRepresentation.{u, u} A :=
    Quotient.out (s.1 : AlgebraDual.{u, u} A)
  have hclass0 : Quotient.mk _ π0 = Quotient.mk _ πA :=
    (Quotient.out_eq (s.1 : AlgebraDual.{u, u} A)).trans hsπ
  have hπunitary : π0.UnitaryEquivalent πA := Quotient.exact hclass0
  have hdata := sectionHereditary_canonicalCompression_data hs s
  have hcomp :
      (sectionHereditary_canonicalCompression hs s).UnitaryEquivalent
        (idealHereditary_compressedRepresentation (idealOfSet U)
          (idealOfSet_isClosed U) πA hnonzero hs.positive haπ) := by
    unfold sectionHereditary_canonicalCompression
    change (idealHereditary_compressedRepresentation (idealOfSet U)
      (idealOfSet_isClosed U) π0 hdata.1 hs.positive hdata.2).UnitaryEquivalent _
    exact idealHereditary_compressedRepresentation_unitaryEquivalent
      (idealOfSet U) (idealOfSet_isClosed U) π0 πA hπunitary hdata.1 hnonzero
      hs.positive hdata.2 haπ
  have hfinal :
      (sectionHereditary_canonicalCompression hs s).UnitaryEquivalent σ := by
    rcases hcomp with ⟨V, hV⟩
    rcases hσcomp with ⟨W, hW⟩
    refine ⟨V.trans W.symm, ?_⟩
    intro b x
    change W.symm (V ((sectionHereditary_canonicalCompression hs s).ρ b x)) =
      σ.ρ b (W.symm (V x))
    rw [hV b x]
    simpa using congrArg W.symm (hW b (W.symm (V x))).symm
  exact ⟨s, Quotient.sound hfinal⟩

/-- If [a defines a local section on U around t](hyp:hs), then [every irreducible
representation of its section algebra has finite Hilbert-space dimension](goal). -/
theorem sectionHereditary_canonicalMap_finiteWeight {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) :
    FiniteWeight (dimensionWeight (sectionHereditaryAlgebra U a)) := by
  intro q
  obtain ⟨s, hsq⟩ := sectionHereditary_canonicalMap_surjective hs q
  rw [← hsq]
  change hilbertDimension (sectionHereditary_canonicalCompression hs s).H ≠ ⊤
  rw [sectionHereditary_canonicalCompression_dimension]
  exact (hs.finiteSupport s s.2).2.ne

/-- If [a defines a local section on U around t](hyp:hs), then [its section
algebra is preliminary: it is type I and all its irreducible representations have finite
Hilbert-space dimension](goal). -/
theorem sectionHereditary_canonicalMap_isPreliminary {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a) :
    IsPreliminary (sectionHereditaryAlgebra U a) := by
  have hfinite := sectionHereditary_canonicalMap_finiteWeight hs
  exact ⟨isTypeI_of_finiteWeight hfinite, hfinite⟩

/-- If [a defines a local section on U around t](hyp:hs) and [the element weight
of a satisfies the weight axioms](hyp:hw), then [the section algebra is preliminary
and its spectrum is homeomorphic to U in a way that preserves kernels and identifies
dimension weight with the element weight of a; every strictly positive element of the
section algebra has that same ambient weight on U and weight zero outside U](goal). -/
theorem sectionHereditary_fullCorrespondence {t : Spectrum A}
    {U : Set (Spectrum A)} {a : A} (hs : LocalSection A t U a)
    (hw : IsWeight (elementWeight a)) :
    IsPreliminary (sectionHereditaryAlgebra U a) ∧
      ∃ e : Spectrum (sectionHereditaryAlgebra U a) ≃ₜ U,
        (∀ (s : U) (b : sectionHereditaryAlgebra U a),
          b ∈ algebraKernel (e.symm s) ↔ (b : A) ∈ algebraKernel s.1) ∧
        (∀ s, dimensionWeight (sectionHereditaryAlgebra U a) s =
          elementWeight a (e s).1) ∧
        (∀ b : sectionHereditaryAlgebra U a, HereditarySectionStrictPositive U a b →
          (∀ s ∈ U, elementWeight (b : A) s = elementWeight a s) ∧
          (∀ s ∉ U, elementWeight (b : A) s = 0)) := by
  classical
  have hU : U ⊆ idealOpenSet (idealOfSet U) :=
    subset_idealOpenSet_idealOfSet hs.neighborhood.1
  let f : U → Spectrum (sectionHereditaryAlgebra U a) :=
    sectionHereditary_canonicalMap hs
  have hkernel : ∀ (s : U) (b : sectionHereditaryAlgebra U a),
      b ∈ algebraKernel (f s) ↔ (b : A) ∈ algebraKernel s.1 := by
    intro s b
    exact sectionHereditary_canonicalMap_kernel hs s b
  have hf : Topology.IsInducing f := sectionHereditary_isInducing_of_kernel hs f hkernel
  have hinj : Function.Injective f :=
    sectionHereditary_injective_of_kernel hs hw f hkernel
  have hsurj : Function.Surjective f := sectionHereditary_canonicalMap_surjective hs
  have hB : IsPreliminary (sectionHereditaryAlgebra U a) :=
    sectionHereditary_canonicalMap_isPreliminary hs
  let e0 : U ≃ₜ Spectrum (sectionHereditaryAlgebra U a) :=
    (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hf
  let e : Spectrum (sectionHereditaryAlgebra U a) ≃ₜ U := e0.symm
  have he : ∀ s : U, e.symm s = f s := by
    intro s
    change e0 s = f s
    rfl
  refine ⟨hB, e, ?_, ?_, ?_⟩
  · intro s b
    rw [he s]
    exact hkernel s b
  · intro q
    have hq : f (e q) = q := (he (e q)).symm.trans (e.symm_apply_apply q)
    calc
      dimensionWeight (sectionHereditaryAlgebra U a) q =
          dimensionWeight (sectionHereditaryAlgebra U a) (f (e q)) := by
        rw [hq]
      _ = hilbertDimension (sectionHereditary_canonicalCompression hs (e q)).H := rfl
      _ = elementWeight a (e q).1 := sectionHereditary_canonicalCompression_dimension hs (e q)
  · intro b hb
    exact ⟨fun s hsU ↦ sectionHereditary_elementWeight_eq_of_strictlyPositive U
        hs.positive b hb s (hU hsU),
      fun s hsNotU ↦ sectionHereditaryAlgebra_elementWeight_eq_zero_outside U a b hsNotU⟩

end Helpers
end Papers.LiminaryCharacterization20261113
