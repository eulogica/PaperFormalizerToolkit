module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRepresentationDisintegration

/-!
# Full group C*-algebra and integrated representations

The universal-seminorm quotient and C*-completion are constructed in Lean from the actual
Haar L1 carrier. Integration of strongly continuous unitary representations of a locally compact
Hausdorff group is a bijection onto the nondegenerate representations of the full group
C*-algebra, and it preserves intertwiners and closed invariant subspaces.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open Filter Topology
open scoped InnerProductSpace

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

-- keep: Preserve blackadar_full_group_cstar_construction_exists, the proved public interface recorded in the discharged source-registration history; its original type/proof and provenance must remain available after the refined source migration.
/-- For a locally compact Hausdorff group G with its Borel measurable structure,
[there exists a full group C*-algebra construction, including the Haar L1 algebra, universal
seminorm, quotient by the seminorm's null space, and completion](goal).

Blackadar (2006), §II.10.2.3, printed p. 198 / published scan PDF p. 213 describes this
universal enveloping C*-algebra construction. -/
theorem blackadar_full_group_cstar_construction_exists :
    Nonempty (FullGroupCStarConstruction G) :=
  canonical_full_group_cstar_construction_exists G

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G),
the [chosen full group C*-algebra construction](goal) uses the Haar L1 algebra and its
completion in the universal C*-seminorm. -/
noncomputable def fullGroupCStarConstruction : FullGroupCStarConstruction G :=
  { l1 := haarL1GroupAlgebra G
    completion := HaarUniversal.completion G (haarL1GroupAlgebra G) }

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G),
the [full group C*-algebra](goal) is the space obtained by completing the Haar L1 algebra
after quotienting out the null space of the universal C*-seminorm. -/
abbrev FullGroupCStarAlgebra : Type u :=
  (fullGroupCStarConstruction G).completion.Carrier

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G),
the [C*-algebra structure on its full group algebra](goal) is inherited from the universal
completion; an identity element is not required. -/
noncomputable instance fullGroupCStarAlgebra_inst :
    NonUnitalCStarAlgebra (FullGroupCStarAlgebra G) :=
  (fullGroupCStarConstruction G).completion.instNonUnitalCStarAlgebra

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G) and
[a Haar-integrable complex function f, identified up to equality almost everywhere](hyp:f),
the [full C*-seminorm of f](goal) is its seminorm in the chosen universal completion. -/
noncomputable def fullGroupCStarSeminorm (f : HaarL1 G) : NNReal :=
  (fullGroupCStarConstruction G).completion.fullCStarSeminorm f

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G),
the [canonical completion map](goal) is the complex-linear map from the Haar L1 algebra
modulo the universal seminorm's null space into the full group C*-algebra. -/
noncomputable def fullGroupCStarCompletionMap :
    ((HaarL1 G) ⧸ (fullGroupCStarConstruction G).completion.nullSubmodule) →ₗ[ℂ]
      FullGroupCStarAlgebra G :=
  (fullGroupCStarConstruction G).completion.completionMap

/-- For a locally compact Hausdorff group G with its Borel measurable structure and
[a Haar L1 function f](hyp:f), [the norm of f's image under quotienting and completion equals
the full C*-seminorm of f](goal). -/
theorem fullGroupCStarCompletionMap_norm (f : HaarL1 G) :
    ‖fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)‖₊ =
      fullGroupCStarSeminorm G f :=
  (fullGroupCStarConstruction G).completion.quotient_norm f

/-- [The canonical map from Haar-integrable functions into the full group
C*-algebra has dense image](goal). -/
lemma fullGroupCStarL1_denseRange : DenseRange (fun f : HaarL1 G ↦
    fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) := by
  let N := (fullGroupCStarConstruction G).completion.nullSubmodule
  have hrange : Set.range (fun f : HaarL1 G ↦
      fullGroupCStarCompletionMap G (Submodule.mkQ N f)) =
      Set.range (fullGroupCStarCompletionMap G) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Submodule.mkQ N f, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨f, rfl⟩
  change Dense _
  rw [hrange]
  exact (fullGroupCStarConstruction G).completion.dense_range

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G) and
[a strongly continuous unitary representation π of G](hyp:π), the [integrated L1 form](goal)
is the continuous complex-linear map sending each Haar L1 function to its integrated operator
on the representation's Hilbert space. -/
noncomputable def integratedL1Form
    (π : StronglyContinuousUnitaryRepresentation G) :
    HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) :=
  integratedL1FormFor G (fullGroupCStarConstruction G).l1 π

-- keep: Preserve blackadar_full_norm_dominates_integrated, the proved public interface recorded in the discharged source-registration history; its original type/proof and provenance must remain available after the refined source migration.
/-- For a locally compact Hausdorff group G with its Borel measurable structure,
[a strongly continuous unitary representation π in the same universe as G](hyp:π), and
[a Haar L1 function f](hyp:f), [the norm of the integrated operator for f is at most the full
C*-seminorm of f](goal). -/
theorem blackadar_full_norm_dominates_integrated
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (f : HaarL1 G) :
    ‖integratedL1Form G π f‖₊ ≤ fullGroupCStarSeminorm G f := by
  change ‖integratedL1Form G π f‖₊ ≤
    (fullGroupCStarConstruction G).completion.fullCStarSeminorm f
  rw [(fullGroupCStarConstruction G).completion.seminorm_eq_universal]
  change ‖integratedL1Form G π f‖₊ ≤ sSup (Set.range
    fun σ : StronglyContinuousUnitaryRepresentation.{u, u} G ↦ ‖integratedL1Form G σ f‖₊)
  apply le_csSup
  · refine ⟨‖f‖₊, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact (Classical.choice (blackadar_integrated_l1_form_exists G
      (fullGroupCStarConstruction G).l1 σ)).norm_le f
  · exact ⟨π, rfl⟩
-- keep: Preserve blackadar_full_norm_least_majorant, the proved public interface recorded in the discharged source-registration history; its original type/proof and provenance must remain available after the refined source migration.
/-- For a locally compact Hausdorff group G with its Borel measurable structure,
[a Haar L1 function f](hyp:f), and [a nonnegative real bound C](hyp:C), suppose [every strongly
continuous unitary representation in the same universe as G gives an integrated operator for f
of norm at most C](hyp:hC). Then [the full C*-seminorm of f is at most C](goal). -/
theorem blackadar_full_norm_least_majorant
    (f : HaarL1 G) (C : NNReal)
    (hC : ∀ π : StronglyContinuousUnitaryRepresentation.{u, u} G,
      ‖integratedL1Form G π f‖₊ ≤ C) :
    fullGroupCStarSeminorm G f ≤ C := by
  change (fullGroupCStarConstruction G).completion.fullCStarSeminorm f ≤ C
  rw [(fullGroupCStarConstruction G).completion.seminorm_eq_universal]
  change sSup (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
    ‖integratedL1Form G π f‖₊) ≤ C
  apply csSup_le'
  rintro _ ⟨π, rfl⟩
  exact hC π

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G) and
[a strongly continuous unitary representation π of G](hyp:π), [there exists a unique complex
star-algebra homomorphism from the full group C*-algebra to the bounded operators on the
representation's Hilbert space that agrees with the integrated L1 form on the canonical image
of every Haar L1 function](goal).

Blackadar (2006), §II.10.2.4, printed p. 198 / published scan PDF p. 213.
Nondegeneracy is recorded separately in blackadar_integrated_form_nondegenerate. -/
theorem blackadar_integrated_form_extension_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : StronglyContinuousUnitaryRepresentation G) :
    ∃ Φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H),
      (∀ f : HaarL1 G,
        Φ (fullGroupCStarCompletionMap G
          (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
          integratedL1Form G π f) ∧
      (∀ Ψ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H),
        (∀ f : HaarL1 G,
          Ψ (fullGroupCStarCompletionMap G
            (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
            integratedL1Form G π f) → Ψ = Φ) := by
  let L1 := haarL1GroupAlgebra G
  let p := HaarUniversal.data G L1
  let ρ : HaarUniversal.Algebra G L1 →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
    HaarUniversal.integratedStarHom G L1 π
  have hρ : ∀ f : HaarUniversal.Algebra G L1, ‖ρ f‖ ≤ p.seminorm f :=
    HaarUniversal.operator_le_anyUniverse G L1 π
  let Φ : CanonicalCStarCompletion.Carrier p →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
    CanonicalCStarCompletion.lift p (D := π.H →L[ℂ] π.H) ρ hρ
  refine ⟨Φ, ?_, ?_⟩
  · intro f
    exact CanonicalCStarCompletion.lift_of p ρ hρ
      (show HaarUniversal.Algebra G L1 from f)
  · intro Ψ hΨ
    apply CanonicalCStarCompletion.lift_unique p ρ hρ Ψ
    intro f
    exact hΨ (show HaarL1 G from f)


/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G) and
[a strongly continuous unitary representation π of G](hyp:π), the [integrated form on the full
group C*-algebra](goal) is the unique complex star-algebra homomorphism to bounded operators
extending the integrated L1 form. -/
noncomputable def integratedForm
    (π : StronglyContinuousUnitaryRepresentation G) :
    FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) :=
  Classical.choose (blackadar_integrated_form_extension_exists G π)

/-- For a locally compact Hausdorff group G with its Borel measurable structure,
[a strongly continuous unitary representation π of G](hyp:π), and [a Haar L1 function f](hyp:f),
[applying the integrated C*-algebra form to the canonical image of f gives exactly its
integrated L1 operator](goal). -/
theorem integratedForm_agrees
    (π : StronglyContinuousUnitaryRepresentation G) (f : HaarL1 G) :
    integratedForm G π
        (fullGroupCStarCompletionMap G
          (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
      integratedL1Form G π f :=
  (Classical.choose_spec (blackadar_integrated_form_extension_exists G π)).1 f

/-- For a locally compact Hausdorff group G with its Borel measurable structure and
[a strongly continuous unitary representation π of G](hyp:π), let [Ψ be a complex star-algebra
homomorphism from the full group C*-algebra to bounded operators on the representation's
Hilbert space](hyp:Ψ). If [Ψ agrees with the integrated L1 form on the canonical image of
every Haar L1 function](hyp:hΨ), then [Ψ equals the chosen integrated form](goal). -/
theorem integratedForm_unique
    (π : StronglyContinuousUnitaryRepresentation G)
    (Ψ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H))
    (hΨ : ∀ f : HaarL1 G,
      Ψ (fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
        integratedL1Form G π f) :
    Ψ = integratedForm G π :=
  (Classical.choose_spec (blackadar_integrated_form_extension_exists G π)).2 Ψ hΨ

/-- For [a strongly continuous unitary representation π of G](hyp:π) and [a Haar L1 function
f](hyp:f), [the integrated C*-algebra form at the canonical image of f is the operator
ξ ↦ ∫ f(y) π(y)ξ dy](goal). -/
theorem integratedForm_canonical (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (f : HaarL1 G) :
    integratedForm G π
        (fullGroupCStarCompletionMap G
          (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) =
      π.isContractiveRepresentation.integratedForm _ f := by
  rw [integratedForm_agrees]
  exact congrArg (fun T : HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) ↦ T f)
    (integratedL1FormFor_eq (fullGroupCStarConstruction G).l1 π)

/-- [The integrated form of a strongly continuous unitary representation of G is a nondegenerate
representation of the full group C*-algebra](goal) (Blackadar 2006, §II.10.2.4, printed
p. 198). -/
theorem blackadar_integrated_form_nondegenerate
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : StronglyContinuousUnitaryRepresentation G) :
    (⨆ a : FullGroupCStarAlgebra G,
      LinearMap.range (integratedForm G π a).toLinearMap).topologicalClosure = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← π.isContractiveRepresentation.nondegenerate (μ := MeasureTheory.Measure.haar)]
  refine Submodule.topologicalClosure_mono (iSup_le fun f ↦ ?_)
  rw [← integratedForm_canonical G π f]
  exact le_iSup (fun a : FullGroupCStarAlgebra G ↦
    LinearMap.range (integratedForm G π a).toLinearMap) _

/-- [A bounded operator intertwines two strongly continuous unitary representations of G exactly
when it intertwines their integrated forms on the full group C*-algebra](goal). -/
theorem integratedForm_intertwines_iff (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    (σ : StronglyContinuousUnitaryRepresentation.{u, w} G) (T : π.H →L[ℂ] σ.H) :
    (∀ x ξ, T (π.op x ξ) = σ.op x (T ξ)) ↔
      ∀ a ξ, T (integratedForm G π a ξ) = integratedForm G σ a (T ξ) := by
  rw [π.isContractiveRepresentation.intertwines_iff (μ := MeasureTheory.Measure.haar)
    σ.isContractiveRepresentation T]
  refine ⟨fun h a ξ ↦ ?_, fun h f ξ ↦ ?_⟩
  · refine (fullGroupCStarL1_denseRange G).induction_on (p := fun a ↦
      T (integratedForm G π a ξ) = integratedForm G σ a (T ξ)) a (isClosed_eq
        (T.continuous.comp (continuous_starHom_apply _ ξ))
          (continuous_starHom_apply _ _)) fun f ↦ ?_
    rw [integratedForm_canonical, integratedForm_canonical]
    exact h f ξ
  · rw [← integratedForm_canonical, ← integratedForm_canonical]
    exact h _ ξ

/-- [A closed subspace](hyp:hV) [is invariant under a strongly continuous unitary representation of
G exactly when it is invariant under its integrated form on the full group C*-algebra](goal). -/
theorem integratedForm_invariant_iff (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    {V : Submodule ℂ π.H} (hV : IsClosed (V : Set π.H)) :
    (∀ x, ∀ ξ ∈ V, π.op x ξ ∈ V) ↔ ∀ a, ∀ ξ ∈ V, integratedForm G π a ξ ∈ V := by
  rw [π.isContractiveRepresentation.invariant_iff (μ := MeasureTheory.Measure.haar) hV]
  refine ⟨fun h a ξ hξ ↦ ?_, fun h f ξ hξ ↦ ?_⟩
  · refine (fullGroupCStarL1_denseRange G).induction_on (p := fun a ↦
      integratedForm G π a ξ ∈ V) a (hV.preimage (continuous_starHom_apply _ ξ)) fun f ↦ ?_
    rw [integratedForm_canonical]
    exact h f ξ hξ
  · rw [← integratedForm_canonical]
    exact h _ ξ hξ

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G) and
[a strongly continuous unitary representation π of G](hyp:π), the [integrated Hilbert-space
representation](goal) uses the same Hilbert space and the integrated C*-algebra form, whose
operator ranges together span a dense subspace. -/
noncomputable def integratedHilbertRepresentation
    (π : StronglyContinuousUnitaryRepresentation G) :
    HilbertRepresentation (FullGroupCStarAlgebra G) where
  H := π.H
  ρ := integratedForm G π
  nondegenerate := blackadar_integrated_form_nondegenerate G π

/-- For [a complex C*-algebra A, not necessarily with an identity](hyp:A), the
[unitary-equivalence relation on nondegenerate Hilbert-space representations](goal) identifies
two representations exactly when a unitary operator intertwines their actions. -/
def HilbertRepresentationSetoid (A : Type u) [NonUnitalCStarAlgebra A] :
    Setoid (HilbertRepresentation A) where
  r π σ := π.UnitaryEquivalent σ
  iseqv := ⟨
    HilbertRepresentation.unitaryEquivalent_refl,
    fun {_π _σ} h => HilbertRepresentation.unitaryEquivalent_symm h,
    fun {_π _σ _τ} h₁ h₂ => HilbertRepresentation.unitaryEquivalent_trans h₁ h₂⟩

/-- For [a complex C*-algebra A, not necessarily with an identity](hyp:A), the
[space of representation classes](goal) consists of nondegenerate Hilbert-space
representations of A identified under unitary equivalence. -/
abbrev AlgebraRepresentationClasses (A : Type u) [NonUnitalCStarAlgebra A] :=
  Quotient (HilbertRepresentationSetoid A)

/-- For [a Haar L1 function f](hyp:f), [the norm of its canonical image in the full group
C*-algebra is at most its L1 norm](goal). -/
theorem norm_fullGroupCStarCompletionMap_le (f : HaarL1 G) :
    ‖fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)‖ ≤ ‖f‖ := by
  have h1 : fullGroupCStarSeminorm G f ≤ ‖f‖₊ :=
    blackadar_full_norm_least_majorant G f ‖f‖₊ fun π ↦
      (Classical.choice (blackadar_integrated_l1_form_exists G
        (fullGroupCStarConstruction G).l1 π)).norm_le f
  rw [← fullGroupCStarCompletionMap_norm] at h1
  exact_mod_cast h1

/-- [Every nondegenerate representation of the full group C*-algebra on a Hilbert space](hyp:π) [is
the integrated form of a strongly continuous unitary representation of G on that space](goal). -/
theorem exists_group_representation
    (π : HilbertRepresentation.{u, v} (FullGroupCStarAlgebra G)) :
    ∃ (ρ : G → π.H →L[ℂ] π.H) (hρ : HaarConvolution.IsContractiveRepresentation ρ),
      integratedForm G (unitaryOfContractive hρ) = π.ρ := by
  let j (f : HaarL1 G) : FullGroupCStarAlgebra G := fullGroupCStarCompletionMap G
    (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)
  have hj (f : HaarL1 G) : ‖π.ρ (j f)‖ ≤ ‖f‖ :=
    (NonUnitalStarAlgHom.norm_apply_le π.ρ _).trans (norm_fullGroupCStarCompletionMap_le G f)
  let P : HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) := LinearMap.mkContinuous
    { toFun := fun f ↦ π.ρ (j f)
      map_add' := fun f g ↦ by simp only [j, map_add]
      map_smul' := fun c f ↦ by simp only [j, map_smul, RingHom.id_apply] } 1
    fun f ↦ (hj f).trans_eq (one_mul _).symm
  have hmul (f g : HaarL1 G) :
      P ((fullGroupCStarConstruction G).l1.convolution f g) = P f * P g := by
    change π.ρ (j _) = π.ρ (j f) * π.ρ (j g)
    rw [← map_mul]
    exact congrArg π.ρ ((fullGroupCStarConstruction G).completion.completion_mul f g)
  have hnd : (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← π.nondegenerate]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun a ↦ ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨ξ, rfl⟩
    refine (fullGroupCStarL1_denseRange G).induction_on (p := fun a ↦
      π.ρ a ξ ∈ (⨆ f, LinearMap.range (P f).toLinearMap).topologicalClosure) a
        ((Submodule.isClosed_topologicalClosure _).preimage
          (continuous_starHom_apply _ ξ)) fun f ↦ ?_
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem f ⟨ξ, rfl⟩)
  obtain ⟨ρ, hρ, h1⟩ :=
    exists_contractive_of_nondegenerate (fullGroupCStarConstruction G).l1 hmul hj hnd
  refine ⟨ρ, hρ, (integratedForm_unique G (unitaryOfContractive hρ) π.ρ fun f ↦ ?_).symm⟩
  have h2 := congrArg (fun T : HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) ↦ T f)
    (integratedL1FormFor_eq (fullGroupCStarConstruction G).l1 (unitaryOfContractive hρ))
  exact (h2.trans (congrArg (fun T : HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) ↦ T f) h1)).symm

/-- [Integration gives a bijection between strongly continuous unitary representations of G and
nondegenerate representations of the full group C*-algebra, up to unitary equivalence, sending the
class of each group representation to the class of its integrated representation](goal)
(Blackadar 2006, §§II.10.2.3–II.10.2.4, printed p. 198). -/
theorem blackadar_full_group_representation_classes_equiv_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    ∃ e : GroupRepresentationClasses G ≃
        AlgebraRepresentationClasses (FullGroupCStarAlgebra G),
      ∀ π : StronglyContinuousUnitaryRepresentation G,
        e (Quotient.mk _ π) = Quotient.mk _ (integratedHilbertRepresentation G π) := by
  have hiff (π σ : StronglyContinuousUnitaryRepresentation G) :
      GroupRepresentationUnitaryEquivalent G π σ ↔
        (integratedHilbertRepresentation G π).UnitaryEquivalent
          (integratedHilbertRepresentation G σ) :=
    exists_congr fun U ↦ integratedForm_intertwines_iff G π σ
      (U : π.H ≃L[ℂ] σ.H).toContinuousLinearMap
  let e : GroupRepresentationClasses G → AlgebraRepresentationClasses (FullGroupCStarAlgebra G) :=
    Quotient.map (integratedHilbertRepresentation G) fun π σ h ↦ (hiff π σ).mp h
  refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · rintro ⟨π⟩ ⟨σ⟩ h
    exact Quotient.sound ((hiff π σ).mpr (Quotient.exact h))
  · rintro ⟨π⟩
    obtain ⟨ρ, hρ, h1⟩ := exists_group_representation G π
    refine ⟨Quotient.mk _ (unitaryOfContractive hρ), Quotient.sound ?_⟩
    refine ⟨LinearIsometryEquiv.refl ℂ π.H, fun a ξ ↦ ?_⟩
    exact congrArg (fun φ : FullGroupCStarAlgebra G →⋆ₙₐ[ℂ] (π.H →L[ℂ] π.H) ↦ φ a ξ) h1

/-- For [a locally compact Hausdorff group G with its Borel measurable structure](hyp:G),
the [integrated-form bijection on representation classes](goal) pairs unitary-equivalence
classes of strongly continuous unitary representations of G with unitary-equivalence classes
of nondegenerate representations of its full group C*-algebra. -/
noncomputable def blackadar_full_group_representation_classes_equiv :
    GroupRepresentationClasses G ≃
      AlgebraRepresentationClasses (FullGroupCStarAlgebra G) :=
  Classical.choose (blackadar_full_group_representation_classes_equiv_exists G)

/-- For a locally compact Hausdorff group G with its Borel measurable structure and
[a strongly continuous unitary representation π of G](hyp:π), [the representation-class
bijection sends the class of π to the class of its integrated Hilbert-space
representation](goal). -/
theorem blackadar_full_group_representation_classes_equiv_spec
    (π : StronglyContinuousUnitaryRepresentation G) :
    blackadar_full_group_representation_classes_equiv G (Quotient.mk _ π) =
      Quotient.mk _ (integratedHilbertRepresentation G π) :=
  Classical.choose_spec (blackadar_full_group_representation_classes_equiv_exists G) π

end Papers.PedersenFellMooreRanks
