module
public import Papers.PedersenFellMooreRanks.Helpers.HaarUniversalCStarCompletion

/-!
# Full group C*-algebra and integrated representations

The universal-seminorm quotient and C*-completion are constructed in Lean from the actual
Haar L1 carrier. The remaining integrated-form and representation-correspondence source leaves
retain their explicit locally compact Hausdorff settings.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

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

/-- Blackadar (2006), §II.10.2.4, printed p. 198 / published scan PDF p. 213 gives nondegeneracy
of the integrated representation of C*(G). This is
separate from the existence of its star-algebra homomorphism and supplies the nondegeneracy field
required by the paper's HilbertRepresentation API. -/
axiom blackadar_integrated_form_nondegenerate
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (π : StronglyContinuousUnitaryRepresentation G) :
    (⨆ a : FullGroupCStarAlgebra G,
      LinearMap.range (integratedForm G π a).toLinearMap).topologicalClosure = ⊤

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

/-- Blackadar (2006), §§II.10.2.3–II.10.2.4, printed p. 198 / published scan PDF p. 213: the
integrated-form correspondence gives a one-to-one
correspondence between strongly continuous unitary representations of G and nondegenerate
representations of C*(G), modulo unitary equivalence. The equivalence is required to send the
class of each group representation to the class of its integrated Hilbert representation. -/
axiom blackadar_full_group_representation_classes_equiv_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
  ∃ e : GroupRepresentationClasses G ≃
      AlgebraRepresentationClasses (FullGroupCStarAlgebra G),
    ∀ π : StronglyContinuousUnitaryRepresentation G,
      e (Quotient.mk _ π) = Quotient.mk _ (integratedHilbertRepresentation G π)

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
