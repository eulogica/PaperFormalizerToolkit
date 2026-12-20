module
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Papers.PedersenFellMooreRanks.Helpers.Representations

/-!
# Haar L1 source inputs and full-group C*-algebra types

Mathlib supplies Haar measure and the L1 quotient carrier. This module records two source
inputs on that actual carrier: the Haar convolution/involution package and its bounded
integrated L1 forms. Their support is Blackadar, Operator Algebras (2006), §II.10.1.3,
printed p. 194 / published PDF p. 209, and §II.10.2.1, printed p. 197 / PDF p. 212.
The paper's original full-group citation is §§II.10.2.2–II.10.2.4, p. 198 / PDF p. 213.

The universal C*-seminorm quotient, its C*-completion, and the unique integrated-form
extension to that completion are proved in the accompanying implementation from those two
inputs. The group and algebra duals are distinct quotient types linked by an explicit
equivalence; these types assert no dual-topology or weak-containment transport.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open scoped InnerProductSpace

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- For [a locally compact group](hyp:G), the [Haar L1 space](goal) consists of complex
integrable functions, identifying functions that agree almost everywhere for Haar measure. -/
noncomputable abbrev HaarL1 :=
  MeasureTheory.Lp ℂ 1 (MeasureTheory.Measure.haar (G := G))

/-- A measurable representative of an element of the Haar L1 quotient space. Formulae below
quantify over all such representatives, so they depend only on the L1 almost-everywhere class. -/
structure HaarL1Representative (f : HaarL1 G) where
  toFun : G → ℂ
  ae_eq : toFun =ᵐ[MeasureTheory.Measure.haar (G := G)] (fun x => f x)
  aestronglyMeasurable :
    MeasureTheory.AEStronglyMeasurable toFun (MeasureTheory.Measure.haar (G := G))

/-- A strongly continuous unitary representation of G on a complex Hilbert space.
Strong continuity means continuity of each orbit map, not operator-norm continuity. -/
structure StronglyContinuousUnitaryRepresentation where
  H : Type v
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  op : G → H →L[ℂ] H
  map_one : op 1 = 1
  map_mul : ∀ g h, op (g * h) = op g * op h
  isUnitary : ∀ g, star (op g) * op g = 1 ∧ op g * star (op g) = 1
  stronglyContinuous : ∀ ξ : H, Continuous (fun g => op g ξ)

attribute [instance] StronglyContinuousUnitaryRepresentation.instNormedAddCommGroup
  StronglyContinuousUnitaryRepresentation.instInnerProductSpace
  StronglyContinuousUnitaryRepresentation.instCompleteSpace

/-- For [a group](hyp:G) and [two strongly continuous unitary representations](hyp:π,σ),
[unitary equivalence](goal) means that a linear bijection preserving lengths between their
Hilbert spaces intertwines their actions at every group element. -/
def GroupRepresentationUnitaryEquivalent
    (π σ : StronglyContinuousUnitaryRepresentation G) : Prop :=
  ∃ U : π.H ≃ₗᵢ[ℂ] σ.H, ∀ g x, U (π.op g x) = σ.op g (U x)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- [Every strongly continuous unitary representation is unitarily equivalent to itself](goal). -/
theorem groupRepresentationUnitaryEquivalent_refl
    (π : StronglyContinuousUnitaryRepresentation G) :
    GroupRepresentationUnitaryEquivalent G π π := by
  exact ⟨LinearIsometryEquiv.refl ℂ π.H, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- If [one group representation is unitarily equivalent to another](hyp:h), then
[the second is unitarily equivalent to the first](goal). -/
theorem groupRepresentationUnitaryEquivalent_symm
    {π σ : StronglyContinuousUnitaryRepresentation G}
    (h : GroupRepresentationUnitaryEquivalent G π σ) :
    GroupRepresentationUnitaryEquivalent G σ π := by
  rcases h with ⟨U, hU⟩
  refine ⟨U.symm, ?_⟩
  intro g y
  apply U.injective
  have hh : U (π.op g (U.symm y)) = σ.op g y := by
    simpa using hU g (U.symm y)
  calc
    U (U.symm (σ.op g y)) = σ.op g y := by simp
    _ = U (π.op g (U.symm y)) := hh.symm

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- If [the first representation is unitarily equivalent to the second](hyp:h₁) and
[the second is unitarily equivalent to the third](hyp:h₂), then [the first is unitarily
equivalent to the third](goal). -/
theorem groupRepresentationUnitaryEquivalent_trans
    {π σ τ : StronglyContinuousUnitaryRepresentation G}
    (h₁ : GroupRepresentationUnitaryEquivalent G π σ)
    (h₂ : GroupRepresentationUnitaryEquivalent G σ τ) :
    GroupRepresentationUnitaryEquivalent G π τ := by
  rcases h₁ with ⟨U, hU⟩
  rcases h₂ with ⟨V, hV⟩
  refine ⟨U.trans V, ?_⟩
  intro g x
  calc
    (U.trans V) (π.op g x) = V (U (π.op g x)) := rfl
    _ = V (σ.op g (U x)) := congrArg V (hU g x)
    _ = τ.op g (V (U x)) := hV g (U x)
    _ = τ.op g ((U.trans V) x) := rfl

/-- For [a group](hyp:G) and [a strongly continuous unitary representation](hyp:π),
[irreducibility](goal) means that [the Hilbert space is nonzero](step:1) and
[every closed complex linear subspace preserved by all group actions is either zero or
the entire space](step:2). -/
def StronglyContinuousUnitaryRepresentation.IsIrreducible
    (π : StronglyContinuousUnitaryRepresentation G) : Prop :=
  Nontrivial π.H ∧
    ∀ V : Submodule ℂ π.H, IsClosed (V : Set π.H) →
      (∀ g x, x ∈ V → π.op g x ∈ V) → V = ⊥ ∨ V = ⊤

/-- For [a group](hyp:G), the [collection of irreducible strongly continuous unitary
representations](goal) consists of representations on nonzero Hilbert spaces with no
proper nonzero closed invariant complex subspace. -/
def IrreducibleGroupRepresentation :=
  {π : StronglyContinuousUnitaryRepresentation G // π.IsIrreducible}

/-- For [a group](hyp:G), the [equivalence relation on its strongly continuous unitary
representations](goal) identifies two representations exactly when a unitary change of
Hilbert space intertwines their group actions. -/
def groupRepresentationSetoid : Setoid (StronglyContinuousUnitaryRepresentation G) where
  r := GroupRepresentationUnitaryEquivalent G
  iseqv := ⟨groupRepresentationUnitaryEquivalent_refl G,
    fun {_π _σ} h => groupRepresentationUnitaryEquivalent_symm G h,
    fun {_π _σ _τ} h₁ h₂ => groupRepresentationUnitaryEquivalent_trans G h₁ h₂⟩

/-- For [a group](hyp:G), the [equivalence relation on its irreducible strongly continuous
unitary representations](goal) identifies representations whose actions are intertwined
by a unitary change of Hilbert space. -/
def irreducibleGroupRepresentationSetoid :
    Setoid (IrreducibleGroupRepresentation G) where
  r π σ := GroupRepresentationUnitaryEquivalent G π.1 σ.1
  iseqv := ⟨
    fun π => groupRepresentationUnitaryEquivalent_refl G π.1,
    fun {_π _σ} h => groupRepresentationUnitaryEquivalent_symm G h,
    fun {_π _σ _τ} h₁ h₂ => groupRepresentationUnitaryEquivalent_trans G h₁ h₂⟩

/-- For [a group](hyp:G), the [unitary dual](goal) is the collection of its irreducible
strongly continuous unitary representations, identifying unitarily equivalent ones. -/
abbrev GroupDual := Quotient (irreducibleGroupRepresentationSetoid G)

/-- For [a group](hyp:G), the [collection of unitary representation classes](goal)
consists of all its strongly continuous unitary representations, identifying unitarily
equivalent ones. -/
abbrev GroupRepresentationClasses :=
  Quotient (groupRepresentationSetoid G)

/-- The Banach *-algebra structure on Haar L1(G), with convolution and the modularly corrected
involution. Its carrier is the concrete Mathlib Haar L1 space. -/
structure HaarL1GroupAlgebraData where
  convolution : HaarL1 G → HaarL1 G → HaarL1 G
  involution : HaarL1 G → HaarL1 G
  convolution_formula : ∀ f g (hf : HaarL1Representative G f) (hg : HaarL1Representative G g),
    ∀ᵐ x ∂ MeasureTheory.Measure.haar (G := G),
      convolution f g x = ∫ y, hf.toFun y * hg.toFun (y⁻¹ * x)
        ∂ MeasureTheory.Measure.haar (G := G)
  involution_formula : ∀ f (hf : HaarL1Representative G f),
    ∀ᵐ x ∂ MeasureTheory.Measure.haar (G := G),
      involution f x =
        ((MeasureTheory.Measure.modularCharacter (G := G) x : NNReal) : ℂ) * star (hf.toFun x⁻¹)
  convolution_assoc : ∀ f g h,
    convolution (convolution f g) h = convolution f (convolution g h)
  involution_involution : ∀ f, involution (involution f) = f
  involution_convolution : ∀ f g,
    involution (convolution f g) = convolution (involution g) (involution f)
  convolution_add_left : ∀ f g h,
    convolution (f + g) h = convolution f h + convolution g h
  convolution_add_right : ∀ f g h,
    convolution f (g + h) = convolution f g + convolution f h
  convolution_smul_left : ∀ (c : ℂ) f g,
    convolution (c • f) g = c • convolution f g
  convolution_smul_right : ∀ (c : ℂ) f g,
    convolution f (c • g) = c • convolution f g
  involution_add : ∀ f g, involution (f + g) = involution f + involution g
  involution_smul : ∀ (c : ℂ) f, involution (c • f) = star c • involution f
  convolution_norm_le : ∀ f g,
    ‖convolution f g‖ ≤ ‖f‖ * ‖g‖
  involution_norm_eq : ∀ f, ‖involution f‖ = ‖f‖

/-- Blackadar (2006), §II.10.1.3, printed p. 194 / published PDF p. 209,
specifies Haar convolution and involution on L1(G). These are the operations used by the
full group C*-construction cited by the paper in §§II.10.2.2–II.10.2.4, printed p. 198 /
PDF p. 213. The exact formulas are fields of the returned package, so the operations
cannot be chosen independently of Haar convolution. -/
axiom blackadar_haarL1_group_algebra_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
  Nonempty (HaarL1GroupAlgebraData G)

/-- For [a locally compact group](hyp:G), the [chosen Haar L1 group algebra package](goal)
provides convolution, the modularly corrected involution, and their algebraic and norm laws
on complex Haar integrable functions. -/
noncomputable def haarL1GroupAlgebra : HaarL1GroupAlgebraData G :=
  Classical.choice (blackadar_haarL1_group_algebra_exists G)

/-- The integrated L1 form of a strongly continuous unitary representation. -/
structure IntegratedL1FormData
    (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation G) where
  toContinuousLinearMap :
    HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H)
  coefficient_formula : ∀ f (hf : HaarL1Representative G f) ξ η,
    ⟪η, toContinuousLinearMap f ξ⟫_ℂ =
      ∫ g, hf.toFun g * ⟪η, π.op g ξ⟫_ℂ ∂ MeasureTheory.Measure.haar (G := G)
  norm_le : ∀ f, ‖toContinuousLinearMap f‖₊ ≤ ‖f‖₊
  preserves_convolution : ∀ f g,
    toContinuousLinearMap (L1.convolution f g) =
      toContinuousLinearMap f * toContinuousLinearMap g
  preserves_involution : ∀ f,
    toContinuousLinearMap (L1.involution f) = star (toContinuousLinearMap f)

/-- Blackadar (2006), §II.10.2.1, printed p. 197 / published PDF p. 212:
integration of a strongly continuous unitary representation is a bounded operator-valued
map on Haar L1(G), with the displayed matrix-coefficient formula. This supplies the
integrated L1 input to the construction cited in §§II.10.2.2–II.10.2.4. -/
axiom blackadar_integrated_l1_form_exists
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation G) :
    Nonempty (IntegratedL1FormData G L1 π)

/-- For [a locally compact group](hyp:G), [a Haar convolution and involution
package](hyp:L1), and [a strongly continuous unitary representation](hyp:π), the
[integrated L1 operator map](goal) assigns to each Haar integrable function the bounded
operator obtained by integrating the representation against that function. -/
noncomputable def integratedL1FormFor (L1 : HaarL1GroupAlgebraData G)
    (π : StronglyContinuousUnitaryRepresentation G) :
    HaarL1 G →L[ℂ] (π.H →L[ℂ] π.H) :=
  (Classical.choice (blackadar_integrated_l1_form_exists G L1 π)).toContinuousLinearMap

/-- For [a locally compact group](hyp:G), [a Haar convolution and involution
package](hyp:L1), and [a complex Haar integrable function](hyp:f), the
[universal group C*-seminorm of the function](goal) is the supremum of the norms of its
integrated operators over strongly continuous unitary representations on Hilbert spaces
in the same universe as the group.

The range is bounded by the Haar L1 norm. Cyclic subrepresentations, whose dense linear
spans come from single group orbits, suffice to compute this supremum. -/
noncomputable def universalGroupCStarSeminorm (L1 : HaarL1GroupAlgebraData G)
    (f : HaarL1 G) : NNReal :=
  sSup (Set.range fun π : StronglyContinuousUnitaryRepresentation.{u, u} G ↦
    ‖integratedL1FormFor G L1 π f‖₊)

/-- A C*-completion of the algebraic quotient of L1(G) by the null space of the full
C*-seminorm. The dense map is isometric for that seminorm and preserves convolution and
involution. -/
structure FullGroupCStarCompletion (L1 : HaarL1GroupAlgebraData G) where
  Carrier : Type u
  [instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra Carrier]
  fullCStarSeminorm : HaarL1 G → NNReal
  seminorm_eq_universal : fullCStarSeminorm = universalGroupCStarSeminorm G L1
  seminorm_zero : fullCStarSeminorm 0 = 0
  seminorm_add_le : ∀ f g,
    fullCStarSeminorm (f + g) ≤ fullCStarSeminorm f + fullCStarSeminorm g
  seminorm_smul_le : ∀ (c : ℂ) f,
    fullCStarSeminorm (c • f) ≤ ‖c‖ * fullCStarSeminorm f
  seminorm_mul_le : ∀ f g,
    fullCStarSeminorm (L1.convolution f g) ≤ fullCStarSeminorm f * fullCStarSeminorm g
  seminorm_star : ∀ f, fullCStarSeminorm (L1.involution f) = fullCStarSeminorm f
  seminorm_cstar : ∀ f,
    fullCStarSeminorm (L1.convolution (L1.involution f) f) = fullCStarSeminorm f ^ 2
  nullSubmodule : Submodule ℂ (HaarL1 G)
  null_iff : ∀ f, f ∈ nullSubmodule ↔ fullCStarSeminorm f = 0
  completionMap : ((HaarL1 G) ⧸ nullSubmodule) →ₗ[ℂ] Carrier
  dense_range : Dense (Set.range completionMap)
  quotient_norm : ∀ f,
    ‖completionMap (Submodule.mkQ nullSubmodule f)‖₊ = fullCStarSeminorm f
  completion_mul : ∀ f g,
    completionMap (Submodule.mkQ nullSubmodule (L1.convolution f g)) =
      completionMap (Submodule.mkQ nullSubmodule f) *
        completionMap (Submodule.mkQ nullSubmodule g)
  completion_star : ∀ f,
    completionMap (Submodule.mkQ nullSubmodule (L1.involution f)) =
      star (completionMap (Submodule.mkQ nullSubmodule f))

attribute [instance] FullGroupCStarCompletion.instNonUnitalCStarAlgebra

/-- The L1 group algebra, its universal full C*-seminorm, its null quotient, and the completion
in that seminorm. -/
structure FullGroupCStarConstruction where
  l1 : HaarL1GroupAlgebraData G
  completion : FullGroupCStarCompletion G l1

end Papers.PedersenFellMooreRanks
