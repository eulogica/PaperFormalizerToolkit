module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicIntertwiner
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.RankOneTransfer

/-!
# Unitary equivalence and Type I algebras

The dual is a genuine quotient by unitary intertwiners, not by equality of kernels.
The Type I condition is expressed in its standard postliminary form: the image of each
irreducible representation contains all compact operators. The nontrivial theorem that
equal primitive kernels imply unitary equivalence is kept separate from this definition.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- Two [irreducible representations of a complex C*-algebra](hyp:A,hA,π,ρ) are
[unitarily equivalent](goal) if a surjective complex linear isometry intertwines all
their represented operators. -/
def UnitaryEquivalent (π ρ : IrreducibleRepresentation A) : Prop :=
  ∃ U : π.val.H ≃ₗᵢ[ℂ] ρ.val.H,
    ∀ (a : A) (v : π.val.H), U (π.val.hom a v) = ρ.val.hom a (U v)

/-- For [irreducible representations of a complex C*-algebra](hyp:A,hA),
[unitary equivalence is reflexive, symmetric, and transitive](goal). -/
theorem unitaryEquivalent_equivalence :
    Equivalence (UnitaryEquivalent (A := A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π
    exact ⟨LinearIsometryEquiv.refl ℂ π.val.H, fun _ _ ↦ rfl⟩
  · intro π ρ h
    obtain ⟨U, hU⟩ := h
    refine ⟨U.symm, ?_⟩
    intro a v
    apply U.injective
    simpa using (hU a (U.symm v)).symm
  · intro π ρ σ hπρ hρσ
    obtain ⟨U, hU⟩ := hπρ
    obtain ⟨V, hV⟩ := hρσ
    refine ⟨U.trans V, ?_⟩
    intro a v
    change V (U (π.val.hom a v)) = σ.val.hom a (V (U v))
    rw [hU, hV]

/-- For a [complex C*-algebra](hyp:A,hA), [unitary equivalence of irreducible
representations defines an equivalence relation for forming a quotient](goal). -/
def unitaryEquivalenceSetoid (A : Type u) [hA : NonUnitalCStarAlgebra A] :
    Setoid (IrreducibleRepresentation A) where
  r := UnitaryEquivalent
  iseqv := unitaryEquivalent_equivalence

/-- The [unitary dual](goal) of a [complex C*-algebra](hyp:A,hA) is the set of unitary
equivalence classes of its irreducible representations. -/
def UnitaryDual (A : Type u) [hA : NonUnitalCStarAlgebra A] :=
  Quotient (unitaryEquivalenceSetoid A)

/-- Two [irreducible representations of a complex C*-algebra](hyp:A,hA,π,ρ)
[that are unitarily equivalent](hyp:h) [have equal kernels](goal). -/
theorem UnitaryEquivalent.kernel_eq {π ρ : IrreducibleRepresentation A}
    (h : UnitaryEquivalent π ρ) : π.val.kernel = ρ.val.kernel := by
  obtain ⟨U, hU⟩ := h
  ext a
  rw [HilbertRepresentation.mem_kernel_iff, HilbertRepresentation.mem_kernel_iff]
  constructor
  · intro ha
    ext w
    obtain ⟨v, rfl⟩ := U.surjective w
    simpa [ha] using (hU a v).symm
  · intro ha
    ext v
    apply U.injective
    simpa [ha] using hU a v

/-- A [complex C*-algebra](hyp:A,hA) [is Type I](goal) when every irreducible
representation has an image containing all compact operators on its Hilbert space.

This is the standard postliminary characterization of Type I C*-algebras; it does not
assume injectivity of the primitive-kernel map or any topological conclusion.
-/
def IsTypeI (A : Type u) [hA : NonUnitalCStarAlgebra A] : Prop :=
  ∀ (π : IrreducibleRepresentation A) (T : π.val.H →L[ℂ] π.val.H),
    IsCompactOperator T → ∃ a : A, π.val.hom a = T

/-- In a [Type I complex C*-algebra](hyp:A,hA,hTypeI),
[two irreducible representations](hyp:π,ρ) [with the same kernel](hyp:hker)
[are unitarily equivalent](goal).

Choose a unit vector in the first representation and lift its rank-one projection
using compact containment. RankOneTransfer constructs a unit vector with the same
vector functional in the second representation. CyclicIntertwiner then extends the
orbit isometry to the full Hilbert spaces. Both elementary steps remain isolated.
-/
theorem unitaryEquivalent_of_kernel_eq (hTypeI : IsTypeI A)
    (π ρ : IrreducibleRepresentation A) (hker : π.val.kernel = ρ.val.kernel) :
    UnitaryEquivalent π ρ := by
  classical
  obtain ⟨a, ha⟩ := π.property.1
  have hex : ∃ z : π.val.H, π.val.hom a z ≠ 0 := by
    by_contra! hn
    apply ha
    ext z
    exact hn z
  obtain ⟨z, hz⟩ := hex
  let v : π.val.H := (‖π.val.hom a z‖⁻¹ : ℂ) • π.val.hom a z
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hz
  have hcompact : IsCompactOperator (InnerProductSpace.rankOne ℂ v v) := by
    rw [InnerProductSpace.rankOne_def']
    exact ((isCompactOperator_id (E := ℂ)).continuous_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v).continuous).comp_clm (innerSL ℂ v)
  obtain ⟨e, he⟩ := hTypeI π (InnerProductSpace.rankOne ℂ v v) hcompact
  obtain ⟨w, hw, hinner⟩ :=
    π.val.exists_unitVector_vectorFunctional_eq_of_rankOne ρ.val hker v hv e he
  exact π.exists_unitaryIntertwiner_of_vectorFunctional_eq ρ v w
    (fun h ↦ by simp [h] at hv) (fun h ↦ by simp [h] at hw) hinner

end Toolkit.Tricks.Analysis.Normed
