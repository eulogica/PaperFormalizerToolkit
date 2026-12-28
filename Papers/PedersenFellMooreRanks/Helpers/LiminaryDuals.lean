module
public import Papers.PedersenFellMooreRanks.Helpers.DualTopology
public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumFellSpace

/-!
# Comparison with the representation theory of the liminary paper

The two papers use the same notion of irreducible Hilbert-space representation, packaged in two
different structures. This module translates between them, so that results proved for one paper
can be used for the other.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open Topology
open LiminaryCharacterization20261113 (Spectrum)

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [an irreducible representation](hyp:π), [the same representation in the language of the
liminary paper](goal). -/
def IrreducibleHilbertRepresentation.toLiminary (π : IrreducibleHilbertRepresentation.{u, v} A) :
    LiminaryCharacterization20261113.Helpers.HilbertRepresentation.{u, v} A where
  H := π.1.H
  ρ := π.1.ρ
  nontrivial := π.2.1
  nondegenerate := by
    rw [← π.1.nondegenerate]
    congr 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun a ↦ ?_)
    · rintro _ ⟨p, rfl⟩
      exact Submodule.mem_iSup_of_mem p.1 ⟨p.2, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨(a, x), rfl⟩
  irreducible := π.2.2

/-- For [an irreducible representation in the language of the liminary paper](hyp:π), [the same
representation in the language of this paper](goal). -/
def IrreducibleHilbertRepresentation.ofLiminary
    (π : LiminaryCharacterization20261113.Helpers.HilbertRepresentation.{u, v} A) :
    IrreducibleHilbertRepresentation.{u, v} A :=
  ⟨{ H := π.H
     ρ := π.ρ
     nondegenerate := by
      rw [← π.nondegenerate]
      congr 1
      refine le_antisymm (iSup_le fun a ↦ ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, rfl⟩
        exact Submodule.subset_span ⟨(a, x), rfl⟩
      · rintro _ ⟨p, rfl⟩
        exact Submodule.mem_iSup_of_mem p.1 ⟨p.2, rfl⟩ },
    π.nontrivial, π.irreducible⟩

/-- [Translating a representation to the liminary paper and back changes nothing](goal). -/
lemma IrreducibleHilbertRepresentation.ofLiminary_toLiminary
    (π : IrreducibleHilbertRepresentation.{u, v} A) : ofLiminary π.toLiminary = π := rfl

/-- [Translating a representation from the liminary paper and back changes nothing](goal). -/
lemma IrreducibleHilbertRepresentation.toLiminary_ofLiminary
    (π : LiminaryCharacterization20261113.Helpers.HilbertRepresentation.{u, v} A) :
    (ofLiminary π).toLiminary = π := rfl

variable (A) in
/-- For [a C*-algebra](hyp:A), [the bijection between its unitary dual in this paper and its
unitary dual in the liminary paper](goal). -/
def dualToLiminary :
    AlgebraDual.{u, v} A ≃ LiminaryCharacterization20261113.Helpers.AlgebraDual.{u, v} A where
  toFun := Quotient.map IrreducibleHilbertRepresentation.toLiminary fun _ _ h ↦ h
  invFun := Quotient.map
    (sa := LiminaryCharacterization20261113.Helpers.irreducibleRepresentationSetoid)
    IrreducibleHilbertRepresentation.ofLiminary fun _ _ h ↦ h
  left_inv t := by
    induction t using Quotient.inductionOn
    rfl
  right_inv t := by
    induction t using Quotient.inductionOn
    rfl

/-- [The two papers assign the same kernel to a point of the dual](goal). -/
lemma algebraKernel_dualToLiminary (t : AlgebraDual.{u, v} A) :
    LiminaryCharacterization20261113.Helpers.algebraKernel (dualToLiminary A t) =
      algebraKernel t := by
  induction t using Quotient.inductionOn
  rfl

variable (A) in
/-- For [a C*-algebra](hyp:A), [the unitary duals of the two papers are homeomorphic](goal), each
class of representations being sent to itself. -/
def dualHomeomorphLiminary :
    AlgebraDual.{u, v} A ≃ₜ LiminaryCharacterization20261113.Helpers.AlgebraDual.{u, v} A :=
  (dualToLiminary A).toHomeomorphOfIsInducing (by
    refine ⟨?_⟩
    change TopologicalSpace.generateFrom _ = TopologicalSpace.induced _
      (TopologicalSpace.induced _ (TopologicalSpace.generateFrom _))
    rw [induced_compose, induced_generateFrom_eq]
    congr 1
    ext V
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨_, ⟨a, rfl⟩, ?_⟩
      ext t
      change a ∉ LiminaryCharacterization20261113.Helpers.algebraKernel (dualToLiminary A t) ↔ _
      rw [algebraKernel_dualToLiminary]
      rfl
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      ext t
      change _ ↔ a ∉ LiminaryCharacterization20261113.Helpers.algebraKernel (dualToLiminary A t)
      rw [algebraKernel_dualToLiminary]
      rfl)

end Papers.PedersenFellMooreRanks
