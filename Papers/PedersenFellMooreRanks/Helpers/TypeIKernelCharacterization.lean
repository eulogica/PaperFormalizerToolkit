module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.PrimitiveKernelTopology

/-!
# The Type I characterization by irreducible kernels

This candidate isolates the exact two additional published inputs. Registration and normal
source review are pending; no live Toolkit file or source registry is changed by this file.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- Blackadar, Operator Algebras (2006), IV.1.3.6 and IV.1.5.7(v), gives uniqueness from
the Type I property without separability, and the converse for separable algebras.
The exact source and bounded repository search are recorded in this candidate's evidence. -/
-- @source-axiom: lem:blackadar-type-i-kernel-characterization
axiom blackadar_typeI_kernel_characterization_source
    (A : Type u) [NonUnitalCStarAlgebra A] :
    (IsTypeIAlgebra A → Function.Injective (primitiveKernel A)) ∧
      (TopologicalSpace.SeparableSpace A →
        Function.Injective (primitiveKernel A) → IsTypeIAlgebra A)

/-- If [the C*-algebra is Type I](hyp:hA), [its irreducible representations are determined,
up to unitary equivalence, by their kernels](goal). -/
theorem typeI_primitiveKernel_injective (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : IsTypeIAlgebra A) : Function.Injective (primitiveKernel A) :=
  (blackadar_typeI_kernel_characterization_source A).1 hA

/-- For [a C*-algebra A](hyp:A) [of Type I](hyp:hA), the kernel map gives
[a homeomorphism from the space of irreducible representations up to unitary equivalence
to the primitive ideal space](goal), using [the bijection sending each representation
class to its kernel](step:1).

The domain carries the quotient topology defined in DualTopology. -/
noncomputable def typeIPrimitiveKernelHomeomorph (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : IsTypeIAlgebra A) : AlgebraDual.{u,u} A ≃ₜ PrimitiveSpectrum A := by
  let e := Equiv.ofBijective (primitiveKernel A)
    ⟨typeI_primitiveKernel_injective A hA, PrimitiveSpectrumBridge.kernel_surjective A⟩
  have hc : Topology.IsCoinducing (primitiveKernel A) := ⟨rfl⟩
  exact e.toHomeomorphOfContinuousOpen hc.continuous
    (hc.isOpenMap_of_injective (typeI_primitiveKernel_injective A hA))

-- keep: Preserve typeIPrimitiveKernelHomeomorph_apply as a public construction or compatibility law of the actual TypeIKernelCharacterization background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- For [a Type I C*-algebra](hyp:hA), [the kernel homeomorphism sends each irreducible
representation class to its kernel](goal). -/
theorem typeIPrimitiveKernelHomeomorph_apply (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : IsTypeIAlgebra A) (t : AlgebraDual.{u,u} A) :
    typeIPrimitiveKernelHomeomorph A hA t = primitiveKernel A t := rfl

-- keep: Preserve typeI_iff_primitiveKernel_injective as a public construction or compatibility law of the actual TypeIKernelCharacterization background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- If [the C*-algebra is separable](hyp:hA), [it is Type I if and only if its irreducible
representations are determined, up to unitary equivalence, by their kernels](goal). -/
theorem typeI_iff_primitiveKernel_injective (A : Type u) [NonUnitalCStarAlgebra A]
    (hA : TopologicalSpace.SeparableSpace A) :
    IsTypeIAlgebra A ↔ Function.Injective (primitiveKernel A) :=
  ⟨typeI_primitiveKernel_injective A,
    (blackadar_typeI_kernel_characterization_source A).2 hA⟩

/-- [The kernel characterization assertion](goal) says that for every C*-algebra,
[(1) the Type I property makes the map from irreducible representation classes to kernels
injective](step:1), and [(2) for a separable algebra, injectivity of this map implies
the Type I property](step:2). -/
-- @node: lem:blackadar-type-i-kernel-characterization
def typeIKernelCharacterizationStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    (IsTypeIAlgebra A → Function.Injective (primitiveKernel A)) ∧
      (TopologicalSpace.SeparableSpace A →
        Function.Injective (primitiveKernel A) → IsTypeIAlgebra A)

-- keep: Preserve typeIKernelCharacterization_holds as the proved inhabitant of the retained pinned-reading API in TypeIKernelCharacterization; the whole-paper certificate includes these proof endpoints independently of calls from its main numerical theorems.
/-- [For every C*-algebra, the Type I property makes the irreducible kernel map injective;
for a separable C*-algebra, injectivity also implies the Type I property](goal). -/
theorem typeIKernelCharacterization_holds : typeIKernelCharacterizationStatement.{u} := by
  intro A _
  exact blackadar_typeI_kernel_characterization_source A

end Papers.PedersenFellMooreRanks
