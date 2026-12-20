module
public import Papers.PedersenFellMooreRanks.Helpers.DualTopology
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Canonical primitive-kernel topology
These proofs use the actual ideal-kernel carrier and the existing generated/coinduced
topologies. They do not assume any primitive-spectrum compactness or Baire theorem.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- [The underlying set of the primitive ideal assigned to a representation class is exactly
the kernel of that class](goal). -/
theorem kernel_carrier (t : AlgebraDual.{u, u} A) :
    ((primitiveKernel A t).1.ideal : Set A) = algebraKernel t :=
  Classical.choose_spec (primitiveIdeal_exists A t)

/-- If [two closed star ideals have the same underlying set](hyp:h), then
[they are equal as closed star ideals](goal). -/
theorem closedStarIdeal_ext {I J : ClosedStarIdeal A}
    (h : (I.ideal : Set A) = (J.ideal : Set A)) : I = J := by
  have hi : I.ideal = J.ideal := SetLike.coe_injective h
  cases I
  cases J
  cases hi
  rfl

/-- [Every primitive ideal is the kernel of some irreducible representation class](goal). -/
theorem kernel_surjective : Function.Surjective (primitiveKernel A) := by
  intro J
  obtain ⟨π, hπ⟩ := J.2
  refine ⟨Quotient.mk _ π, ?_⟩
  apply Subtype.ext
  apply closedStarIdeal_ext A
  exact (kernel_carrier A _).trans hπ

-- keep: Preserve primitive_t0 as a public construction or compatibility law of the actual PrimitiveKernelTopology background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- [Any two distinct primitive ideals can be distinguished by an open set in the primitive
spectrum](goal). -/
theorem primitive_t0 : T0Space (PrimitiveSpectrum A) := by
  constructor
  intro I J h
  apply Subtype.ext
  apply closedStarIdeal_ext A
  ext a
  have ho : IsOpen {K : PrimitiveSpectrum A | a ∉ (K.1.ideal : Set A)} := by
    change IsOpen ((primitiveKernel A) ⁻¹'
      {K : PrimitiveSpectrum A | a ∉ (K.1.ideal : Set A)})
    have he : (primitiveKernel A) ⁻¹'
        {K : PrimitiveSpectrum A | a ∉ (K.1.ideal : Set A)} = kernelOpen (A := A) a := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, kernel_carrier, kernelOpen]
    rw [he]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  exact not_iff_not.mp (inseparable_iff_forall_isOpen.mp h _ ho)

/-- If [two irreducible representation classes have equal kernels](hyp:h), then
[every open set in the algebra dual contains either both classes or neither](goal). -/
theorem inseparable_of_kernel_eq {s t : AlgebraDual.{u, u} A}
    (h : algebraKernel s = algebraKernel t) : Inseparable s t := by
  apply inseparable_iff_forall_isOpen.mpr
  intro U hU
  change TopologicalSpace.GenerateOpen (Set.range (kernelOpen (A := A))) U at hU
  induction hU with
  | basic U hU =>
    obtain ⟨a, rfl⟩ := hU
    change (a ∉ algebraKernel s) ↔ (a ∉ algebraKernel t)
    rw [h]
  | univ => simp
  | inter U V _ _ hU hV => exact and_congr hU hV
  | sUnion S _ hS =>
    simp only [Set.mem_sUnion]
    exact exists_congr fun U => and_congr_right fun hU => hS U hU

/-- When the algebra dual distinguishes distinct points by open sets,
[representation classes with the same primitive kernel are equal](goal). -/
theorem kernel_injective_of_t0 [T0Space (AlgebraDual.{u, u} A)] :
    Function.Injective (primitiveKernel A) := by
  intro s t h
  apply Inseparable.eq
  apply inseparable_of_kernel_eq A
  rw [← kernel_carrier A s, ← kernel_carrier A t, h]

/-- For [a nonunital complex C-star algebra](hyp:A) whose algebra dual distinguishes distinct
points by open sets, the [kernel homeomorphism](goal) identifies its algebra dual with its
primitive spectrum by sending each representation class to its kernel. -/
noncomputable def kernelHomeomorph_of_t0 [T0Space (AlgebraDual.{u, u} A)] :
    AlgebraDual.{u, u} A ≃ₜ PrimitiveSpectrum A := by
  let e := Equiv.ofBijective (primitiveKernel A)
    ⟨kernel_injective_of_t0 A, kernel_surjective A⟩
  have hc : Topology.IsCoinducing (primitiveKernel A) := ⟨rfl⟩
  exact e.toHomeomorphOfContinuousOpen hc.continuous
    (hc.isOpenMap_of_injective (kernel_injective_of_t0 A))

end Papers.PedersenFellMooreRanks.PrimitiveSpectrumBridge

