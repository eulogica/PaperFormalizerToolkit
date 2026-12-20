module

public import Papers.LiminaryCharacterization20261113.Helpers.Representations

/-!
# Audit for the Hilbert-representation spectrum

Check the persistent representation, unitary-dual, kernel, and topology API used by the
formalization plan, together with the kernel axiom dependencies.
-/

open Papers.LiminaryCharacterization20261113.Helpers

#check HilbertRepresentation
#check HilbertRepresentation.UnitaryEquivalent
#check irreducibleRepresentationSetoid
#check AlgebraDual
#check HilbertRepresentationSpectrum
#check HilbertRepresentation.kernelIdeal
#check HilbertRepresentation.coe_kernelIdeal
#check HilbertRepresentation.kernel_isClosed
#check HilbertRepresentation.kernelSubmodule
#check HilbertRepresentation.mem_kernelSubmodule_iff
#check algebraKernel
#check algebraKernel_isClosed
#check algebraKernel_isTwoSidedIdeal
#check algebraKernel_star_mem
#check PrimitiveSpectrum
#check primitiveKernelOpen
#check primitiveSpectrum_isClosed
#check primitiveSpectrum_isTwoSidedIdeal
#check primitiveSpectrum_star_mem
#check primitiveKernelMap
#check kernelOpen
#check primitiveKernelMap_surjective
#check primitiveKernelMap_isInducing
#check primitiveKernelMap_isQuotientMap
#check primitiveKernelMap_isHomeomorph_of_injective

#print axioms HilbertRepresentation.kernel_eq_of_unitaryEquivalent
#print axioms HilbertRepresentation.kernel_isClosed
#print axioms HilbertRepresentation.kernelSubmodule
#print axioms irreducibleRepresentationSetoid
#print axioms algebraKernel
#print axioms algebraKernel_isClosed
#print axioms algebraKernel_isTwoSidedIdeal
#print axioms algebraKernel_star_mem
#print axioms primitiveSpectrum_isClosed
#print axioms primitiveSpectrum_isTwoSidedIdeal
#print axioms primitiveSpectrum_star_mem
#print axioms primitiveKernelMap_surjective
#print axioms primitiveKernelMap_isInducing
#print axioms primitiveKernelMap_isQuotientMap
#print axioms primitiveKernelMap_isHomeomorph_of_injective
