module
public import Papers.PedersenFellMooreRanks.Helpers.AlgebraWeights
public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces

/-!
# The primitive-spectrum Fell-space proposition

This carrier keeps the arbitrary separable primitive-spectrum clause separate from the Type I
unitary-dual identification. It does not introduce a source axiom or alter legacy source inputs.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- The [primitive-spectrum assertion](goal) says that, for every separable complex
C*-algebra, [the primitive spectrum is a Fell space](step:1), and [if the algebra is Type I,
the representation-kernel map is a homeomorphism from its unitary dual onto its primitive spectrum
and its unitary dual is also a Fell space](step:2).

M. Lupini (2025), A new characterization of (pre)liminary C*-algebras,
arXiv:2509.20980v1, §3.4 opening paragraph and Proposition 2.5(3)–(4);
handle cite:lupini-2025-primitive-dual-fell-space.
The hereditary-Baire clause additionally uses Blackadar (2006), II.6.5.4 (p.112),
II.6.5.6–7 (p.113), II.6.5.13–14 (p.115), and IV.1.3.6 (p.328),
DOI 10.1007/3-540-28517-2: closed primitive subspaces are quotient primitive spectra,
and every such quotient spectrum is Baire. Lupini v1 supplies LC/SC/T0 and Type I
identification; its Fell-space definition alone does not contain hereditary Baire. -/
-- @node: lem:primitive-dual-fell-space
def primitiveDualFellSpaceStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], TopologicalSpace.SeparableSpace A →
    -- @realizes A(arbitrary separable complex C-star algebra)
    FellSpace (PrimitiveSpectrum A) ∧
      (IsTypeIAlgebra A →
        (∃ e : AlgebraDual.{u, u} A ≃ₜ PrimitiveSpectrum A,
          ∀ t, e t = primitiveKernel A t) ∧ FellSpace (AlgebraDual.{u, u} A))

end Papers.PedersenFellMooreRanks
