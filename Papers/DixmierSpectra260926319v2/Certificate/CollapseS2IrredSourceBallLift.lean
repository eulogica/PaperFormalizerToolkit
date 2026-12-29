module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace
public import Toolkit.Foundations.Operator.StarHomLift

/-!
# Lifting contractions along a representation

arXiv:2609.26319v2, §2.2. A contraction in the range of a representation of a C*-algebra on a fixed
Hilbert space is the image of a contraction of the algebra. The toolkit proves this for every
\*-homomorphism between C*-algebras by the functional calculus, without the quotient by the kernel
(compare G. J. Murphy, *C\*-Algebras and Operator Theory* (1990), §3.1, Theorems 3.1.4 and 3.1.5).
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2FixedDimensionRepresentationSpace

universe u v

/-- A contraction in the range of a representation is the image of a contraction. -/
theorem representationRange_sourceBall
    {D : Type u} {H : Type v} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) (b : π.range) (hb : ‖(b : H →L[ℂ] H)‖ ≤ 1) :
    ∃ a : D, ‖a‖ ≤ 1 ∧ π a = b := by
  obtain ⟨b, x, rfl⟩ := b
  obtain ⟨a, ha, han⟩ :=
    Toolkit.Foundations.Operator.exists_apply_eq_norm_eq π.toNonUnitalStarAlgHom x
  exact ⟨a, han.le.trans hb, ha⟩

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrredSourceBallLift

end
