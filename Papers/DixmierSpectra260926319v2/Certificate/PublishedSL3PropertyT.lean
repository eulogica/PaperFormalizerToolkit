module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedPropertyT
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The discrete Property (T) input for SL₃(ℤ)

The compact-translation example uses this specialization of the published
Kazhdan theorem. The ambient topology on the acting group is discrete.
-/

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Bekka, de la Harpe and Valette, *Kazhdan's Property (T)* (2008),
Example 1.7.4(i), p. 68, specialized to SL₃(ℤ). Theorems 1.4.15 and 1.7.1
are the local-field and lattice results used in the cited example. -/
axiom bhv2008_example_1_7_4_i_SL3Z :
    DiscretePropertyT.{0, u} (Matrix.SpecialLinearGroup (Fin 3) ℤ)

end Papers.DixmierSpectra260926319v2.Certificate
