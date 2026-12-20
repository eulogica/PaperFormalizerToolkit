module

public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCongruence
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- The faithful rational representation used for exactness of the discrete group. -/
def sl3Integer_rationalLinearEmbedding :
    SL3Integer →* Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.SpecialLinearGroup.mapGL ℚ

theorem sl3Integer_rationalLinearEmbedding_injective :
    Function.Injective sl3Integer_rationalLinearEmbedding :=
  Matrix.SpecialLinearGroup.mapGL_injective (S := ℚ)

end Papers.DixmierSpectra260926319v2.Certificate
