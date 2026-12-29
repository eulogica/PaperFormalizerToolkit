module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedPropertyT
public import Toolkit.Foundations.Operator.PropertyT.SL3

/-!
# Property (T) for SL₃(ℤ)

The compact-translation example uses property (T) of the discrete group SL₃(ℤ), a theorem of
Kazhdan; the paper cites Bekka, de la Harpe and Valette, *Kazhdan's Property (T)* (2008). It is
proved in `Toolkit.Foundations.Operator.PropertyT.SL3` by a sum of squares in the group ring. -/

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- Bekka, de la Harpe and Valette, *Kazhdan's Property (T)* (2008), Example 1.7.4(i), p. 68,
specialized to SL₃(ℤ). -/
theorem bhv2008_example_1_7_4_i_SL3Z :
    DiscretePropertyT.{0, u} (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  ⟨Toolkit.Foundations.Operator.PropertyT.sl3Generators, 1 / 3000, by norm_num,
    fun _ _ _ _ π ⟨_, hξ, hξS⟩ ↦
      Toolkit.Foundations.Operator.PropertyT.sl3_exists_invariant π hξ fun s hs ↦ (hξS s hs).le⟩

end Papers.DixmierSpectra260926319v2.Certificate
