module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitalStatePositivity

/-!
# Positive Hahn-Banach extension from a subspace containing the identity

Ordinary complex Hahn-Banach preserves the norm and the value at the identity.
The unital positivity criterion turns that extension into a quasi-state. The subspace
does not need to be closed or an algebra. Nonunital extension and quotient norm
attainment remain separate construction steps.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a unital complex C*-algebra](hyp:B,hB), let [a complex linear subspace contain
the identity](hyp:S,hS). A [continuous linear functional on that subspace](hyp:f)
[of norm at most one](hyp:hnorm) [taking value one at the identity](hyp:hone)
[extends to a quasi-state on the whole algebra with the same norm](goal). -/
theorem exists_quasiState_extension_of_apply_one_eq_one {B : Type u}
    [hB : CStarAlgebra B] (S : Submodule ℂ B) (hS : (1 : B) ∈ S)
    (f : S →L[ℂ] ℂ) (hnorm : ‖f‖ ≤ 1) (hone : f ⟨1, hS⟩ = 1) :
    ∃ g : WeakDual ℂ B, g ∈ quasiStateSpace B ∧
      (∀ x : S, g x = f x) ∧ ‖g.toStrongDual‖ = ‖f‖ := by
  obtain ⟨g, hg, hgnorm⟩ := exists_extension_norm_eq S f
  refine ⟨g, quasiState_mem_of_norm_le_one_apply_one_eq_one g ?_ ?_, hg, hgnorm⟩
  · exact hgnorm.trans_le hnorm
  · exact (hg ⟨1, hS⟩).trans hone

end Toolkit.Tricks.Analysis.Normed
