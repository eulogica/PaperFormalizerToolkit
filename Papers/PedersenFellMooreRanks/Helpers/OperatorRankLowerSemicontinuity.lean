module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Tactic

/-! # Lower semicontinuity of finite operator range dimension

Select preimages of a basis of the limit range. Linear independence persists under
operator-norm convergence, giving the eventual rank bound. Only the codomain needs
to be finite dimensional; zero rank and arbitrary filters are included.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks

open Filter
open scoped Topology

/-- If [a family of continuous complex-linear operators converges in operator norm
to a limit operator along a filter](hyp:hST), then [eventually along that filter the
dimension of each operator's range is at least the dimension of the limit operator's
range](goal), provided the common target space is finite dimensional. -/
lemma eventually_finrank_range_ge_of_tendsto
    {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (l : Filter J) (S : J → E →L[ℂ] F) (T : E →L[ℂ] F)
    (hST : Tendsto S l (𝓝 T)) :
    ∀ᶠ j in l, Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.range (S j).toLinearMap) := by
  classical
  let R := LinearMap.range T.toLinearMap
  let b := Module.finBasis ℂ R
  let v : Fin (Module.finrank ℂ R) → E := fun i ↦ Classical.choose (b i).property
  have hv (i) : T (v i) = (b i : F) := Classical.choose_spec (b i).property
  have hli : LinearIndependent ℂ (fun i ↦ T (v i)) := by
    simp_rw [hv]
    exact b.linearIndependent.map' R.subtype
      (LinearMap.ker_eq_bot.mpr (fun _ _ h ↦ Subtype.ext h))
  have hfamily : Tendsto (fun j i ↦ S j (v i)) l (𝓝 (fun i ↦ T (v i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun U : E →L[ℂ] F ↦ U (v i)) := by fun_prop
    exact (hc.tendsto T).comp hST
  filter_upwards [hfamily.eventually hli.eventually] with j hj
  let Rj := LinearMap.range (S j).toLinearMap
  let w : Fin (Module.finrank ℂ R) → Rj := fun i ↦ ⟨S j (v i), ⟨v i, rfl⟩⟩
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp Rj.subtype
    exact hj
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

end Papers.PedersenFellMooreRanks


