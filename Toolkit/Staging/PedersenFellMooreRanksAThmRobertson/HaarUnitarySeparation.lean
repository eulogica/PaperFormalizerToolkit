module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CyclicUnitary

/-!
# Separation by the Haar left regular representation

Left translation on Haar L² is a representation by norm preserving continuous linear maps.
For regular Haar measures its orbit maps are continuous without a countability assumption,
and every nonidentity element moves an L² vector. The latter conclusion uses compact identity
neighborhoods and indicators of finite positive measure.

The final separation assembly uses extreme coefficients and cyclic realization. Its Haar
helpers are independent of that assembly and of the structure theorem. No decomposition
into irreducible subrepresentations is assumed.
-/

@[expose] public section

universe u

open MeasureTheory
open scoped ENNReal Topology

namespace Toolkit.Tricks.Topology

variable {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
  [hG : IsTopologicalGroup G] [hMeas : MeasurableSpace G] [hBorel : BorelSpace G]

/-- For [a Borel topological group](hyp:G,hGroup,hTop,hG,hMeas,hBorel) and
[a left invariant measure](hyp:μ,hLeft), [left translation by inverse group elements](goal)
defines a representation on its complex L² space.

No continuity in the group parameter is asserted by the type `ContRepresentation`;
this is proved separately below. -/
noncomputable def haarLeftRegular (μ : Measure G) [hLeft : μ.IsMulLeftInvariant] :
    ContRepresentation ℂ G (Lp ℂ 2 μ) where
  toMonoidHom :=
    { toFun := fun g ↦
        (Lp.compMeasurePreservingₗᵢ ℂ (fun x : G ↦ g⁻¹ * x)
          (measurePreserving_mul_left μ g⁻¹)).toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro f
        change Lp.compMeasurePreserving (fun x : G ↦ (1 : G)⁻¹ * x) _ f = f
        simp only [inv_one, one_mul]
        exact Lp.compMeasurePreserving_id_apply f
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro f
        change Lp.compMeasurePreserving (fun x : G ↦ (g * h)⁻¹ * x) _ f =
          Lp.compMeasurePreserving (fun x : G ↦ g⁻¹ * x) _
            (Lp.compMeasurePreserving (fun x : G ↦ h⁻¹ * x) _ f)
        simpa only [Function.comp_def, mul_inv_rev, mul_assoc] using
          Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_left μ h⁻¹)
            (measurePreserving_mul_left μ g⁻¹) }

/-- In [a Borel topological group](hyp:G,hGroup,hTop,hG,hMeas,hBorel),
[left translation by a group element](hyp:g) for [a left invariant measure](hyp:μ,hLeft)
[preserves the norm](goal) of [each L² vector](hyp:f). -/
theorem haarLeftRegular_norm (μ : Measure G) [hLeft : μ.IsMulLeftInvariant] (g : G)
    (f : Lp ℂ 2 μ) : ‖haarLeftRegular μ g f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)

/-- For [a regular Haar measure](hyp:μ,hHaar,hRegular) on
[a locally compact Hausdorff Borel group](hyp:G,hGroup,hTop,hG,hMeas,hBorel,_hHaus,hLC),
[every L² orbit map](hyp:f) under left translation [is continuous](goal).

Regularity supplies compact inner regularity for Mathlib's composition theorem;
no second-countability or sigma-finiteness assumption is used. -/
theorem continuous_haarLeftRegular [_hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (μ : Measure G) [hHaar : μ.IsHaarMeasure] [hRegular : μ.Regular] (f : Lp ℂ 2 μ) :
    Continuous (fun g : G ↦ haarLeftRegular μ g f) := by
  let translations : G → C(G, G) := fun g ↦ ⟨fun x ↦ g⁻¹ * x, by fun_prop⟩
  have htranslations : Continuous translations := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : G × G ↦ p.1⁻¹ * p.2)
    fun_prop
  exact (continuous_const : Continuous (fun _ : G ↦ f)).compMeasurePreservingLp
    htranslations (fun g ↦ measurePreserving_mul_left μ g⁻¹) (by simp)

omit hMeas hBorel in
/-- In [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC),
[a nonidentity element](hyp:g,hg) admits [a compact identity neighborhood disjoint from
its left translate by that element](goal). -/
theorem exists_compact_nhds_one_disjoint_translate [hHaus : T2Space G]
    [hLC : LocallyCompactSpace G] (g : G) (hg : g ≠ 1) :
    ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (1 : G) ∧
      Disjoint K ((fun x : G ↦ g * x) '' K) := by
  obtain ⟨U, V, hU, hV, _hUc, _hVc, hd⟩ := t2_separation_compact_nhds hg.symm
  have hpre : (fun x : G ↦ g * x) ⁻¹' V ∈ 𝓝 (1 : G) := by
    exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hV)
  obtain ⟨K, hKn, hKsub, hKc⟩ := local_compact_nhds (Filter.inter_mem hU hpre)
  refine ⟨K, hKc, hKn, hd.mono (fun x hx ↦ (hKsub hx).1) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hKsub hx).2

/-- In [a Borel topological group](hyp:G,hGroup,hTop,hG,hMeas,hBorel) with
[a left invariant measure](hyp:μ,hLeft), [a measurable set](hyp:s,hs) of
[finite positive measure](hyp:hfinite,hpositive), [disjoint from its left translate](hyp:hd)
by [a group element](hyp:g), gives [an L² vector moved by that element](goal).

Use the indicator with constant value one. Its translates differ almost everywhere on
the original set, which has positive measure; pointwise inequality alone would not suffice. -/
theorem exists_haarLeftRegular_moved_of_disjoint (μ : Measure G)
    [hLeft : μ.IsMulLeftInvariant] (g : G) (s : Set G) (hs : MeasurableSet s)
    (hfinite : μ s ≠ ∞) (hpositive : 0 < μ s)
    (hd : Disjoint s ((fun x : G ↦ g * x) '' s)) :
    ∃ f : Lp ℂ 2 μ, haarLeftRegular μ g f ≠ f := by
  classical
  let f : Lp ℂ 2 μ := indicatorConstLp 2 hs hfinite (1 : ℂ)
  refine ⟨f, ?_⟩
  intro heq
  have hf : ⇑f =ᵐ[μ] s.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
  have htrans : ⇑(haarLeftRegular μ g f) =ᵐ[μ] fun x ↦ f (g⁻¹ * x) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)
  have hcomp := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae hf
  have hzero : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [hf, htrans, hcomp] with x hfx htx hcx
    intro hx
    have hnot : g⁻¹ * x ∉ s := by
      intro hmem
      apply Set.disjoint_left.mp hd hx
      exact ⟨g⁻¹ * x, hmem, by simp⟩
    have hone : f x = 1 := hfx.trans (Set.indicator_of_mem hx _)
    have hnull : f (g⁻¹ * x) = 0 := hcx.trans (Set.indicator_of_notMem hnot _)
    have hcontr : (1 : ℂ) = 0 := by
      rw [heq] at htx
      exact hone.symm.trans (htx.trans hnull)
    exact one_ne_zero hcontr
  exact hpositive.ne' (by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero)

/-- For [a Haar measure](hyp:μ,hHaar) on
[a locally compact Hausdorff Borel group](hyp:G,hGroup,hTop,hG,hMeas,hBorel,hHaus,hLC),
[a nonidentity element](hyp:g,hg) [moves an L² vector](goal).

Choose a compact identity neighborhood disjoint from its translate. Haar measure makes
this set finite and positive in measure, so its indicator detects the group element in L². -/
theorem exists_haarLeftRegular_moved [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (μ : Measure G) [hHaar : μ.IsHaarMeasure] (g : G) (hg : g ≠ 1) :
    ∃ f : Lp ℂ 2 μ, haarLeftRegular μ g f ≠ f := by
  obtain ⟨K, hKc, hKn, hd⟩ := exists_compact_nhds_one_disjoint_translate g hg
  exact exists_haarLeftRegular_moved_of_disjoint μ g K hKc.isClosed.measurableSet
    hKc.measure_lt_top.ne (μ.measure_pos_of_mem_nhds hKn) hd

omit hMeas hBorel in
/-- For [a locally compact Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus,hLC)
acting on [a complex inner product space](hyp:E,hNorm,hInner) by
[a norm preserving representation with continuous orbit maps](hyp:ρ,hunitary,hcontinuous),
[an element moving a vector](hyp:g,v,hv) is
[detected by an irreducible strongly continuous unitary representation on a complex
Hilbert space](goal).

This assembles detecting positive definite coefficients, extreme selection, cyclic
realization, and extremality-implies-irreducibility. Completeness of the input space is
unnecessary; completeness is supplied by the cyclic realization for the output space.
-/
theorem exists_irreducible_detecting_of_unitary_moved [hHaus : T2Space G]
    [hLC : LocallyCompactSpace G] {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E)
    (hunitary : ∀ (x : G) (w : E), ‖ρ x w‖ = ‖w‖)
    (hcontinuous : ∀ w : E, Continuous (fun x : G ↦ ρ x w))
    (g : G) (v : E) (hv : ρ g v ≠ v) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F) (σ : ContRepresentation ℂ G F),
      ((∀ (x : G) (w : F), ‖σ x w‖ = ‖w‖) ∧
        ∀ w : F, Continuous (fun x : G ↦ σ x w)) ∧
      (Nontrivial F ∧ ∀ W : Submodule ℂ F, IsClosed (W : Set F) →
        (∀ (x : G) (w : F), w ∈ W → σ x w ∈ W) → W = ⊥ ∨ W = ⊤) ∧ σ g ≠ 1 := by
  obtain ⟨φ, hφ, hφg⟩ :=
    exists_normalized_positiveDefinite_detecting_of_unitary_moved ρ hunitary hcontinuous g v hv
  obtain ⟨ψ, hψ, hψg⟩ := exists_extreme_positiveDefinite_detecting φ hφ g hφg
  obtain ⟨F, hFNorm, hFInner, hFComplete, σ, ξ, _hξ, hσ, hcoef, hcyclic⟩ :=
    exists_cyclic_unitary_of_normalized_positiveDefinite ψ hψ.1
  have hExtreme : (fun x : G ↦ inner ℂ ξ (σ x ξ)) ∈
      Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G) := by
    have heq : (fun x : G ↦ inner ℂ ξ (σ x ξ)) = ψ := funext (fun x ↦ (hcoef x).symm)
    exact heq.symm ▸ hψ
  refine ⟨F, hFNorm, hFInner, hFComplete, σ, hσ,
    irreducible_of_extreme_unitary_coefficient σ hσ.1 hσ.2 ξ hcyclic hExtreme, ?_⟩
  intro hσg
  apply hψg
  rw [hcoef g, hσg]
  have hone : ψ 1 = 1 := hψ.1.2.1
  simpa using (hcoef 1).symm.trans hone

end Toolkit.Tricks.Topology
