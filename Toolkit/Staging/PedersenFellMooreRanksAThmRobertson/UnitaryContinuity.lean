module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Strong continuity from a total family

Uniform boundedness of unitary operators extends continuity of orbit maps from a total
family to the entire space. Continuity of a group-indexed Gram family itself is determined
by its continuous coefficient. These facts do not require local compactness.
-/

public section

universe u v

namespace Toolkit.Tricks.Topology

/-- For [a norm preserving representation](hyp:G,hGroup,hTop,E,hNorm,hInner,ρ,hUnitary),
[continuity of orbit maps for a family of vectors](hyp:ι,b,hContinuous) with
[dense complex linear span](hyp:hDense) implies [continuity of every orbit map](goal).

First extend continuity to the complex linear span by induction on span membership.
Then approximate any vector by a vector in that span. The two approximation errors after
applying any group operator have the original norm, so the epsilon-over-three estimate is
uniform in the group parameter. Completeness, local compactness and a topology on ι are
unnecessary. A general equicontinuity extension theorem may replace this estimate.
-/
theorem continuous_unitary_orbits_of_dense_span
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    {E : Type u} [hNorm : NormedAddCommGroup E] [hInner : InnerProductSpace ℂ E]
    (ρ : ContRepresentation ℂ G E)
    (hUnitary : ∀ (g : G) (w : E), ‖ρ g w‖ = ‖w‖) {ι : Type v} (b : ι → E)
    (hDense : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (hContinuous : ∀ i : ι, Continuous (fun g : G ↦ ρ g (b i))) :
    ∀ w : E, Continuous (fun g : G ↦ ρ g w) := by
  have hs : ∀ w ∈ Submodule.span ℂ (Set.range b),
      Continuous (fun g : G ↦ ρ g w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact hContinuous i
    | zero => simpa using (continuous_const : Continuous (fun _ : G ↦ (0 : E)))
    | add x y hx hy hcx hcy =>
        simp only [map_add]
        exact hcx.add hcy
    | smul a x hx hcx =>
        simp only [map_smul]
        exact hcx.const_smul a
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hDense
  have hi (g : G) (x y : E) : dist (ρ g x) (ρ g y) = dist x y := by
    simp only [dist_eq_norm, ← map_sub, hUnitary]
  intro w
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, hwv⟩ := hd.exists_dist_lt w (show 0 < ε / 3 by linarith)
  have he : ∀ᶠ x in nhds g, dist (ρ x v) (ρ g v) < ε / 3 :=
    Metric.tendsto_nhds.mp (hs v hv).continuousAt (ε / 3) (by linarith)
  filter_upwards [he] with x hx
  calc
    dist (ρ x w) (ρ g w) ≤ dist (ρ x w) (ρ x v) +
        dist (ρ x v) (ρ g v) + dist (ρ g v) (ρ g w) :=
      dist_triangle4 _ _ _ _
    _ < ε := by rw [hi, hi, dist_comm v w]; linarith

/-- In [a topological group](hyp:G,hGroup,hTop,hG),
[a Hilbert-space family](hyp:E,hNorm,hInner,b) whose [inner product matrix is given by
inverse products of a continuous function](hyp:φ,hφ,hGram) [is continuous](goal).

At each point y, express the squared distance from b x to b y using the Gram matrix.
The diagonal is the constant real part of φ at the identity; the cross term is the
real part of φ (y inverse times x). This continuous squared distance tends to zero at y.
There is no normalization assumption and the family need not be linearly independent.
-/
theorem continuous_of_gram_eq_continuous_coefficient
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] {E : Type u} [hNorm : NormedAddCommGroup E]
    [hInner : InnerProductSpace ℂ E] (b : G → E) (φ : G → ℂ) (hφ : Continuous φ)
    (hGram : ∀ x y : G, inner ℂ (b x) (b y) = φ (x⁻¹ * y)) : Continuous b := by
  have hn (x : G) : ‖b x‖ ^ 2 = (φ 1).re := by
    rw [@norm_sq_eq_re_inner ℂ, hGram, inv_mul_cancel]
    rfl
  have hd (y : G) : Continuous (fun x : G ↦ ‖b x - b y‖) := by
    have he (x : G) : ‖b x - b y‖ =
        Real.sqrt ((φ 1).re - 2 * (φ (x⁻¹ * y)).re + (φ 1).re) := by
      have hh : ‖b x - b y‖ ^ 2 =
          (φ 1).re - 2 * (φ (x⁻¹ * y)).re + (φ 1).re := by
        rw [@norm_sub_sq ℂ, hn x, hn y, hGram]
        rfl
      rw [← hh, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [he]
    have hc : Continuous (fun x : G ↦ (φ (x⁻¹ * y)).re) :=
      Complex.continuous_re.comp (hφ.comp (continuous_inv.mul continuous_const))
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using
      ((continuous_const.sub (continuous_const.mul hc)).add continuous_const).sqrt
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [ContinuousAt, dist_eq_norm, sub_self, norm_zero] using
    (hd y).continuousAt (x := y)

end Toolkit.Tricks.Topology
