module
/-
Released under Apache-2.0; see LICENSE in this directory.
Ported from openai/math commit 4eaee87548250b2682affda7d05d947c05554bae.
Original namespaces and mathematical statements are retained.
-/
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.Convolution
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.Density
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section

/-! # Algebra -/

namespace OAI.Topology.Pontryagin.Algebra.MeasureTheory

noncomputable section

open _root_.MeasureTheory

/-!
# The convolution Banach algebra `L¹(G)`

For a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, this file
equips (a type synonym of) `Lp ℂ 1 μ` with the structure of a commutative non-unital Banach
`*`-algebra whose multiplication is the **density extension** of the convolution of continuous
compactly supported functions. No product measures or product σ-algebras appear anywhere:
convolution is only ever computed pointwise on `C_c × C_c` (where `Pontryagin.Mathlib.CcFubini`
provides the iterated-integral manipulations) and then extended to all of `L¹` by bilinear
continuity along the dense subspace of `C_c` classes.

## Main definitions

* `ccSubmodule μ`: the subspace of `Lp ℂ 1 μ` of classes with a continuous compactly
 supported representative, with `dense_ccSubmodule`;
* `toLpCc μ f hfc hfs`: the `L¹` class of a continuous compactly supported function;
* `mulCLM μ: Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ`: convolution as a continuous bilinear
 map, obtained by extending `C_c` convolution twice along the dense inclusion
 (`ContinuousLinearMap.extend`);
* `L1star μ: Lp ℂ 1 μ → Lp ℂ 1 μ`: the isometric involution induced by
 `mstar f x = conj (f x⁻¹)`;
* `L1G μ`: a type synonym for `Lp ℂ 1 μ` carrying the instances
 `NonUnitalNormedCommRing`, `NormedSpace ℂ`, `IsScalarTower ℂ`, `SMulCommClass ℂ`,
 `StarRing`, `StarModule ℂ`, `NormedStarGroup`, `CompleteSpace`;
 conversions `L1G.ofLp` / `L1G.toLp` are the identity.

## Main results

* `mulCLM_toLpCc`: on `C_c` classes the multiplication is pointwise convolution:
 `mulCLM μ (toLpCc μ f _ _) (toLpCc μ g _ _) = toLpCc μ (mconv μ f g) _ _`;
* `norm_mulCLM_apply_le: ‖mulCLM μ F K‖ ≤ ‖F‖ * ‖K‖`;
* `mulCLM_comm`, `mulCLM_assoc`, `L1star_mulCLM`: the algebra laws, proved on `C_c` triples
 and extended by density and continuity;
* `L1G.norm_star: ‖star F‖ = ‖F‖`;
* `exists_bump_mconv_close`: the `C_c`-level approximate identity: for every continuous
 compactly supported `v` and `ε > 0` there is a neighborhood `U` of `1` such that every
 nonnegative normalized bump supported in `U` satisfies `∫ ‖(h ⋆ v) x - v x‖ ∂μ ≤ ε`;
* `L1G.exists_bump_mul_close`: the `L¹`-level approximate identity, together with
 `L1G.norm_bump: ‖L1G.bump μ h hc hs‖ = 1` for normalized bumps.
-/

open Function Set _root_.Topology Filter
open scoped ENNReal NNReal Pointwise ComplexConjugate

-- The sections below deliberately use one coarse hypothesis block (locally compact Hausdorff
-- abelian group with regular Haar measure) rather than minimal per-lemma assumptions.

-- `show` is used pervasively to cross the definitional equality between the type synonym
-- `L1G μ` and `Lp ℂ 1 μ`, and to beta-reduce integrands.

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-! ### Bilinearity of convolution of continuous compactly supported functions -/

section CcBilinear

variable {f g k : G → ℂ}

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hf), [f has compact support](hyp:hf'), and
[g is continuous](hyp:hg), then, at every x, [the function sending y to f(y) times
g(y⁻¹x) is integrable with respect to μ](goal). -/
theorem integrable_mconv_integrand (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (x : G) : Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  have hc : Continuous fun y => f y * g (y⁻¹ * x) :=
    hf.mul (hg.comp (continuous_inv.mul continuous_const))
  exact hc.integrable_of_hasCompactSupport hf'.mul_right

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hf) and [has compact support](hyp:hf'),
[k is continuous](hyp:hk) and [has compact support](hyp:hk'), and
[g is continuous](hyp:hg), then [convolving f + k with g gives the sum of the
convolutions of f with g and k with g](goal). -/
theorem mconv_add_left (hf : Continuous f) (hf' : HasCompactSupport f)
    (hk : Continuous k) (hk' : HasCompactSupport k) (hg : Continuous g) :
    Convolution.MeasureTheory.mconv μ (f + k) g = Convolution.MeasureTheory.mconv μ f g + Convolution.MeasureTheory.mconv μ k g := by
  funext x
  calc Convolution.MeasureTheory.mconv μ (f + k) g x
      = ∫ y, (f y * g (y⁻¹ * x) + k y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [add_mul]
    _ = Convolution.MeasureTheory.mconv μ f g x + Convolution.MeasureTheory.mconv μ k g x :=
        integral_add (integrable_mconv_integrand μ hf hf' hg x)
          (integrable_mconv_integrand μ hk hk' hg x)
    _ = (Convolution.MeasureTheory.mconv μ f g + Convolution.MeasureTheory.mconv μ k g) x := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Convolving c times f with g gives c times the convolution of f with g](goal),
for any complex scalar c and complex-valued functions f and g. -/
theorem mconv_smul_left (c : ℂ) (f g : G → ℂ) :
    Convolution.MeasureTheory.mconv μ (c • f) g = c • Convolution.MeasureTheory.mconv μ f g := by
  funext x
  calc Convolution.MeasureTheory.mconv μ (c • f) g x
      = ∫ y, c * (f y * g (y⁻¹ * x)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [mul_assoc]
    _ = c * Convolution.MeasureTheory.mconv μ f g x := integral_const_mul c _
    _ = (c • Convolution.MeasureTheory.mconv μ f g) x := rfl

omit [T2Space G] in
/-- If [f is continuous](hyp:hf), [g is continuous](hyp:hg) and
[has compact support](hyp:hg'), and [k is continuous](hyp:hk) and
[has compact support](hyp:hk'), then [convolving f with g + k gives the sum of
the convolutions of f with g and f with k](goal). -/
theorem mconv_add_right (hf : Continuous f) (hg : Continuous g) (hg' : HasCompactSupport g)
    (hk : Continuous k) (hk' : HasCompactSupport k) :
    Convolution.MeasureTheory.mconv μ f (g + k) = Convolution.MeasureTheory.mconv μ f g + Convolution.MeasureTheory.mconv μ f k := by
  rw [Convolution.MeasureTheory.mconv_comm μ f (g + k), Convolution.MeasureTheory.mconv_comm μ f g, Convolution.MeasureTheory.mconv_comm μ f k]
  exact mconv_add_left μ hg hg' hk hk' hf

omit [T2Space G] in
/-- [Convolving f with c times g gives c times the convolution of f with g](goal),
for any complex scalar c and complex-valued functions f and g. -/
theorem mconv_smul_right (c : ℂ) (f g : G → ℂ) :
    Convolution.MeasureTheory.mconv μ f (c • g) = c • Convolution.MeasureTheory.mconv μ f g := by
  rw [Convolution.MeasureTheory.mconv_comm μ f (c • g), Convolution.MeasureTheory.mconv_comm μ f g]
  exact mconv_smul_left μ c g f

end CcBilinear

/-! ### The `C_c` classes inside `L¹` -/

section CcClasses

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs), then
[f belongs to L¹ with respect to μ](goal). -/
theorem memLp_one_of_cc {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    MemLp f 1 μ :=
  memLp_one_iff_integrable.mpr (hfc.integrable_of_hasCompactSupport hfs)

/-- For [a measure μ](hyp:μ) and [a complex-valued function f](hyp:f) that
[is continuous](hyp:hfc) and [has compact support](hyp:hfs), define
[the L¹ equivalence class represented by f](goal). -/
def toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) : Lp ℂ 1 μ :=
  (memLp_one_of_cc μ hfc hfs).toLp f

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs), then
[the function obtained from its L¹ class equals f almost everywhere with respect to μ](goal). -/
theorem coeFn_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ⇑(toLpCc μ f hfc hfs) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs),
[g is continuous](hyp:hgc) and [has compact support](hyp:hgs), and
[f equals g](hyp:h), then [their L¹ classes are equal](goal). -/
theorem toLpCc_congr {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (h : f = g) :
    toLpCc μ f hfc hfs = toLpCc μ g hgc hgs := by
  subst h; rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs), then
[the norm of its L¹ class equals the integral of the absolute value of f with respect to μ](goal). -/
theorem norm_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ‖toLpCc μ f hfc hfs‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCc μ f hfc hfs] with x hx
  rw [hx]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- For any two L¹ classes F and K, [the norm of their difference equals the integral
of the pointwise absolute difference of their representatives](goal). -/
theorem norm_sub_eq_integral (F K : Lp ℂ 1 μ) : ‖F - K‖ = ∫ x, ‖F x - K x‖ ∂μ := by
  simpa only [dist_eq_norm] using L1.dist_eq_integral_dist F K

/-- For [a measure μ](hyp:μ), define [the complex linear subspace of L¹ consisting of
classes that have a continuous, compactly supported representative](goal). -/
abbrev ccSubmodule : Submodule ℂ (Lp ℂ 1 μ) where
  carrier := {F | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f}
  add_mem' := by
    rintro F K ⟨f, hfc, hfs, hf⟩ ⟨k, hkc, hks, hk⟩
    exact ⟨f + k, hfc.add hkc, hfs.add hks, (Lp.coeFn_add F K).trans (hf.add hk)⟩
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 1 μ⟩
  smul_mem' := by
    rintro c F ⟨f, hfc, hfs, hf⟩
    exact ⟨c • f, hfc.const_smul c, hfs.mono (support_const_smul_subset c f),
      (Lp.coeFn_smul c F).trans (hf.const_smul c)⟩

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [An L¹ class F belongs to the continuous compact-support subspace if and only if
there is a continuous, compactly supported function equal to F almost everywhere](goal). -/
theorem mem_ccSubmodule_iff {F : Lp ℂ 1 μ} :
    F ∈ ccSubmodule μ ↔
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑F =ᵐ[μ] f :=
  Iff.rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs), then
[its L¹ class belongs to the continuous compact-support subspace](goal). -/
theorem toLpCc_mem_ccSubmodule (f : G → ℂ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) : toLpCc μ f hfc hfs ∈ ccSubmodule μ :=
  ⟨f, hfc, hfs, coeFn_toLpCc μ f hfc hfs⟩

omit [IsTopologicalGroup G] in
/-- [The L¹ classes with continuous, compactly supported representatives are dense
in L¹](goal): every L¹ class can be approximated arbitrarily closely in norm by such classes. -/
theorem dense_ccSubmodule : Dense (ccSubmodule μ : Set (Lp ℂ 1 μ)) := by
  rw [Metric.dense_iff]
  intro F r hr
  obtain ⟨v, hvc, hvs, -, hv⟩ := Density.MeasureTheory.exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp F)) (half_pos hr)
  have hnorm : ‖F - toLpCc μ v hvc hvs‖ ≤ r / 2 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hx]
  refine ⟨toLpCc μ v hvc hvs, Metric.mem_ball.mpr ?_, toLpCc_mem_ccSubmodule μ v hvc hvs⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt hnorm (half_lt_self hr)

omit [IsTopologicalGroup G] in
/-- [The inclusion of the continuous compact-support subspace into L¹ has dense range](goal). -/
theorem denseRange_ccSubtypeL : DenseRange ⇑(ccSubmodule μ).subtypeL :=
  (dense_ccSubmodule μ).denseRange_val

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The uniform structure on the continuous compact-support subspace is exactly the
one inherited through its inclusion into L¹](goal). -/
theorem isUniformInducing_ccSubtypeL : IsUniformInducing ⇑(ccSubmodule μ).subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

omit [IsTopologicalGroup G] in
/-- If [T is continuous](hyp:hT), [S is continuous](hyp:hS), and
[T and S agree on the L¹ class of every continuous, compactly supported function](hyp:h),
then [T and S have the same value at every L¹ class F](goal). -/
theorem funext_of_dense {X : Type*} [TopologicalSpace X] [T2Space X]
    (T S : Lp ℂ 1 μ → X) (hT : Continuous T) (hS : Continuous S)
    (h : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f),
      T (toLpCc μ f hfc hfs) = S (toLpCc μ f hfc hfs)) (F : Lp ℂ 1 μ) :
    T F = S F := by
  have hTS : T = S := by
    refine Continuous.ext_on (dense_ccSubmodule μ) hT hS ?_
    intro F₀ hF₀
    obtain ⟨f, hfc, hfs, hf⟩ := (mem_ccSubmodule_iff μ).mp hF₀
    have hrw : F₀ = toLpCc μ f hfc hfs := Lp.ext (hf.trans (coeFn_toLpCc μ f hfc hfs).symm)
    rw [hrw]
    exact h f hfc hfs
  rw [hTS]

end CcClasses

/-! ### Convolution as a bilinear map on the `C_c` subspace -/

section CcMul

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Every element F of the continuous compact-support subspace has a continuous,
compactly supported representative equal to F almost everywhere with respect to μ](goal). -/
theorem ccSubmodule_mem_def (F : ccSubmodule μ) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f :=
  F.2

/-- For [a measure μ](hyp:μ) and [an L¹ class F in the continuous compact-support
subspace](hyp:F), choose [a continuous, compactly supported representative of F](goal). -/
def ccRep (F : ccSubmodule μ) : G → ℂ :=
  (ccSubmodule_mem_def μ F).choose

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The chosen representative of any class F in the continuous compact-support
subspace is continuous](goal). -/
theorem ccRep_continuous (F : ccSubmodule μ) : Continuous (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.1

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The chosen representative of any class F in the continuous compact-support
subspace has compact support](goal). -/
theorem ccRep_hasCompactSupport (F : ccSubmodule μ) : HasCompactSupport (ccRep μ F) :=
  (ccSubmodule_mem_def μ F).choose_spec.2.1

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The function obtained from an L¹ class F in the continuous compact-support
subspace equals its chosen representative almost everywhere with respect to μ](goal). -/
theorem coeFn_ccRep (F : ccSubmodule μ) : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] ccRep μ F :=
  (ccSubmodule_mem_def μ F).choose_spec.2.2

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The chosen representative of F + K equals the sum of the chosen representatives
of F and K almost everywhere with respect to μ](goal). -/
theorem ccRep_add (F K : ccSubmodule μ) :
    ccRep μ (F + K) =ᵐ[μ] ccRep μ F + ccRep μ K :=
  (coeFn_ccRep μ (F + K)).symm.trans
    ((Lp.coeFn_add (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)).trans
      ((coeFn_ccRep μ F).add (coeFn_ccRep μ K)))

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The chosen representative of c times F equals c times the chosen representative
of F almost everywhere with respect to μ](goal), for any complex scalar c. -/
theorem ccRep_smul (c : ℂ) (F : ccSubmodule μ) :
    ccRep μ (c • F) =ᵐ[μ] c • ccRep μ F :=
  (coeFn_ccRep μ (c • F)).symm.trans
    ((Lp.coeFn_smul c (F : Lp ℂ 1 μ)).trans ((coeFn_ccRep μ F).const_smul c))

/-- For [a Haar measure μ](hyp:μ) and [two L¹ classes F and K with continuous,
compactly supported representatives](hyp:F,K), define [their convolution as the L¹
class of the convolution of their chosen representatives](goal). -/
def ccMul (F K : ccSubmodule μ) : Lp ℂ 1 μ :=
  toLpCc μ (Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K))
    (Convolution.Continuous.mconv (μ := μ) (ccRep_continuous μ F) (MeasureTheory.ccRep_hasCompactSupport μ F)
      (MeasureTheory.ccRep_continuous μ K) (MeasureTheory.ccRep_hasCompactSupport μ K))
    (Convolution.HasCompactSupport.mconv (μ := μ) (ccRep_hasCompactSupport μ F) (MeasureTheory.ccRep_hasCompactSupport μ K))

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [The function obtained from the convolution class of F and K equals the convolution
of their chosen representatives almost everywhere with respect to μ](goal). -/
theorem coeFn_ccMul (F K : ccSubmodule μ) :
    ⇑(ccMul μ F K) =ᵐ[μ] Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) :=
  coeFn_toLpCc μ _ _ _

omit [T2Space G] in
/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs),
[k is continuous](hyp:hkc) and [has compact support](hyp:hks),
[f represents F almost everywhere](hyp:hf), and [k represents K almost everywhere](hyp:hk),
then [the convolution class of F and K is the L¹ class of the convolution of f and k](goal). -/
theorem ccMul_eq_toLpCc {F K : ccSubmodule μ} {f k : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hkc : Continuous k) (hks : HasCompactSupport k)
    (hf : ⇑(F : Lp ℂ 1 μ) =ᵐ[μ] f) (hk : ⇑(K : Lp ℂ 1 μ) =ᵐ[μ] k) :
    ccMul μ F K = toLpCc μ (Convolution.MeasureTheory.mconv μ f k) (Convolution.Continuous.mconv (μ := μ) hfc hfs hkc hks) (Convolution.HasCompactSupport.mconv (μ := μ) hfs hks) := by
  have h : Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) = Convolution.MeasureTheory.mconv μ f k :=
    Convolution.MeasureTheory.mconv_congr_ae μ ((coeFn_ccRep μ F).symm.trans hf) ((coeFn_ccRep μ K).symm.trans hk)
  refine Lp.ext ((coeFn_ccMul μ F K).trans ?_)
  rw [h]
  exact (coeFn_toLpCc μ _ _ _).symm

omit [T2Space G] in
/-- [Convolving F + F′ with K gives the sum of the convolutions of F with K and
F′ with K](goal), for classes in the continuous compact-support subspace. -/
theorem ccMul_add_left (F F' K : ccSubmodule μ) :
    ccMul μ (F + F') K = ccMul μ F K + ccMul μ F' K := by
  have h : Convolution.MeasureTheory.mconv μ (ccRep μ (F + F')) (ccRep μ K)
      = Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) + Convolution.MeasureTheory.mconv μ (ccRep μ F') (ccRep μ K) := by
    rw [Convolution.MeasureTheory.mconv_congr_ae μ (ccRep_add μ F F') (Filter.EventuallyEq.refl _ _)]
    exact mconv_add_left μ (MeasureTheory.ccRep_continuous μ F) (MeasureTheory.ccRep_hasCompactSupport μ F)
      (MeasureTheory.ccRep_continuous μ F') (MeasureTheory.ccRep_hasCompactSupport μ F') (MeasureTheory.ccRep_continuous μ K)
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (F + F') K,
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F' K), coeFn_ccMul μ F K, coeFn_ccMul μ F' K]
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

omit [T2Space G] in
/-- [Convolving c times F with K gives c times the convolution of F with K](goal),
for any complex scalar c and classes in the continuous compact-support subspace. -/
theorem ccMul_smul_left (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ (c • F) K = c • ccMul μ F K := by
  have h : Convolution.MeasureTheory.mconv μ (ccRep μ (c • F)) (ccRep μ K)
      = c • Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [Convolution.MeasureTheory.mconv_congr_ae μ (ccRep_smul μ c F) (Filter.EventuallyEq.refl _ _)]
    exact mconv_smul_left μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ (c • F) K, Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

omit [T2Space G] in
/-- [Convolving F with K + K′ gives the sum of the convolutions of F with K and
F with K′](goal), for classes in the continuous compact-support subspace. -/
theorem ccMul_add_right (F K K' : ccSubmodule μ) :
    ccMul μ F (K + K') = ccMul μ F K + ccMul μ F K' := by
  have h : Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ (K + K'))
      = Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) + Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K') := by
    rw [Convolution.MeasureTheory.mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_add μ K K')]
    exact mconv_add_right μ (MeasureTheory.ccRep_continuous μ F) (MeasureTheory.ccRep_continuous μ K)
      (MeasureTheory.ccRep_hasCompactSupport μ K) (MeasureTheory.ccRep_continuous μ K') (MeasureTheory.ccRep_hasCompactSupport μ K')
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (K + K'),
    Lp.coeFn_add (ccMul μ F K) (ccMul μ F K'), coeFn_ccMul μ F K, coeFn_ccMul μ F K']
    with x h1 h2 h3 h4
  rw [h1, h, h2, Pi.add_apply, Pi.add_apply, h3, h4]

omit [T2Space G] in
/-- [Convolving F with c times K gives c times the convolution of F with K](goal),
for any complex scalar c and classes in the continuous compact-support subspace. -/
theorem ccMul_smul_right (c : ℂ) (F K : ccSubmodule μ) :
    ccMul μ F (c • K) = c • ccMul μ F K := by
  have h : Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ (c • K))
      = c • Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) := by
    rw [Convolution.MeasureTheory.mconv_congr_ae μ (Filter.EventuallyEq.refl _ _) (ccRep_smul μ c K)]
    exact mconv_smul_right μ c _ _
  refine Lp.ext ?_
  filter_upwards [coeFn_ccMul μ F (c • K), Lp.coeFn_smul c (ccMul μ F K), coeFn_ccMul μ F K]
    with x h1 h2 h3
  rw [h1, h, h2, Pi.smul_apply, Pi.smul_apply, h3]

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
/-- [The L¹ norm of the convolution of F and K is at most the product of their L¹
norms](goal), for classes in the continuous compact-support subspace. -/
theorem norm_ccMul_le (F K : ccSubmodule μ) : ‖ccMul μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  have h1 : ‖ccMul μ F K‖ = ∫ x, ‖Convolution.MeasureTheory.mconv μ (ccRep μ F) (ccRep μ K) x‖ ∂μ :=
    norm_toLpCc μ _ _ _
  have h2 : ‖F‖ = ∫ x, ‖ccRep μ F x‖ ∂μ := by
    rw [← Submodule.norm_coe, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ F] with x hx
    rw [hx]
  have h3 : ‖K‖ = ∫ x, ‖ccRep μ K x‖ ∂μ := by
    rw [← Submodule.norm_coe, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ccRep μ K] with x hx
    rw [hx]
  rw [h1, h2, h3]
  exact Convolution.MeasureTheory.integral_norm_mconv_le μ (MeasureTheory.ccRep_continuous μ F) (MeasureTheory.ccRep_hasCompactSupport μ F)
    (MeasureTheory.ccRep_continuous μ K) (MeasureTheory.ccRep_hasCompactSupport μ K)

-- Fix the norm topology on the nested operator space for Lean 4.33.
/-- For [a measure μ](hyp:μ), equip [the space of continuous complex linear maps from
the continuous compact-support subspace to L¹ with its normed additive commutative
group structure](goal), using the operator norm. -/
local instance : NormedAddCommGroup (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) := inferInstance
/-- For [a measure μ](hyp:μ), equip [the space of continuous complex linear maps from
the continuous compact-support subspace to L¹ with its complex normed vector space
structure](goal), using the operator norm. -/
local instance : NormedSpace ℂ (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) := inferInstance

/-- For [a Haar measure μ](hyp:μ), define [convolution on the continuous compact-support
subspace as a continuous complex bilinear map taking values in L¹](goal). -/
def ccMulCLM : ccSubmodule μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (ccMul μ) (fun F F' K => ccMul_add_left μ F F' K)
      (fun c F K => ccMul_smul_left μ c F K) (fun F K K' => ccMul_add_right μ F K K')
      (fun c F K => ccMul_smul_right μ c F K))
    1 (fun F K => by rw [one_mul]; exact norm_ccMul_le μ F K)

omit [T2Space G] in
-- keep: Preserve ccMulCLM_apply as public API of the recorded OAI proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [Evaluating the continuous bilinear convolution map at F and K gives their
convolution class](goal), for classes in the continuous compact-support subspace. -/
theorem ccMulCLM_apply (F K : ccSubmodule μ) : ccMulCLM μ F K = ccMul μ F K := rfl

omit [T2Space G] in
/-- [The operator norm of the continuous bilinear convolution map on the continuous
compact-support subspace is at most one](goal). -/
theorem norm_ccMulCLM_le : ‖ccMulCLM μ‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end CcMul

/-! ### The multiplication on all of `L¹` by double density extension -/

section MulCLM

/-- For [a measure μ](hyp:μ), equip [the space of continuous complex linear maps from
the continuous compact-support subspace to L¹ with its normed additive commutative
group structure](goal), using the operator norm for the density extension. -/
local instance : NormedAddCommGroup (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) := inferInstance
/-- For [a measure μ](hyp:μ), equip [the space of continuous complex linear maps from
the continuous compact-support subspace to L¹ with its complex normed vector space
structure](goal), using the operator norm for the density extension. -/
local instance : NormedSpace ℂ (ccSubmodule μ →L[ℂ] Lp ℂ 1 μ) := inferInstance

/-- For [a regular Haar measure μ](hyp:μ), [the continuous complex bilinear convolution
map with an arbitrary integrable first argument and a continuous compactly supported
second argument](goal) is obtained by extending convolution continuously in its first
argument. -/
def mulCLMAux : Lp ℂ 1 μ →L[ℂ] ccSubmodule μ →L[ℂ] Lp ℂ 1 μ :=
  (ccMulCLM μ).extend (ccSubmodule μ).subtypeL

/-- For [a regular Haar measure μ](hyp:μ), [convolution as a continuous complex bilinear
multiplication on L¹](goal) is obtained by extending convolution continuously in its
second argument after extending it in its first argument. -/
def mulCLM : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  ((mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL).flip

/-- For L¹ classes F and K with continuous compactly supported representatives,
[their product under the extended multiplication equals their convolution computed
in the continuous compact-support subspace](goal). -/
theorem mulCLM_coe_coe (F K : ccSubmodule μ) :
    mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ) = ccMul μ F K :=
  calc mulCLM μ (F : Lp ℂ 1 μ) (K : Lp ℂ 1 μ)
      = (mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL
          ((ccSubmodule μ).subtypeL K) (F : Lp ℂ 1 μ) := rfl
    _ = (mulCLMAux μ).flip K (F : Lp ℂ 1 μ) :=
        DFunLike.congr_fun (((mulCLMAux μ).flip).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) K) (F : Lp ℂ 1 μ)
    _ = (ccMulCLM μ).extend (ccSubmodule μ).subtypeL ((ccSubmodule μ).subtypeL F) K := rfl
    _ = ccMulCLM μ F K :=
        DFunLike.congr_fun ((ccMulCLM μ).extend_eq (denseRange_ccSubtypeL μ)
          (isUniformInducing_ccSubtypeL μ) F) K
    _ = ccMul μ F K := rfl

/-- If [f is continuous](hyp:hfc) and [has compact support](hyp:hfs), and
[g is continuous](hyp:hgc) and [has compact support](hyp:hgs), then
[the extended product of their L¹ classes is the L¹ class of their pointwise
convolution](goal). -/
theorem mulCLM_toLpCc (f g : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)
      = toLpCc μ (Convolution.MeasureTheory.mconv μ f g) (Convolution.Continuous.mconv (μ := μ) hfc hfs hgc hgs) (Convolution.HasCompactSupport.mconv (μ := μ) hfs hgs) := by
  have h := mulCLM_coe_coe μ ⟨toLpCc μ f hfc hfs, toLpCc_mem_ccSubmodule μ f hfc hfs⟩
    ⟨toLpCc μ g hgc hgs, toLpCc_mem_ccSubmodule μ g hgc hgs⟩
  rw [h]
  exact ccMul_eq_toLpCc μ hfc hfs hgc hgs (coeFn_toLpCc μ f hfc hfs) (coeFn_toLpCc μ g hgc hgs)

/-- [The operator norm of the extended bilinear convolution map on L¹ is at most
one](goal). -/
theorem opNorm_mulCLM_le : ‖mulCLM μ‖ ≤ 1 := by
  have he : ∀ x : ccSubmodule μ, ‖x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖(ccSubmodule μ).subtypeL x‖ := by
    intro x
    rw [NNReal.coe_one, one_mul, Submodule.subtypeL_apply, ← Submodule.norm_coe]
  have h2 := (ccMulCLM μ).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  have h3 := ((mulCLMAux μ).flip).opNorm_extend_le (N := 1) (denseRange_ccSubtypeL μ) he
  rw [NNReal.coe_one, one_mul] at h2 h3
  calc ‖mulCLM μ‖
      = ‖(mulCLMAux μ).flip.extend (ccSubmodule μ).subtypeL‖ :=
        ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖(mulCLMAux μ).flip‖ := h3
    _ = ‖mulCLMAux μ‖ := ContinuousLinearMap.opNorm_flip _
    _ ≤ ‖ccMulCLM μ‖ := h2
    _ ≤ 1 := norm_ccMulCLM_le μ

/-- For any two L¹ classes F and K, [the L¹ norm of their extended convolution product
is at most the product of their L¹ norms](goal). -/
theorem norm_mulCLM_apply_le (F K : Lp ℂ 1 μ) : ‖mulCLM μ F K‖ ≤ ‖F‖ * ‖K‖ := by
  refine ((mulCLM μ).le_opNorm₂ F K).trans ?_
  calc ‖mulCLM μ‖ * ‖F‖ * ‖K‖
      ≤ 1 * ‖F‖ * ‖K‖ := by
        gcongr
        exact opNorm_mulCLM_le μ
    _ = ‖F‖ * ‖K‖ := by rw [one_mul]

/-- For any two L¹ classes F and K, [their extended convolution product is unchanged
when the two factors are exchanged](goal). -/
theorem mulCLM_comm (F K : Lp ℂ 1 μ) : mulCLM μ F K = mulCLM μ K F := by
  have step1 : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      mulCLM μ F (toLpCc μ g hgc hgs) = mulCLM μ (toLpCc μ g hgc hgs) F := by
    intro g hgc hgs
    refine funext_of_dense μ (fun F => mulCLM μ F (toLpCc μ g hgc hgs))
      (fun F => mulCLM μ (toLpCc μ g hgc hgs) F)
      (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous)
      ((mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro f hfc hfs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g f hgc hgs hfc hfs]
    exact toLpCc_congr μ _ _ _ _ (Convolution.MeasureTheory.mconv_comm μ f g)
  refine funext_of_dense μ (fun K => mulCLM μ F K) (fun K => mulCLM μ K F)
    ((mulCLM μ F).continuous) (((mulCLM μ).flip F).continuous) ?_ K
  intro g hgc hgs
  exact step1 g hgc hgs F

/-- For any three L¹ classes F, K, and H, [first convolving F with K and then with H
gives the same result as convolving F with the convolution of K and H](goal). -/
theorem mulCLM_assoc (F K H : Lp ℂ 1 μ) :
    mulCLM μ (mulCLM μ F K) H = mulCLM μ F (mulCLM μ K H) := by
  -- all three continuous compactly supported
  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (w : G → ℂ) (hwc : Continuous w) (hws : HasCompactSupport w),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) (toLpCc μ w hwc hws)
        = mulCLM μ (toLpCc μ f hfc hfs)
            (mulCLM μ (toLpCc μ g hgc hgs) (toLpCc μ w hwc hws)) := by
    intro f hfc hfs g hgc hgs w hwc hws
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, mulCLM_toLpCc μ g w hgc hgs hwc hws,
      mulCLM_toLpCc μ (Convolution.MeasureTheory.mconv μ f g) w _ _ hwc hws,
      mulCLM_toLpCc μ f (Convolution.MeasureTheory.mconv μ g w) hfc hfs _ _]
    exact toLpCc_congr μ _ _ _ _ (Convolution.MeasureTheory.mconv_assoc μ hfc hfs hgc hgs hwc hws)
  -- extend in the last argument
  have stepH : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g) (H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H) := by
    intro f hfc hfs g hgc hgs
    refine funext_of_dense μ
      (fun H => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs)) H)
      (fun H => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ (toLpCc μ g hgc hgs) H))
      ((mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp
        (mulCLM μ (toLpCc μ g hgc hgs)).continuous) ?_
    intro w hwc hws
    exact base f hfc hfs g hgc hgs w hwc hws
  -- extend in the middle argument
  have stepK : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (K H : Lp ℂ 1 μ),
      mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H
        = mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H) := by
    intro f hfc hfs K H
    refine funext_of_dense μ
      (fun K => mulCLM μ (mulCLM μ (toLpCc μ f hfc hfs) K) H)
      (fun K => mulCLM μ (toLpCc μ f hfc hfs) (mulCLM μ K H))
      ((((mulCLM μ).flip H).continuous).comp (mulCLM μ (toLpCc μ f hfc hfs)).continuous)
      ((mulCLM μ (toLpCc μ f hfc hfs)).continuous.comp (((mulCLM μ).flip H).continuous)) ?_ K
    intro g hgc hgs
    exact stepH f hfc hfs g hgc hgs H
  -- extend in the first argument
  refine funext_of_dense μ
    (fun F => mulCLM μ (mulCLM μ F K) H) (fun F => mulCLM μ F (mulCLM μ K H))
    ((((mulCLM μ).flip H).continuous).comp (((mulCLM μ).flip K).continuous))
    (((mulCLM μ).flip (mulCLM μ K H)).continuous) ?_ F
  intro f hfc hfs
  exact stepK f hfc hfs K H

end MulCLM

end
end OAI.Topology.Pontryagin.Algebra.MeasureTheory
