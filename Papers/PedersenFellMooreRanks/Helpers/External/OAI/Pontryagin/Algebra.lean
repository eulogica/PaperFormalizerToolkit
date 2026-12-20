module
/-
Released under Apache-2.0; see LICENSE in this directory.
Ported from openai/math commit 4eaee87548250b2682affda7d05d947c05554bae.
Original namespaces and mathematical statements are retained.
-/
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.AlgebraCore 

@[expose] public section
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

/-! ### The star involution on `L¹` -/

section Star

omit [T2Space G] in
/-- If [two functions agree almost everywhere](hyp:h), then [their complex conjugates
after group inversion also agree almost everywhere](goal). -/
theorem mstar_congr_ae {f g : G → ℂ} (h : f =ᵐ[μ] g) : Convolution.MeasureTheory.mstar f =ᵐ[μ] Convolution.MeasureTheory.mstar g := by
  have h2 : (f ∘ fun x : G => x⁻¹) =ᵐ[μ] (g ∘ fun x : G => x⁻¹) :=
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h2] with x hx
  simp only [Convolution.MeasureTheory.mstar_apply]
  exact congrArg conj hx

/-- For [a measure](hyp:μ) and [an integrable complex function class](hyp:F),
the [star involution](goal) is the class obtained by complex conjugation after group inversion. -/
def L1star (F : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  (Convolution.MeasureTheory.MemLp.mstar (μ := μ) (Lp.memLp F)).toLp (Convolution.MeasureTheory.mstar ⇑F)

omit [T2Space G] in
/-- [A representative of the star of an integrable function class agrees almost everywhere
with the complex conjugate of its original representative after group inversion](goal). -/
theorem coeFn_L1star (F : Lp ℂ 1 μ) : ⇑(L1star μ F) =ᵐ[μ] Convolution.MeasureTheory.mstar ⇑F :=
  MemLp.coeFn_toLp _

omit [T2Space G] in
/-- If [a representative of an integrable class agrees almost everywhere with a function](hyp:h),
then [a representative of its star agrees almost everywhere with that function's complex
conjugate after group inversion](goal). -/
theorem L1star_congr {F : Lp ℂ 1 μ} {f : G → ℂ} (h : ⇑F =ᵐ[μ] f) :
    ⇑(L1star μ F) =ᵐ[μ] Convolution.MeasureTheory.mstar f :=
  (coeFn_L1star μ F).trans (mstar_congr_ae μ h)

omit [T2Space G] in
/-- For a function that is [continuous](hyp:hfc) and [compactly supported](hyp:hfs),
[taking the star of its integrable class gives the class of its complex conjugate after
group inversion](goal). -/
theorem L1star_toLpCc (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    L1star μ (toLpCc μ f hfc hfs) = toLpCc μ (Convolution.MeasureTheory.mstar f) (Convolution.Continuous.mstar hfc) (Convolution.HasCompactSupport.mstar hfs) :=
  Lp.ext ((L1star_congr μ (coeFn_toLpCc μ f hfc hfs)).trans (coeFn_toLpCc μ _ _ _).symm)

omit [T2Space G] in
/-- [The star of a sum of integrable function classes is the sum of their stars](goal). -/
theorem L1star_add (F K : Lp ℂ 1 μ) :
    L1star μ (F + K) = L1star μ F + L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_add F K),
    Lp.coeFn_add (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp [Convolution.MeasureTheory.mstar_apply, Pi.add_apply]

omit [T2Space G] in
/-- [The star of a difference of integrable function classes is the difference of their
stars](goal). -/
theorem L1star_sub (F K : Lp ℂ 1 μ) :
    L1star μ (F - K) = L1star μ F - L1star μ K := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_sub F K),
    Lp.coeFn_sub (L1star μ F) (L1star μ K), coeFn_L1star μ F, coeFn_L1star μ K]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]
  simp [Convolution.MeasureTheory.mstar_apply, Pi.sub_apply]

omit [T2Space G] in
/-- [Taking the star of a complex scalar multiple conjugates the scalar and takes the star
of the integrable function class](goal). -/
theorem L1star_smul (c : ℂ) (F : Lp ℂ 1 μ) :
    L1star μ (c • F) = conj c • L1star μ F := by
  refine Lp.ext ?_
  filter_upwards [L1star_congr μ (Lp.coeFn_smul c F),
    Lp.coeFn_smul (conj c) (L1star μ F), coeFn_L1star μ F] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  simp [Convolution.MeasureTheory.mstar_apply, Pi.smul_apply, smul_eq_mul]

omit [T2Space G] in
/-- [Applying the star operation twice returns the original integrable function class](goal). -/
theorem L1star_L1star (F : Lp ℂ 1 μ) : L1star μ (L1star μ F) = F := by
  refine Lp.ext ?_
  have h1 : ⇑(L1star μ (L1star μ F)) =ᵐ[μ] Convolution.MeasureTheory.mstar (Convolution.MeasureTheory.mstar ⇑F) :=
    L1star_congr μ (coeFn_L1star μ F)
  simpa [Convolution.MeasureTheory.mstar_mstar] using h1

omit [T2Space G] in
/-- [Taking the star preserves the integral norm of an integrable function class](goal). -/
theorem norm_L1star (F : Lp ℂ 1 μ) : ‖L1star μ F‖ = ‖F‖ := by
  rw [L1star, Lp.norm_toLp, Lp.norm_def]
  congr 1
  exact Convolution.MeasureTheory.eLpNorm_mstar μ (Lp.aestronglyMeasurable F)

omit [T2Space G] in
/-- [The star operation preserves distances between integrable function classes](goal). -/
theorem isometry_L1star : Isometry (L1star μ) :=
  Isometry.of_dist_eq fun F K => by
    rw [dist_eq_norm, dist_eq_norm, ← L1star_sub μ F K, norm_L1star μ]

omit [T2Space G] in
/-- [The star operation is continuous in the integral norm](goal). -/
theorem continuous_L1star : Continuous (L1star μ) :=
  (isometry_L1star μ).continuous

/-- [The star of the convolution of two integrable function classes equals the convolution
of their stars in the same order](goal). -/
theorem L1star_mulCLM (F K : Lp ℂ 1 μ) :
    L1star μ (mulCLM μ F K) = mulCLM μ (L1star μ F) (L1star μ K) := by
  have base : ∀ (f : G → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g),
      L1star μ (mulCLM μ (toLpCc μ f hfc hfs) (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ (toLpCc μ f hfc hfs)) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro f hfc hfs g hgc hgs
    rw [mulCLM_toLpCc μ f g hfc hfs hgc hgs, L1star_toLpCc μ (Convolution.MeasureTheory.mconv μ f g) _ _,
      L1star_toLpCc μ f hfc hfs, L1star_toLpCc μ g hgc hgs,
      mulCLM_toLpCc μ (Convolution.MeasureTheory.mstar f) (Convolution.MeasureTheory.mstar g) _ _ _ _]
    exact toLpCc_congr μ _ _ _ _ (Convolution.MeasureTheory.mstar_mconv μ f g)
  have stepF : ∀ (g : G → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g)
      (F : Lp ℂ 1 μ),
      L1star μ (mulCLM μ F (toLpCc μ g hgc hgs))
        = mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)) := by
    intro g hgc hgs
    refine funext_of_dense μ
      (fun F => L1star μ (mulCLM μ F (toLpCc μ g hgc hgs)))
      (fun F => mulCLM μ (L1star μ F) (L1star μ (toLpCc μ g hgc hgs)))
      ((continuous_L1star μ).comp (((mulCLM μ).flip (toLpCc μ g hgc hgs)).continuous))
      ((((mulCLM μ).flip (L1star μ (toLpCc μ g hgc hgs))).continuous).comp
        (continuous_L1star μ)) ?_
    intro f hfc hfs
    exact base f hfc hfs g hgc hgs
  refine funext_of_dense μ
    (fun K => L1star μ (mulCLM μ F K)) (fun K => mulCLM μ (L1star μ F) (L1star μ K))
    ((continuous_L1star μ).comp ((mulCLM μ F).continuous))
    (((mulCLM μ (L1star μ F)).continuous).comp (continuous_L1star μ)) ?_ K
  intro g hgc hgs
  exact stepF g hgc hgs F

end Star

/-! ### The Banach algebra `L1G` -/

/-- For [a measure on the group](hyp:μ), the [convolution algebra's underlying space](goal)
is the space of integrable complex function classes for that measure. -/
def L1G (μ : Measure G) : Type _ := Lp ℂ 1 μ

namespace L1G

/-- For [a measure on the group](hyp:μ), the [normed additive commutative group structure](goal)
on the convolution space is inherited from integrable complex function classes. -/
instance : NormedAddCommGroup (L1G μ) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 1 μ))

/-- For [a measure on the group](hyp:μ), the [complex normed vector space structure](goal)
on the convolution space is inherited from integrable complex function classes. -/
instance : NormedSpace ℂ (L1G μ) :=
  inferInstanceAs (NormedSpace ℂ (Lp ℂ 1 μ))

/-- For [a measure on the group](hyp:μ), the convolution space has the
[completeness structure](goal) inherited from integrable complex function classes:
every Cauchy sequence converges in the integral norm. -/
instance : CompleteSpace (L1G μ) :=
  inferInstanceAs (CompleteSpace (Lp ℂ 1 μ))

/-- For [a measure](hyp:μ) and [an integrable complex function class](hyp:F),
the [corresponding element of the convolution algebra](goal) is the same class. -/
def ofLp (F : Lp ℂ 1 μ) : L1G μ := F

/-- For [a measure](hyp:μ) and [an element of its convolution algebra](hyp:F),
the [underlying integrable complex function class](goal) is that same element. -/
def toLp (F : L1G μ) : Lp ℂ 1 μ := F

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting an integrable function class into the convolution algebra and back returns
the original class](goal). -/
@[simp] theorem toLp_ofLp (F : Lp ℂ 1 μ) : L1G.toLp μ (ofLp μ F) = F := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting a convolution algebra element to its integrable function class and back
returns the original element](goal). -/
@[simp] theorem ofLp_toLp (F : L1G μ) : ofLp μ (L1G.toLp μ F) = F := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting an integrable function class into the convolution algebra preserves its
norm](goal). -/
@[simp] theorem norm_ofLp (F : Lp ℂ 1 μ) : ‖ofLp μ F‖ = ‖F‖ := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Passing from a convolution algebra element to its underlying integrable function class
preserves its norm](goal). -/
@[simp] theorem norm_toLp (F : L1G μ) : ‖L1G.toLp μ F‖ = ‖F‖ := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting a sum of integrable function classes into the convolution algebra gives
the sum of their conversions](goal). -/
@[simp] theorem ofLp_add (F K : Lp ℂ 1 μ) : ofLp μ (F + K) = ofLp μ F + ofLp μ K := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting a difference of integrable function classes into the convolution algebra
gives the difference of their conversions](goal). -/
@[simp] theorem ofLp_sub (F K : Lp ℂ 1 μ) : ofLp μ (F - K) = ofLp μ F - ofLp μ K := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Converting a complex scalar multiple of an integrable function class into the convolution
algebra gives the same scalar multiple of its conversion](goal). -/
@[simp] theorem ofLp_smul (c : ℂ) (F : Lp ℂ 1 μ) : ofLp μ (c • F) = c • ofLp μ F := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The integrable function class underlying a sum in the convolution algebra is the sum
of the underlying classes](goal). -/
@[simp] theorem toLp_add (F K : L1G μ) : L1G.toLp μ (F + K) = L1G.toLp μ F + L1G.toLp μ K := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [The integrable function class underlying a difference in the convolution algebra is
the difference of the underlying classes](goal). -/
@[simp] theorem toLp_sub (F K : L1G μ) : L1G.toLp μ (F - K) = L1G.toLp μ F - L1G.toLp μ K := rfl
omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- [Passing from a complex scalar multiple in the convolution algebra to its integrable
function class gives the same scalar multiple of the underlying class](goal). -/
@[simp] theorem toLp_smul (c : ℂ) (F : L1G μ) : L1G.toLp μ (c • F) = c • L1G.toLp μ F := rfl

/-- The commutative non-unital normed ring structure on `L1G μ`: multiplication is the
density extension `mulCLM` of `C_c` convolution. -/
instance : NonUnitalNormedCommRing (L1G μ) :=
  let base : NormedAddCommGroup (L1G μ) := inferInstanceAs (NormedAddCommGroup (L1G μ))
  { base with
    mul := fun F K => ofLp μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K))
    left_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K + L1G.toLp μ H)) = _
      rw [map_add]
      rfl
    right_distrib := fun F K H => by
      show ofLp μ (mulCLM μ (L1G.toLp μ F + L1G.toLp μ K) (L1G.toLp μ H)) = _
      rw [map_add, add_apply]
      rfl
    zero_mul := fun F => by
      show ofLp μ (mulCLM μ 0 (L1G.toLp μ F)) = 0
      rw [map_zero, zero_apply]
      rfl
    mul_zero := fun F => by
      show ofLp μ (mulCLM μ (L1G.toLp μ F) 0) = 0
      rw [map_zero]
      rfl
    mul_assoc := fun F K H => by
      show ofLp μ (mulCLM μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K)) (L1G.toLp μ H)) = _
      rw [mulCLM_assoc μ]
      rfl
    mul_comm := fun F K => congrArg (ofLp μ) (mulCLM_comm μ (L1G.toLp μ F) (L1G.toLp μ K))
    norm_mul_le := fun F K => norm_mulCLM_apply_le μ (L1G.toLp μ F) (L1G.toLp μ K) }

/-- [The product of two convolution algebra elements is obtained by convolving their
underlying integrable function classes and converting the result back](goal). -/
theorem mul_def (F K : L1G μ) : F * K = ofLp μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K)) := rfl

/-- [The integrable function class underlying a product in the convolution algebra is
the convolution of the two underlying classes](goal). -/
@[simp] theorem toLp_mul (F K : L1G μ) :
    L1G.toLp μ (F * K) = mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K) := rfl

/-- For [a measure on the group](hyp:μ), the [compatibility of complex scaling with
convolution in the first factor](goal) says that scaling the first factor scales the product. -/
instance : IsScalarTower ℂ (L1G μ) (L1G μ) where
  smul_assoc c F K := by
    show ofLp μ (mulCLM μ (c • L1G.toLp μ F) (L1G.toLp μ K))
      = c • ofLp μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K))
    rw [map_smul, smul_apply]
    rfl

/-- For [a measure on the group](hyp:μ), the [compatibility of complex scaling with
convolution in the second factor](goal) says that scaling the product equals multiplying
the first factor by the scaled second factor. -/
instance : SMulCommClass ℂ (L1G μ) (L1G μ) where
  smul_comm c F K := by
    show c • ofLp μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K))
      = ofLp μ (mulCLM μ (L1G.toLp μ F) (c • L1G.toLp μ K))
    rw [(mulCLM μ (L1G.toLp μ F)).map_smul]
    rfl

/-- The star ring structure induced by `mstar f x = conj (f x⁻¹)`. -/
instance : StarRing (L1G μ) where
  star F := ofLp μ (L1star μ (L1G.toLp μ F))
  star_involutive F := congrArg (ofLp μ) (L1star_L1star μ (L1G.toLp μ F))
  star_mul F K := by
    show ofLp μ (L1star μ (mulCLM μ (L1G.toLp μ F) (L1G.toLp μ K)))
      = ofLp μ (mulCLM μ (L1star μ (L1G.toLp μ K)) (L1star μ (L1G.toLp μ F)))
    rw [L1star_mulCLM μ, mulCLM_comm μ]
  star_add F K := congrArg (ofLp μ) (L1star_add μ (L1G.toLp μ F) (L1G.toLp μ K))

/-- [The star of a convolution algebra element is obtained by applying complex conjugation
after group inversion to its underlying integrable class and converting back](goal). -/
theorem star_def (F : L1G μ) : star F = ofLp μ (L1star μ (L1G.toLp μ F)) := rfl

/-- For [a measure on the group](hyp:μ), the [compatibility of the star operation with
complex scaling](goal) says that taking the star conjugates the scalar and takes the star
of the convolution algebra element. -/
instance : StarModule ℂ (L1G μ) where
  star_smul c F := by
    show ofLp μ (L1star μ (c • L1G.toLp μ F)) = star c • ofLp μ (L1star μ (L1G.toLp μ F))
    rw [L1star_smul μ]
    rfl

/-- [Taking the star of a convolution algebra element preserves its norm](goal). -/
theorem norm_star (F : L1G μ) : ‖star F‖ = ‖F‖ :=
  norm_L1star μ (L1G.toLp μ F)

/-- For [a measure on the group](hyp:μ), the [normed star structure](goal) on the
convolution algebra records that taking the star does not increase the norm. -/
instance : NormedStarGroup (L1G μ) :=
  ⟨fun F => le_of_eq (norm_star μ F)⟩

end L1G

/-! ### The approximate identity -/

omit [T2Space G] in
/-- For a complex function that is [continuous](hyp:hv) and [compactly supported](hyp:hv'),
and [a positive error tolerance](hyp:hε), [there is a neighborhood of the group identity such
that convolution with any nonnegative continuous compactly supported real function supported
there and having integral one differs from the original function by at most that tolerance
in integral norm](goal). -/
theorem exists_bump_mconv_close (v : G → ℂ) (hv : Continuous v)
    (hv' : HasCompactSupport v) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ h : G → ℝ, Continuous h → HasCompactSupport h →
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ∫ x, ‖Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ ≤ ε := by
  obtain ⟨C, hCcomp, hCmem⟩ := exists_compact_mem_nhds (1 : G)
  set V : Lp ℂ 1 μ := toLpCc μ v hv hv' with hVdef
  set φ : G → ℝ := fun y => ‖Translation.MeasureTheory.translateLp μ 1 y V - V‖ with hφdef
  have hφcont : Continuous φ :=
    ((Translation.MeasureTheory.continuous_translateLp μ 1 ENNReal.one_ne_top V).sub continuous_const).norm
  have hφ1 : φ 1 = 0 := by
    simp only [hφdef, Translation.MeasureTheory.translateLp_one, sub_self, norm_zero]
  -- The translation defect in `L¹`, computed as an integral.
  have hφeq : ∀ y : G, ∫ x, ‖v (y⁻¹ * x) - v x‖ ∂μ = φ y := by
    intro y
    have h2 : ⇑(Translation.MeasureTheory.translateLp μ 1 y V) =ᵐ[μ] Translation.MeasureTheory.mtranslate y v :=
      (Translation.MeasureTheory.coeFn_translateLp μ 1 y V).trans
        ((measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp
          (coeFn_toLpCc μ v hv hv'))
    simp only [hφdef]
    rw [L1.norm_eq_integral_norm]
    refine (integral_congr_ae ?_).symm
    filter_upwards [Lp.coeFn_sub (Translation.MeasureTheory.translateLp μ 1 y V) V, h2, coeFn_toLpCc μ v hv hv']
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
    rfl
  refine ⟨interior C ∩ {y | φ y < ε},
    inter_mem (interior_mem_nhds.mpr hCmem)
      ((isOpen_lt hφcont continuous_const).mem_nhds (by simp [hφ1, hε])), ?_⟩
  intro h hc hs h0 hsupp hint
  have hsuppC : tsupport h ⊆ C :=
    hsupp.trans (inter_subset_left.trans interior_subset)
  have hsuppφ : ∀ y ∈ tsupport h, φ y < ε := fun y hy => (hsupp hy).2
  have hcℂ : Continuous fun y => ((h y : ℝ) : ℂ) := Complex.continuous_ofReal.comp hc
  have hsℂ : HasCompactSupport fun y => ((h y : ℝ) : ℂ) :=
    hs.comp_left Complex.ofReal_zero
  have hintℂ : ∫ y, ((h y : ℝ) : ℂ) ∂μ = 1 := by
    have h1 : ∫ y, ((h y : ℝ) : ℂ) ∂μ = ((∫ y, h y ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [h1, hint, Complex.ofReal_one]
  -- integrability of the difference
  have hdiff_int : Integrable (fun x => ‖Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖) μ :=
    (((Convolution.Continuous.mconv (μ := μ) hcℂ hsℂ hv hv').sub hv).integrable_of_hasCompactSupport
      ((Convolution.HasCompactSupport.mconv (μ := μ) hsℂ hv').sub hv')).norm
  -- the kernel `W x y = h y * ‖v (y⁻¹ x) - v x‖`
  have hWc : Continuous (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) :=
    (hc.comp continuous_snd).mul
      ((hv.comp (continuous_snd.inv.mul continuous_fst)).sub (hv.comp continuous_fst)).norm
  have hWsupp : HasCompactSupport (uncurry fun x y : G => h y * ‖v (y⁻¹ * x) - v x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hCcomp.mul hv'.isCompact).union hv'.isCompact).prod hs.isCompact) ?_
    rintro ⟨x, y⟩ hp
    have hp' : h y * ‖v (y⁻¹ * x) - v x‖ ≠ 0 := hp
    have hy : y ∈ tsupport h :=
      subset_tsupport h (mem_support.mpr (left_ne_zero_of_mul hp'))
    have hvxne : v (y⁻¹ * x) - v x ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hp' (by rw [h0, norm_zero])
    refine Set.mem_prod.mpr ⟨?_, hy⟩
    by_cases hx : v x = 0
    · left
      have hne : v (y⁻¹ * x) ≠ 0 := fun h0 => hvxne (by rw [h0, hx, sub_zero])
      have hmem : y⁻¹ * x ∈ tsupport v := subset_tsupport v (mem_support.mpr hne)
      have hprod := Set.mul_mem_mul (hsuppC hy) hmem
      rwa [mul_inv_cancel_left] at hprod
    · right
      exact subset_tsupport v (mem_support.mpr hx)
  -- pointwise bound by the partial integral of the kernel
  have hpt : ∀ x, ‖Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖
      ≤ ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ := by
    intro x
    have hint1 : Integrable (fun y => ((h y : ℝ) : ℂ) * v (y⁻¹ * x)) μ :=
      integrable_mconv_integrand μ hcℂ hsℂ hv x
    have hint2 : Integrable (fun y => ((h y : ℝ) : ℂ) * v x) μ :=
      (hcℂ.integrable_of_hasCompactSupport hsℂ).mul_const (v x)
    have hvx : v x = ∫ y, ((h y : ℝ) : ℂ) * v x ∂μ := by
      rw [integral_mul_const, hintℂ, one_mul]
    have hdiff : Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x
        = ∫ y, ((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x) ∂μ := by
      rw [Convolution.MeasureTheory.mconv_apply]
      conv_lhs => rw [hvx]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    show ‖((h y : ℝ) : ℂ) * (v (y⁻¹ * x) - v x)‖ = h y * ‖v (y⁻¹ * x) - v x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 y)]
  -- integrate, swap, and estimate
  have hinner : ∀ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ = h y * φ y := by
    intro y
    rw [integral_const_mul, hφeq y]
  have hle : ∀ y, h y * φ y ≤ h y * ε := by
    intro y
    rcases eq_or_ne (h y) 0 with hy | hy
    · simp [hy]
    · have hymem : y ∈ tsupport h := subset_tsupport h (mem_support.mpr hy)
      exact mul_le_mul_of_nonneg_left (hsuppφ y hymem).le (h0 y)
  have hint_left : Integrable (fun y => h y * φ y) μ :=
    (CcFubini.MeasureTheory.integrable_integral_left hWc hWsupp).congr (Eventually.of_forall hinner)
  have hint_right : Integrable (fun y => h y * ε) μ :=
    (hc.integrable_of_hasCompactSupport hs).mul_const ε
  calc ∫ x, ‖Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v x - v x‖ ∂μ
      ≤ ∫ x, ∫ y, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_mono hdiff_int (CcFubini.MeasureTheory.integrable_integral_right hWc hWsupp) hpt
    _ = ∫ y, ∫ x, h y * ‖v (y⁻¹ * x) - v x‖ ∂μ ∂μ :=
        integral_integral_swap_of_hasCompactSupport hWc hWsupp
    _ = ∫ y, h y * φ y ∂μ := integral_congr_ae (Eventually.of_forall hinner)
    _ ≤ ∫ y, h y * ε ∂μ := integral_mono hint_left hint_right hle
    _ = ε := by rw [integral_mul_const, hint, one_mul]

namespace L1G

/-- For [a measure](hyp:μ) and [a real function on the group](hyp:h) that is
[continuous](hyp:hc) and [compactly supported](hyp:hs), the [associated bump element](goal)
is its integrable class in the complex convolution algebra. -/
def bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) : L1G μ :=
  ofLp μ (toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero))

/-- For [a real function on the group](hyp:h) that is [continuous](hyp:hc),
[compactly supported](hyp:hs), [nonnegative everywhere](hyp:h0), and
[has integral one](hyp:h1), [its associated bump element has norm one](goal). -/
theorem norm_bump (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h)
    (h0 : ∀ x, 0 ≤ h x) (h1 : ∫ x, h x ∂μ = 1) : ‖bump μ h hc hs‖ = 1 := by
  show ‖toLpCc μ (fun y => ((h y : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero)‖ = 1
  rw [norm_toLpCc]
  calc ∫ x, ‖((h x : ℝ) : ℂ)‖ ∂μ
      = ∫ x, h x ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ‖((h x : ℝ) : ℂ)‖ = h x
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    _ = 1 := h1

-- keep: Preserve exists_bump_mul_close as public API of the recorded OAI proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- For every integrable complex function on the group and [every positive error tolerance](hyp:hε),
[there is a neighborhood of the group identity such that convolution with any continuous,
nonnegative, compactly supported real function supported in that neighborhood and having integral
one approximates the given function within that tolerance in integral norm](goal). -/
theorem exists_bump_mul_close (F : L1G μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ (h : G → ℝ) (hc : Continuous h) (hs : HasCompactSupport h),
      (∀ x, 0 ≤ h x) → tsupport h ⊆ U → (∫ x, h x ∂μ) = 1 →
      ‖bump μ h hc hs * F - F‖ ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨v, hvc, hvs, -, hv⟩ := Density.MeasureTheory.exists_hasCompactSupport_integral_norm_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp (L1G.toLp μ F))) hε3
  obtain ⟨U, hU, hUprop⟩ := exists_bump_mconv_close μ v hvc hvs hε3
  refine ⟨U, hU, ?_⟩
  intro h hc hs h0 hsupp hint
  -- work at the `Lp` level throughout
  set Bp : Lp ℂ 1 μ := toLpCc μ (fun y => ((h y : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hc) (hs.comp_left Complex.ofReal_zero) with hBpdef
  set Fp : Lp ℂ 1 μ := L1G.toLp μ F with hFpdef
  set Vp : Lp ℂ 1 μ := toLpCc μ v hvc hvs with hVpdef
  have hBnorm : ‖Bp‖ = 1 := norm_bump μ h hc hs h0 hint
  have hFV : ‖Fp - Vp‖ ≤ ε / 3 := by
    rw [norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hv
    filter_upwards [coeFn_toLpCc μ v hvc hvs] with x hx
    rw [hVpdef, hx]
  have hBV : ‖mulCLM μ Bp Vp - Vp‖ ≤ ε / 3 := by
    rw [hBpdef, hVpdef,
      mulCLM_toLpCc μ (fun y => ((h y : ℝ) : ℂ)) v _ _ hvc hvs, norm_sub_eq_integral μ]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (hUprop h hc hs h0 hsupp hint)
    filter_upwards [coeFn_toLpCc μ (Convolution.MeasureTheory.mconv μ (fun y => ((h y : ℝ) : ℂ)) v) _ _,
      coeFn_toLpCc μ v hvc hvs] with x h1 h2
    rw [h1, h2]
  show ‖mulCLM μ Bp Fp - Fp‖ ≤ ε
  have hdecomp : mulCLM μ Bp Fp - Fp
      = mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp) := by
    rw [map_sub]
    abel
  calc ‖mulCLM μ Bp Fp - Fp‖
      = ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp) + (Vp - Fp)‖ := by rw [hdecomp]
    _ ≤ ‖mulCLM μ Bp (Fp - Vp) + (mulCLM μ Bp Vp - Vp)‖ + ‖Vp - Fp‖ := norm_add_le _ _
    _ ≤ ‖mulCLM μ Bp (Fp - Vp)‖ + ‖mulCLM μ Bp Vp - Vp‖ + ‖Vp - Fp‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖Bp‖ * ‖Fp - Vp‖ + (ε / 3) + (ε / 3) :=
        add_le_add (add_le_add (norm_mulCLM_apply_le μ Bp (Fp - Vp)) hBV)
          (by rw [norm_sub_rev]; exact hFV)
    _ ≤ 1 * (ε / 3) + (ε / 3) + (ε / 3) := by
        rw [hBnorm, one_mul, one_mul]
        exact add_le_add (add_le_add hFV le_rfl) le_rfl
    _ = ε := by ring

end L1G

end

end OAI.Topology.Pontryagin.Algebra.MeasureTheory
