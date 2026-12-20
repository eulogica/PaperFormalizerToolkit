module
public import Papers.PedersenFellMooreRanks.Helpers.HaarUniversalCStarCompletion
public import Papers.PedersenFellMooreRanks.Helpers.External.OAI.Pontryagin.Algebra

/-! # Identification of the specified abelian Haar L1 operations

The source package fixes convolution and modular involution by their almost-everywhere
formulas. Double Cc density and the trivial modular character identify those operations
with the actual proved OAI convolution algebra, without assuming an algebra isomorphism.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ZeroAtInfty CStarAlgebra BoundedContinuousFunction
namespace Papers.PedersenFellMooreRanks
universe u v
variable (B : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
local notation "μ" => (Measure.haar (G := B))

/-- For [a locally compact Hausdorff abelian group](hyp:B) and
[Haar convolution and involution data satisfying the group algebra laws and bounds](hyp:L1),
the [continuous bilinear convolution map](goal) packages the given convolution as a map
on complex integrable function classes that is linear and continuous in each argument. -/
noncomputable def haarConvolutionCLM (L1 : HaarL1GroupAlgebraData B) :
    HaarL1 B →L[ℂ] HaarL1 B →L[ℂ] HaarL1 B :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ L1.convolution L1.convolution_add_left L1.convolution_smul_left
      L1.convolution_add_right L1.convolution_smul_right)
    1 (fun f g ↦ by rw [one_mul]; exact L1.convolution_norm_le f g)

/-- Given [Haar group algebra data](hyp:L1) and [two Haar-integrable complex function
classes](hyp:f,g), [their specified convolution equals their convolution in the OAI
construction of the Haar integrable-function algebra](goal). -/
lemma haarConvolution_eq_oai (L1 : HaarL1GroupAlgebraData B) (f g : HaarL1 B) :
    L1.convolution f g = OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM μ f g := by
  have hcc (f g : B → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
      (hgc : Continuous g) (hgs : HasCompactSupport g) :
      L1.convolution (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs) (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) =
        OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM μ (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs) (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) := by
    rw [OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM_toLpCc]
    apply Lp.ext
    let hf : HaarL1Representative B (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ f hfc hfs) :=
      ⟨f, (OAI.Topology.Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ f hfc hfs).symm, hfc.aestronglyMeasurable⟩
    let hg : HaarL1Representative B (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) :=
      ⟨g, (OAI.Topology.Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ g hgc hgs).symm, hgc.aestronglyMeasurable⟩
    have hformula := L1.convolution_formula _ _ hf hg
    exact Filter.EventuallyEq.trans hformula (OAI.Topology.Pontryagin.Algebra.MeasureTheory.coeFn_toLpCc μ _ _ _).symm
  have hstep (g : B → ℂ) (hgc : Continuous g) (hgs : HasCompactSupport g) (f : HaarL1 B) :
      L1.convolution f (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) =
        OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM μ f (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs) := by
    exact OAI.Topology.Pontryagin.Algebra.MeasureTheory.funext_of_dense μ _ _
      ((haarConvolutionCLM B L1).flip (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)).continuous
      ((OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM μ).flip (OAI.Topology.Pontryagin.Algebra.MeasureTheory.toLpCc μ g hgc hgs)).continuous
      (fun f hfc hfs ↦ hcc f g hfc hfs hgc hgs) f
  exact OAI.Topology.Pontryagin.Algebra.MeasureTheory.funext_of_dense μ _ _ ((haarConvolutionCLM B L1) f).continuous
    ((OAI.Topology.Pontryagin.Algebra.MeasureTheory.mulCLM μ) f).continuous (fun g hgc hgs ↦ hstep g hgc hgs f) g

omit [T2Space B] in
/-- At [any element of the abelian group](hyp:b), [the modular character equals one](goal). -/
lemma abelian_modularCharacter_eq_one (b : B) : Measure.modularCharacter b = 1 := by
  change Measure.modularCharacterFun b = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
  simp only [MeasureTheory.map_mul_right_eq_self, Measure.haarScalarFactor_self]

omit [T2Space B] in
/-- Given [Haar group algebra data](hyp:L1) and [a Haar-integrable complex function
class](hyp:f), [its specified involution equals its involution in the OAI construction,
namely complex conjugation after group inversion](goal). -/
lemma haarInvolution_eq_oai (L1 : HaarL1GroupAlgebraData B) (f : HaarL1 B) :
    L1.involution f = OAI.Topology.Pontryagin.Algebra.MeasureTheory.L1star μ f := by
  let hf : HaarL1Representative B f := ⟨f, Filter.EventuallyEq.rfl, Lp.aestronglyMeasurable f⟩
  have h := L1.involution_formula f hf
  apply Lp.ext
  filter_upwards [h, OAI.Topology.Pontryagin.Algebra.MeasureTheory.coeFn_L1star μ f] with b hb hb'
  rw [hb, abelian_modularCharacter_eq_one B b]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  change star (f b⁻¹) = _
  exact hb'.symm

/-- For [a locally compact Hausdorff abelian group](hyp:B) and
[Haar group algebra data on that group](hyp:L1), the [complex algebra isomorphism preserving
involution](goal) identifies the algebra with the specified Haar operations with the OAI
Haar integrable-function algebra, keeping the underlying integrable function classes. -/
noncomputable def haarOAIAlgebraEquiv (L1 : HaarL1GroupAlgebraData B) :
    HaarUniversal.Algebra B L1 ≃⋆ₐ[ℂ] OAI.Topology.Pontryagin.Algebra.MeasureTheory.L1G μ where
  toFun := OAI.Topology.Pontryagin.Algebra.MeasureTheory.L1G.ofLp μ
  invFun := OAI.Topology.Pontryagin.Algebra.MeasureTheory.L1G.toLp μ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' f g := haarConvolution_eq_oai B L1 f g
  map_star' f := haarInvolution_eq_oai B L1 f


end Papers.PedersenFellMooreRanks
