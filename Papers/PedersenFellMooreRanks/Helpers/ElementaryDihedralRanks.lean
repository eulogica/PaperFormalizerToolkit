module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralClassification
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralDimensions
public import Papers.PedersenFellMooreRanks.Helpers.GroupDualConvergence
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedIntertwiners
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryCompactRanks
public import Papers.PedersenFellMooreRanks.Helpers.PreliminarySeparation
public import Papers.PedersenFellMooreRanks.Helpers.TwoLevelRanks
public import Papers.PedersenFellMooreRanks.Helpers.SmallPedersenFellRank
public import Papers.PedersenFellMooreRanks.T6
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The elementary infinite-dihedral rank pair

The fixed two-dimensional matrix family converges in the actual group dual to each endpoint
character: a surjective row intertwiner supplies kernel inclusion, and integrated operator
coefficient convergence supplies the topology. Thus a weight-one point is in the closure of
the weight-two locus. The proved two-level rank calculation gives Pedersen length two and
rank omega+1; the general small-Pedersen constraint gives Fell rank one. The full doubled-
endpoint homeomorphism is a separate assertion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
/-- For [a unit complex parameter](hyp:z), the [two-dimensional unitary representation of
the infinite dihedral group](goal) is the continuous representation given by its matrix model. -/
noncomputable def dihedralMatrixRepresentation (z : Circle) :
    GroupUnitaryRepresentation infiniteDihedralGroup :=
  contUnitaryToPaper (dihedralHilbertModel z) continuous_of_discreteTopology
    (dihedralHilbertModel_isUnitary z)

/-- [Applying the dihedral matrix representation to a group element and a vector gives
exactly the action of the underlying Hilbert-space matrix model](goal). -/
lemma dihedralMatrixRepresentation_op (z : Circle) (g : infiniteDihedralGroup)
    (v : EuclideanSpace ℂ (Fin 2)) :
    (dihedralMatrixRepresentation z).op g v = dihedralHilbertModel z g v := rfl

/-- For [a unit complex number e](hyp:e), the [endpoint projection](goal) is the continuous
complex-linear map sending a two-coordinate vector to its first coordinate plus e times
its second coordinate. -/
noncomputable def dihedralEndpointProjection (e : Circle) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ ℂ) 0 +
    (e : ℂ) • PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ ℂ) 1

/-- [The endpoint projection of a vector is its first coordinate plus the unit complex
parameter times its second coordinate](goal). -/
lemma dihedralEndpointProjection_apply (e : Circle) (v : EuclideanSpace ℂ (Fin 2)) :
    dihedralEndpointProjection e v = v 0 + (e : ℂ) * v 1 := rfl

/-- [Every complex number is the endpoint projection of some two-coordinate vector](goal). -/
lemma dihedralEndpointProjection_surjective (e : Circle) :
    Function.Surjective (dihedralEndpointProjection e) := by
  intro a
  refine ⟨WithLp.toLp 2 ![a, 0], ?_⟩
  rw [dihedralEndpointProjection_apply]
  change a + (e : ℂ) * 0 = a
  simp

/-- If [the matrix parameter equals its inverse](hyp:hz) and [the endpoint sign equals
its inverse](hyp:he), then [for every group element and vector, projecting after the matrix
action equals applying the endpoint character after projecting](goal). -/
lemma dihedralEndpointProjection_intertwines (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) :
    ∀ g v, dihedralEndpointProjection e ((dihedralMatrixRepresentation z).op g v) =
      (dihedralEndpointIrreducible z e hz he).1.op g (dihedralEndpointProjection e v) := by
  have hzc : ((z⁻¹ : Circle) : ℂ) = (z : ℂ) :=
    congrArg (fun w : Circle ↦ (w : ℂ)) hz.symm
  have hec : (e : ℂ) = (e : ℂ)⁻¹ :=
    congrArg (fun w : Circle ↦ (w : ℂ)) he
  have he2 : (e : ℂ) * (e : ℂ) = 1 := by
    calc
      _ = (e : ℂ)⁻¹ * (e : ℂ) := congrArg (fun w : ℂ ↦ w * (e : ℂ)) hec
      _ = 1 := inv_mul_cancel₀ e.coe_ne_zero
  have ht (v : EuclideanSpace ℂ (Fin 2)) :
      dihedralEndpointProjection e ((dihedralMatrixRepresentation z).op dihedralTranslation v) =
        (dihedralEndpointIrreducible z e hz he).1.op dihedralTranslation
          (dihedralEndpointProjection e v) := by
    rw [dihedralMatrixRepresentation_op, dihedralHilbertModel_translation,
      dihedralEndpointIrreducible_op, dihedralEndpointCharacter_translation]
    change (z : ℂ) * v 0 + (e : ℂ) * (((z⁻¹ : Circle) : ℂ) * v 1) =
      (z : ℂ) * (v 0 + (e : ℂ) * v 1)
    rw [hzc]
    ring
  have hr (v : EuclideanSpace ℂ (Fin 2)) :
      dihedralEndpointProjection e ((dihedralMatrixRepresentation z).op dihedralReflection v) =
        (dihedralEndpointIrreducible z e hz he).1.op dihedralReflection
          (dihedralEndpointProjection e v) := by
    rw [dihedralMatrixRepresentation_op, dihedralHilbertModel_reflection,
      dihedralEndpointIrreducible_op, dihedralEndpointCharacter_reflection]
    change v 1 + (e : ℂ) * v 0 = (e : ℂ) * (v 0 + (e : ℂ) * v 1)
    rw [mul_add, ← mul_assoc, he2, one_mul]
    exact add_comm _ _
  exact dihedral_intertwines_of_generators (dihedralMatrixRepresentation z)
    (dihedralEndpointIrreducible z e hz he).1 (dihedralEndpointProjection e) ht hr
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
/-- If [every term of a sequence of unit complex parameters differs from its inverse](hyp:hz),
[the limiting parameter equals its inverse](hyp:hz0), [the chosen endpoint sign equals its
inverse](hyp:he), and [the parameters converge to that limiting parameter](hyp:hlim), then
[their irreducible representation classes converge in the unitary dual to the corresponding
endpoint character class](goal). -/
lemma dihedralClasses_tendsto_endpoint
    -- The sequence lives in the actual unitary-equivalence quotient.
    (z : ℕ → Circle) (hz : ∀ n, z n ≠ (z n)⁻¹)
    (z0 e : Circle) (hz0 : z0 = z0⁻¹) (he : e = e⁻¹)
    (hlim : Tendsto z atTop (𝓝 z0)) :
    Tendsto (fun n ↦ (Quotient.mk _ (dihedralIrreducibleRepresentation (z n) (hz n)) :
      UnitaryDual infiniteDihedralGroup)) atTop
        (𝓝 (Quotient.mk _ (dihedralEndpointIrreducible z0 e hz0 he))) := by
  let : MeasurableSpace infiniteDihedralGroup := borel infiniteDihedralGroup
  let : BorelSpace infiniteDihedralGroup := ⟨rfl⟩
  let E := EuclideanSpace ℂ (Fin 2)
  let c : Option ℕ → Circle := fun i ↦ match i with
    | none => z0
    | some n => z n
  let R : Option ℕ → infiniteDihedralGroup →* (E →L[ℂ] E) :=
    fun i ↦ (dihedralHilbertModel (c i)).toMonoidHom
  have hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1 :=
    fun i g ↦ (dihedralMatrixRepresentation (c i)).isUnitary g
  have hc : ∀ i (ξ : E), Continuous (fun g ↦ R i g ξ) :=
    fun _ _ ↦ continuous_of_discreteTopology
  have hR : ∀ g (ξ : E), Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)) := by
    intro g ξ
    change Tendsto (fun n ↦ dihedralHilbertModel (z n) g ξ) atTop
      (𝓝 (dihedralHilbertModel z0 g ξ))
    have h : Continuous (fun a : Circle ↦ dihedralHilbertModel a g ξ) :=
      Continuous.clm_apply (dihedralHilbertModel_parameter_continuous g) continuous_const
    exact Filter.Tendsto.comp (f := z) (g := fun a : Circle ↦ dihedralHilbertModel a g ξ)
      (h.tendsto z0) hlim
  have hirr (n : ℕ) :
      (operatorRepresentationOn infiniteDihedralGroup E (R (some n)) (hU (some n))
        (hc (some n))).IsIrreducible :=
    (dihedralIrreducibleRepresentation (z n) (hz n)).2
  let q0 : UnitaryDual infiniteDihedralGroup :=
    Quotient.mk _ (dihedralEndpointIrreducible z0 e hz0 he)
  have hsub (a : GroupAlgebra infiniteDihedralGroup)
      (ha : (groupIntegratedRepresentation infiniteDihedralGroup (Quotient.out q0).1).ρ a ≠ 0) :
      (groupIntegratedRepresentation infiniteDihedralGroup
        (operatorRepresentationOn infiniteDihedralGroup E (R none) (hU none)
          (hc none))).ρ a ≠ 0 := by
    have ha' := (groupKernelOpen_mk_iff infiniteDihedralGroup
      (dihedralEndpointIrreducible z0 e hz0 he) a).mp ha
    change integratedForm infiniteDihedralGroup
      (dihedralEndpointIrreducible z0 e hz0 he).1 a ≠ 0 at ha'
    change integratedForm infiniteDihedralGroup (dihedralMatrixRepresentation z0) a ≠ 0
    exact integratedForm_nonzero_of_quotient_intertwiner infiniteDihedralGroup
      (dihedralMatrixRepresentation z0) (dihedralEndpointIrreducible z0 e hz0 he).1
      (dihedralEndpointProjection e) (dihedralEndpointProjection_intertwines z0 e hz0 he)
      (dihedralEndpointProjection_surjective e) a ha'
  exact groupDual_tendsto_of_operator_convergence infiniteDihedralGroup E R hU hc hR hirr q0 hsub
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
/-- [Every point in the unitary dual of the infinite dihedral group has natural weight
either one or two](goal). -/
lemma dihedralNaturalWeight_one_or_two (q : UnitaryDual infiniteDihedralGroup) :
    groupNaturalWeight infiniteDihedralGroup q = 1 ∨
      groupNaturalWeight infiniteDihedralGroup q = 2 := by
  induction q using Quotient.inductionOn with
  | h π =>
    have : FiniteDimensional ℂ π.1.H := infiniteDihedral_isMoore π
    rw [groupNaturalWeight_mk]
    exact infiniteDihedral_irreducible_finrank_one_or_two π

/-- [There is a point of natural weight one in the unitary dual of the infinite dihedral
group that lies in the closure of the points of natural weight two](goal). -/
theorem dihedralNaturalWeight_boundary :
    ∃ q : UnitaryDual infiniteDihedralGroup,
      groupNaturalWeight infiniteDihedralGroup q = 1 ∧
        q ∈ closure {r : UnitaryDual infiniteDihedralGroup |
          groupNaturalWeight infiniteDihedralGroup r = 2} := by
  let π0 := dihedralEndpointIrreducible 1 1 (by simp) (by simp)
  let q0 : UnitaryDual infiniteDihedralGroup := Quotient.mk _ π0
  have hFD0 : FiniteDimensional ℂ π0.1.H := by
    change FiniteDimensional ℂ ℂ
    infer_instance
  refine ⟨q0, ?_, ?_⟩
  · exact (groupNaturalWeight_mk infiniteDihedralGroup π0).trans
      (dihedralEndpointIrreducible_finrank 1 1 (by simp) (by simp))
  · have hcl : (0 : ℝ) ∈ closure (Ioo 0 Real.pi) := by
      rw [closure_Ioo (ne_of_lt Real.pi_pos)]
      exact ⟨le_rfl, Real.pi_pos.le⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    let z : ℕ → Circle := fun n ↦ Circle.exp (u n)
    have hz (n : ℕ) : z n ≠ (z n)⁻¹ :=
      dihedralAngle_parameter_ne_inv _ (hu n).1 (hu n).2
    have hzlim : Tendsto z atTop (𝓝 (1 : Circle)) := by
      have h : Tendsto z atTop (𝓝 (Circle.exp 0)) :=
        Filter.Tendsto.comp (Circle.exp.continuous.tendsto 0) hlim
      simpa only [Circle.exp_zero] using h
    let q : ℕ → UnitaryDual infiniteDihedralGroup :=
      fun n ↦ Quotient.mk _ (dihedralIrreducibleRepresentation (z n) (hz n))
    have hq : Tendsto q atTop (𝓝 q0) :=
      dihedralClasses_tendsto_endpoint z hz 1 1 (by simp) (by simp) hzlim
    have hw (n : ℕ) : groupNaturalWeight infiniteDihedralGroup (q n) = 2 := by
      have : FiniteDimensional ℂ (dihedralIrreducibleRepresentation (z n) (hz n)).1.H := by
        change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2))
        infer_instance
      exact (groupNaturalWeight_mk infiniteDihedralGroup _).trans
        (dihedralIrreducibleRepresentation_finrank _ _)
    exact isClosed_closure.mem_of_tendsto hq
      (Filter.Eventually.of_forall (fun n ↦ subset_closure (hw n)))
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Ordinal
/-- [The infinite dihedral group has Pedersen length two and Pedersen rank equal to
the first infinite ordinal plus one](goal). -/
theorem dihedral_pedersen_length_rank :
    groupPedersenLength infiniteDihedralGroup = 2 ∧
      groupPedersenRank infiniteDihedralGroup = omega0 + 1 := by
  have hX : PreliminarySpace (UnitaryDual infiniteDihedralGroup)
      (groupNaturalWeight infiniteDihedralGroup) :=
    groupDual_preliminary infiniteDihedralGroup ⟨inferInstance, infiniteDihedral_isMoore⟩
  exact twoLevel_spaceOrder_spaceRank (groupNaturalWeight infiniteDihedralGroup) hX
    dihedralNaturalWeight_one_or_two dihedralNaturalWeight_boundary

-- keep: Preserve dihedral_pedersenLength as an independent law or endpoint of the draft's concrete DihedralRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The infinite dihedral group has Pedersen length two](goal). -/
theorem dihedral_pedersenLength : groupPedersenLength infiniteDihedralGroup = 2 :=
  dihedral_pedersen_length_rank.1

/-- [The infinite dihedral group has Pedersen rank equal to the first infinite ordinal
plus one](goal). -/
theorem dihedral_pedersenRank : groupPedersenRank infiniteDihedralGroup = omega0 + 1 :=
  dihedral_pedersen_length_rank.2
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open Ordinal

/-- [The group algebra of the infinite dihedral group is a separable Type I algebra](goal). -/
theorem dihedral_rankDomain : Assumptions.pin_26 (GroupAlgebra infiniteDihedralGroup) :=
  groupPin26_of_moore infiniteDihedralGroup inferInstance infiniteDihedral_isMoore

/-- [The infinite dihedral group has Fell rank one](goal). -/
theorem dihedral_fellRank :
    groupFellRank infiniteDihedralGroup dihedral_rankDomain = 1 :=
  groupFellRank_eq_one_of_pedersenRank_le_omega_add_one infiniteDihedralGroup
    infiniteDihedral_isMoore dihedral_rankDomain dihedral_pedersenRank.le

/-- [The infinite dihedral group has Fell rank one and Pedersen rank equal to the first
infinite ordinal plus one](goal). -/
theorem dihedral_rankPair :
    groupFellRank infiniteDihedralGroup dihedral_rankDomain = 1 ∧
      groupPedersenRank infiniteDihedralGroup = (omega0 + 1 : Ordinal.{1}) :=
  ⟨dihedral_fellRank, dihedral_pedersenRank⟩
end Papers.PedersenFellMooreRanks
