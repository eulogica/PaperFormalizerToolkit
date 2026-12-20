module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralParameterSpace
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralRanks
public import Papers.PedersenFellMooreRanks.Helpers.IntegratedOperatorNonvanishing
public import Papers.PedersenFellMooreRanks.Helpers.WeightedDoubleIntervalQuotient

/-!
# The actual infinite-dihedral dual is a segment with doubled endpoints

Each fixed-label section of the interval parameter map is continuous in the actual kernel-open
group-dual topology. Operator-coefficient convergence supplies eventual nonvanishing in the
matrix family; at an endpoint a surjective row intertwiner supplies the required kernel
inclusion. Terms exactly at the endpoint are handled directly, so reducibility of the limiting
matrix model introduces no extra irreducibility hypothesis.

The compact source, finite exceptional endpoint set, label flip, and actual weights satisfy
the proved weighted quotient criterion. The exact fiber relation then yields the claimed
homeomorphism, with no assumed topology or extra convergence assertion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
/-- If [a sequence of angles in the closed parameter interval converges to an angle in that
interval](hyp:hu), then [eventually each term is an interior angle or equals the limit](goal). -/
lemma dihedralAngle_eventually_interior_or_eq (u : ℕ → DihedralParameterInterval)
    (u0 : DihedralParameterInterval) (hu : Tendsto u atTop (𝓝 u0)) :
    ∀ᶠ n in atTop, dihedralAngleInterior (u n) ∨ u n = u0 := by
  have hval : Tendsto (fun n ↦ (u n).1) atTop (𝓝 u0.1) :=
    Filter.Tendsto.comp (continuous_subtype_val.tendsto u0) hu
  by_cases hi : dihedralAngleInterior u0
  · filter_upwards [(tendsto_order.mp hval).1 0 hi.1,
      (tendsto_order.mp hval).2 Real.pi hi.2] with n hn0 hnπ
    exact Or.inl ⟨hn0, hnπ⟩
  · rcases dihedralAngle_notInterior u0 hi with h0 | hπ
    · have hb : ∀ᶠ n in atTop, (u n).1 < Real.pi :=
        (tendsto_order.mp hval).2 Real.pi (by rw [h0]; exact Real.pi_pos)
      filter_upwards [hb] with n hn
      by_cases hni : dihedralAngleInterior (u n)
      · exact Or.inl hni
      · right
        apply Subtype.ext
        rcases dihedralAngle_notInterior (u n) hni with hn0 | hnπ
        · exact hn0.trans h0.symm
        · exact False.elim ((ne_of_lt hn) hnπ)
    · have hb : ∀ᶠ n in atTop, 0 < (u n).1 :=
        (tendsto_order.mp hval).1 0 (by rw [hπ]; exact Real.pi_pos)
      filter_upwards [hb] with n hn
      by_cases hni : dihedralAngleInterior (u n)
      · exact Or.inl hni
      · right
        apply Subtype.ext
        rcases dihedralAngle_notInterior (u n) hni with hn0 | hnπ
        · exact False.elim ((ne_of_gt hn) hn0)
        · exact hnπ.trans hπ.symm

/-- If [a sequence of parameter angles converges to a limiting angle](hyp:hu), then
[the associated unitary-dual points, with any fixed endpoint label, converge to the point
associated with that limiting angle and the same label](goal). -/
lemma dihedralParameterToDual_section_tendsto
    (l : DihedralEndpointLabel) (u : ℕ → DihedralParameterInterval)
    (u0 : DihedralParameterInterval) (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun n ↦ dihedralParameterToDual (u n, l)) atTop
      (𝓝 (dihedralParameterToDual (u0, l))) := by
  let : MeasurableSpace infiniteDihedralGroup := borel infiniteDihedralGroup
  let : BorelSpace infiniteDihedralGroup := ⟨rfl⟩
  let E := EuclideanSpace ℂ (Fin 2)
  let c : Option ℕ → Circle := fun i ↦ match i with
    | none => Circle.exp u0.1
    | some n => Circle.exp (u n).1
  let R : Option ℕ → infiniteDihedralGroup →* (E →L[ℂ] E) :=
    fun i ↦ (dihedralHilbertModel (c i)).toMonoidHom
  have hU : ∀ i g, star (R i g) * R i g = 1 ∧ R i g * star (R i g) = 1 :=
    fun i g ↦ (dihedralMatrixRepresentation (c i)).isUnitary g
  have hc : ∀ i (ξ : E), Continuous (fun g ↦ R i g ξ) :=
    fun _ _ ↦ continuous_of_discreteTopology
  have hangle : Tendsto (fun n ↦ Circle.exp (u n).1) atTop (𝓝 (Circle.exp u0.1)) :=
    Filter.Tendsto.comp (f := u) (g := fun v : DihedralParameterInterval ↦ Circle.exp v.1)
      ((Circle.exp.continuous.comp continuous_subtype_val).tendsto u0) hu
  have hR : ∀ g (ξ : E), Tendsto (fun n ↦ R (some n) g ξ) atTop (𝓝 (R none g ξ)) := by
    intro g ξ
    change Tendsto (fun n ↦ dihedralHilbertModel (Circle.exp (u n).1) g ξ) atTop
      (𝓝 (dihedralHilbertModel (Circle.exp u0.1) g ξ))
    have h : Continuous (fun a : Circle ↦ dihedralHilbertModel a g ξ) :=
      Continuous.clm_apply (dihedralHilbertModel_parameter_continuous g) continuous_const
    exact Filter.Tendsto.comp
      (f := fun n ↦ Circle.exp (u n).1) (g := fun a : Circle ↦ dihedralHilbertModel a g ξ)
      (h.tendsto (Circle.exp u0.1)) hangle
  apply groupDual_tendsto_of_eventually_nonzero infiniteDihedralGroup
  intro a ha
  have ha0 : (groupIntegratedRepresentation infiniteDihedralGroup
      (operatorRepresentationOn infiniteDihedralGroup E (R none) (hU none) (hc none))).ρ a ≠ 0 := by
    by_cases hi : dihedralAngleInterior u0
    · rw [dihedralParameterToDual_interior (u0, l) hi] at ha
      exact (groupKernelOpen_mk_iff infiniteDihedralGroup
        (dihedralInteriorIrreducible u0.1 hi.1 hi.2) a).mp ha
    · rw [dihedralParameterToDual_endpoint (u0, l) hi] at ha
      have ha' := (groupKernelOpen_mk_iff infiniteDihedralGroup
        (dihedralEndpointIrreducible (Circle.exp u0.1) (dihedralEndpointSign l)
          (dihedralAngle_endpoint_selfInverse u0 hi) (dihedralEndpointSign_selfInverse l)) a).mp ha
      change integratedForm infiniteDihedralGroup
        (dihedralEndpointIrreducible (Circle.exp u0.1) (dihedralEndpointSign l)
          (dihedralAngle_endpoint_selfInverse u0 hi) (dihedralEndpointSign_selfInverse l)).1 a ≠ 0 at ha'
      change integratedForm infiniteDihedralGroup (dihedralMatrixRepresentation (Circle.exp u0.1)) a ≠ 0
      exact integratedForm_nonzero_of_quotient_intertwiner infiniteDihedralGroup
        (dihedralMatrixRepresentation (Circle.exp u0.1)) _
        (dihedralEndpointProjection (dihedralEndpointSign l))
        (dihedralEndpointProjection_intertwines _ _
          (dihedralAngle_endpoint_selfInverse u0 hi) (dihedralEndpointSign_selfInverse l))
        (dihedralEndpointProjection_surjective _) a ha'
  have hevent := groupIntegratedOperatorOn_eventually_nonzero infiniteDihedralGroup E R hU hc hR a ha0
  filter_upwards [hevent, dihedralAngle_eventually_interior_or_eq u u0 hu] with n hn hnear
  rcases hnear with hi | heq
  · rw [dihedralParameterToDual_interior (u n, l) hi]
    exact (groupKernelOpen_mk_iff infiniteDihedralGroup
      (dihedralInteriorIrreducible (u n).1 hi.1 hi.2) a).mpr hn
  · rw [heq]
    exact ha

-- keep: Preserve dihedralParameterToDual_section_continuous as an independent law or endpoint of the draft's concrete DihedralTopology model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [For any fixed endpoint label, the map from the closed angle interval to the unitary
dual of the infinite dihedral group is continuous](goal). -/
lemma dihedralParameterToDual_section_continuous (l : DihedralEndpointLabel) :
    Continuous (fun u : DihedralParameterInterval ↦ dihedralParameterToDual (u, l)) := by
  apply continuous_iff_seqContinuous.mpr
  intro u u0 hu
  exact dihedralParameterToDual_section_tendsto l u u0 hu

/-- [The map from angle-and-label parameters to the unitary dual of the infinite dihedral
group is continuous](goal). -/
lemma dihedralParameterToDual_continuous : Continuous dihedralParameterToDual := by
  apply continuous_iff_seqContinuous.mpr
  intro p p0 hp
  have hs : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p0.2) :=
    Filter.Tendsto.comp (continuous_snd.tendsto p0) hp
  rw [nhds_discrete, tendsto_pure] at hs
  have hf : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p0.1) :=
    Filter.Tendsto.comp (continuous_fst.tendsto p0) hp
  apply Filter.Tendsto.congr' _ (dihedralParameterToDual_section_tendsto p0.2 _ _ hf)
  filter_upwards [hs] with n hn
  rw [← hn]
  rfl

/-- [The angle-and-label parameter map onto the unitary dual of the infinite dihedral group
is a quotient map: a set in the dual is open exactly when its inverse image is open](goal). -/
lemma dihedralParameterToDual_isQuotientMap :
    Topology.IsQuotientMap dihedralParameterToDual := by
  have hX : PreliminarySpace (UnitaryDual infiniteDihedralGroup)
      (groupNaturalWeight infiniteDihedralGroup) :=
    groupDual_preliminary infiniteDihedralGroup ⟨inferInstance, infiniteDihedral_isMoore⟩
  let : T1Space (UnitaryDual infiniteDihedralGroup) :=
    preliminarySpace_t1Space _ hX
  exact weightedDoubleInterval_isQuotientMap (groupNaturalWeight infiniteDihedralGroup) hX
    dihedralParameterToDual dihedralParameterToDual_continuous dihedralParameterToDual_surjective
    dihedralParameterEndpoints dihedralParameterEndpoints_finite dihedralParameterFlip
    dihedralParameterFlip.continuous dihedralParameterToDual_weight_le
    (fun p hp ↦ dihedralParameterToDual_weight_interior p
      ((dihedralParameter_notEndpoint_iff p).mp hp))
    dihedralParameterToDual_flip_interior dihedralParameterToDual_flip_endpoint

/-- The [homeomorphism from the interval with doubled endpoints to the unitary dual of the
infinite dihedral group](goal) sends each angle-and-label class to its representation class;
the two labels are identified exactly at interior angles. -/
noncomputable def dihedralDoubledIntervalHomeomorph :
    DihedralDoubledInterval ≃ₜ UnitaryDual infiniteDihedralGroup where
  toEquiv := dihedralDoubledIntervalEquiv
  continuous_toFun := dihedralParameterToDual_continuous.quotient_lift _
  continuous_invFun := by
    apply dihedralParameterToDual_isQuotientMap.continuous_iff.mpr
    have heq : dihedralDoubledIntervalEquiv.symm ∘ dihedralParameterToDual =
        (Quotient.mk' : DihedralParameterSpace → DihedralDoubledInterval) := by
      funext p
      apply dihedralDoubledIntervalEquiv.injective
      exact dihedralDoubledIntervalEquiv.apply_symm_apply _
    change Continuous (dihedralDoubledIntervalEquiv.symm ∘ dihedralParameterToDual)
    rw [heq]
    exact continuous_quotient_mk'

/-- [The doubled-interval homeomorphism sends the class of an angle-and-label parameter
to the unitary-dual point assigned by the parameter map](goal). -/
@[simp] lemma dihedralDoubledIntervalHomeomorph_mk (p : DihedralParameterSpace) :
    dihedralDoubledIntervalHomeomorph (Quotient.mk' p) = dihedralParameterToDual p := rfl

open scoped Classical in
-- keep: Preserve dihedralDoubledIntervalHomeomorph_weight as an independent law or endpoint of the draft's concrete DihedralTopology model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The unitary-dual point obtained from an angle-and-label class under the doubled-interval
homeomorphism has natural weight two at an interior angle and one at an endpoint](goal). -/
lemma dihedralDoubledIntervalHomeomorph_weight (p : DihedralParameterSpace) :
    groupNaturalWeight infiniteDihedralGroup
      (dihedralDoubledIntervalHomeomorph (Quotient.mk' p)) =
        if dihedralAngleInterior p.1 then 2 else 1 := by
  classical
  rw [dihedralDoubledIntervalHomeomorph_mk]
  by_cases hp : dihedralAngleInterior p.1
  · rw [if_pos hp, dihedralParameterToDual_weight_interior p hp]
  · rw [if_neg hp, dihedralParameterToDual_weight_endpoint p hp]

-- keep: Preserve dihedral_unitaryDual_not_t2Space as an independent law or endpoint of the draft's concrete DihedralTopology model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The unitary dual of the infinite dihedral group is not Hausdorff](goal): the two distinct
sign characters above angle zero are limits of the same interior irreducible sequence. -/
theorem dihedral_unitaryDual_not_t2Space : ¬T2Space (UnitaryDual infiniteDihedralGroup) := by
  intro hT2
  let : T2Space (UnitaryDual infiniteDihedralGroup) := hT2
  have hcl : (0 : ℝ) ∈ closure (Ioo 0 Real.pi) := by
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
  have hplus := dihedralClasses_tendsto_endpoint z hz 1 1 (by simp) (by simp) hzlim
  have hminus := dihedralClasses_tendsto_endpoint z hz 1 (-1) (by simp) (by simp) hzlim
  have hq := tendsto_nhds_unique hplus hminus
  have he := (dihedralEndpointIrreducible_equivalent_iff 1 1 1 (-1)
    (by simp) (by simp) (by simp) (by simp)).mp (Quotient.exact hq)
  have hc := congrArg (fun w : Circle ↦ (w : ℂ)) he.2
  norm_num at hc

end Papers.PedersenFellMooreRanks
