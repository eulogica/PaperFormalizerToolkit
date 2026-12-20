module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# The manuscript's exponential ultrametric on the base group

The metric uses the first differing positive coordinate, with the value prescribed by
`manuscriptUltradistance`. Its uniformity agrees with the checked product uniformity. On the
compact continuous-map model of a convergent row, the supremum distance is attained at a finite
coordinate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology
open scoped OnePoint

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [Countable G] [Nontrivial G]

@[simp]
theorem manuscriptUltradistance_self (x : ManuscriptSequenceGroup G) :
    manuscriptUltradistance x x = 0 := by
  simp [manuscriptUltradistance]

theorem manuscriptUltradistance_exists_exp (x y : ManuscriptSequenceGroup G) (hxy : x ≠ y) :
    ∃ n : ℕ, manuscriptUltradistance x y = Real.exp (-((n + 1 : ℕ) : ℝ)) := by
  have h := mt (manuscriptMulDifference_eq_one_iff x y).mp hxy
  exact ⟨manuscriptFirstSupportNat _ h, manuscriptUltralength_eq_exp _ h⟩

theorem manuscriptUltradistance_nonneg (x y : ManuscriptSequenceGroup G) :
    0 ≤ manuscriptUltradistance x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · obtain ⟨n, hn⟩ := manuscriptUltradistance_exists_exp x y hxy
    rw [hn]
    exact (Real.exp_pos _).le

theorem manuscriptUltradistance_eq_zero_iff {x y : ManuscriptSequenceGroup G} :
    manuscriptUltradistance x y = 0 ↔ x = y := by
  constructor
  · intro hd
    by_contra hxy
    obtain ⟨n, hn⟩ := manuscriptUltradistance_exists_exp x y hxy
    rw [hd] at hn
    exact (Real.exp_pos _).ne' hn.symm
  · rintro rfl
    simp

theorem manuscriptUltralength_inv_exact (x : ManuscriptSequenceGroup G) :
    manuscriptUltralength x⁻¹ = manuscriptUltralength x := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  · have hi : x⁻¹ ≠ 1 := inv_ne_one.mpr hx
    have hcoord (n : ℕ) : (x⁻¹) (Nat.succPNat n) ≠ 1 ↔ x (Nat.succPNat n) ≠ 1 := by
      change (x (Nat.succPNat n))⁻¹ ≠ 1 ↔ x (Nat.succPNat n) ≠ 1
      exact inv_ne_one
    have hfirst : manuscriptFirstSupportNat x⁻¹ hi = manuscriptFirstSupportNat x hx :=
      le_antisymm
        (manuscriptFirstSupportNat_min _ hi ((hcoord _).mpr (manuscriptFirstSupportNat_spec x hx)))
        (manuscriptFirstSupportNat_min _ hx ((hcoord _).mp (manuscriptFirstSupportNat_spec _ hi)))
    rw [manuscriptUltralength_eq_exp _ hi, manuscriptUltralength_eq_exp _ hx, hfirst]

theorem manuscriptUltradistance_comm (x y : ManuscriptSequenceGroup G) :
    manuscriptUltradistance x y = manuscriptUltradistance y x := by
  unfold manuscriptUltradistance
  rw [← manuscriptUltralength_inv_exact (x⁻¹ * y), mul_inv_rev, inv_inv]

theorem manuscriptUltradistance_mul_left (a x y : ManuscriptSequenceGroup G) :
    manuscriptUltradistance (a * x) (a * y) = manuscriptUltradistance x y := by
  simp only [manuscriptUltradistance, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- If both successive distances are below the first-difference radius of the outer pair,
the prefix agreements compose. This contradicts the specified outer distance. -/
theorem manuscriptUltradistance_triangle_max (x y z : ManuscriptSequenceGroup G) :
    manuscriptUltradistance x z ≤ max (manuscriptUltradistance x y) (manuscriptUltradistance y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · rw [manuscriptUltradistance_self]
    exact (manuscriptUltradistance_nonneg x y).trans (le_max_left _ _)
  · by_contra h
    have hlt : max (manuscriptUltradistance x y) (manuscriptUltradistance y z) <
        manuscriptUltradistance x z := lt_of_not_ge h
    obtain ⟨n, hn⟩ := manuscriptUltradistance_exists_exp x z hxz
    rw [hn] at hlt
    have hxy := (manuscriptUltradistance_ball_iff_prefix x y n).1 ((le_max_left _ _).trans_lt hlt)
    have hyz := (manuscriptUltradistance_ball_iff_prefix y z n).1 ((le_max_right _ _).trans_lt hlt)
    have hprefix : manuscriptPrefixAgreement x z n := fun j hj ↦ (hxy j hj).trans (hyz j hj)
    exact (not_lt_of_ge hn.ge) ((manuscriptUltradistance_ball_iff_prefix x z n).2 hprefix)

section ProductTopology

/-- The actual exponential distance as a metric with the original product topology. -/
@[instance_reducible]
noncomputable def manuscriptExponentialMetric : MetricSpace (ManuscriptSequenceGroup G) :=
  MetricSpace.ofDistTopology manuscriptUltradistance manuscriptUltradistance_self
    manuscriptUltradistance_comm
    (fun x y z ↦ (manuscriptUltradistance_triangle_max x y z).trans
      (max_le (le_add_of_nonneg_right (manuscriptUltradistance_nonneg y z))
        (le_add_of_nonneg_left (manuscriptUltradistance_nonneg x y))))
    (by
      intro s
      rw [isOpen_iff_mem_nhds]
      constructor
      · intro h x hx
        obtain ⟨ε, hε, hsub⟩ := (manuscriptUltradistanceBalls_hasBasis x).mem_iff.mp (h x hx)
        exact ⟨ε, hε, fun _ hy ↦ hsub hy⟩
      · intro h x hx
        obtain ⟨ε, hε, hsub⟩ := h x hx
        exact (manuscriptUltradistanceBalls_hasBasis x).mem_iff.mpr
          ⟨ε, hε, fun _ hy ↦ hsub _ hy⟩)
    (fun _ _ h ↦ manuscriptUltradistance_eq_zero_iff.mp h)

theorem manuscriptExponentialMetric_topology :
    (manuscriptExponentialMetric (G := G)).toUniformSpace.toTopologicalSpace =
      Pi.topologicalSpace := rfl

theorem manuscriptExponentialMetric_dist (x y : ManuscriptSequenceGroup G) :
    letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
    dist x y = manuscriptUltradistance x y := rfl

theorem manuscriptExponentialMetric_isUltrametric :
    letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
    IsUltrametricDist (ManuscriptSequenceGroup G) := by
  let : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
  exact ⟨manuscriptUltradistance_triangle_max⟩

theorem manuscriptExponentialMetric_left_isometry (a : ManuscriptSequenceGroup G) :
    letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
    Isometry (fun x : ManuscriptSequenceGroup G ↦ a * x) := by
  let : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
  apply Isometry.of_dist_eq
  exact manuscriptUltradistance_mul_left a

/-- The coefficient group with precisely the exponential ultralength as its norm. -/
@[instance_reducible]
noncomputable def manuscriptExponentialNormedCommGroup :
    NormedCommGroup (ManuscriptSequenceGroup G) where
  toNorm := ⟨manuscriptUltralength⟩
  toCommGroup := inferInstance
  toMetricSpace := manuscriptExponentialMetric (G := G)
  dist_eq _ _ := rfl

theorem manuscriptExponentialNormedCommGroup_norm (x : ManuscriptSequenceGroup G) :
    letI : NormedCommGroup (ManuscriptSequenceGroup G) := manuscriptExponentialNormedCommGroup (G := G)
    ‖x‖ = manuscriptUltralength x := rfl

/-- The exponential and existing complete product metrics determine the same uniformity.
They are group uniformities with the same identity neighborhoods. -/
theorem manuscriptExponentialMetric_uniformity :
    (manuscriptExponentialMetric (G := G)).toUniformSpace =
      (manuscriptSequenceMetric (G := G)).toUniformSpace := by
  have hExp : @IsUniformGroup (ManuscriptSequenceGroup G)
      (manuscriptExponentialMetric (G := G)).toUniformSpace Pi.group := by
    let : NormedCommGroup (ManuscriptSequenceGroup G) := manuscriptExponentialNormedCommGroup (G := G)
    exact SeminormedCommGroup.to_isUniformGroup (E := ManuscriptSequenceGroup G)
  have hProd : @IsUniformGroup (ManuscriptSequenceGroup G)
      (manuscriptSequenceMetric (G := G)).toUniformSpace Pi.group := by
    let : NormedCommGroup (ManuscriptSequenceGroup G) := manuscriptSequenceNormedCommGroup (G := G)
    have hMetric : (inferInstance : NormedCommGroup (ManuscriptSequenceGroup G)).toMetricSpace =
        manuscriptSequenceMetric (G := G) := by
      apply MetricSpace.ext
      rfl
    rw [← hMetric]
    exact SeminormedCommGroup.to_isUniformGroup (E := ManuscriptSequenceGroup G)
  apply IsUniformGroup.ext hExp hProd
  rw [manuscriptExponentialMetric_topology, manuscriptSequenceMetric_topology]

theorem manuscriptExponentialMetric_complete :
    @CompleteSpace (ManuscriptSequenceGroup G)
      (manuscriptExponentialMetric (G := G)).toUniformSpace := by
  rw [manuscriptExponentialMetric_uniformity]
  exact manuscriptSequenceMetric_complete (G := G)

theorem manuscriptExponentialMetric_hasCLI :
    HasCompatibleCompleteLeftInvariantMetric (ManuscriptSequenceGroup G) :=
  ⟨manuscriptExponentialMetric (G := G), manuscriptExponentialMetric_topology (G := G),
    manuscriptExponentialMetric_complete (G := G), manuscriptExponentialMetric_left_isometry⟩

/-- Changing from the product metric witness to the exponential metric preserves the
uniform-convergence structure of the rows used in the stages. -/
theorem manuscriptExponentialRow_uniformity (ι : Type*) :
    @UniformFun.uniformSpace ι (ManuscriptSequenceGroup G)
        (manuscriptExponentialMetric (G := G)).toUniformSpace =
      @UniformFun.uniformSpace ι (ManuscriptSequenceGroup G)
        (manuscriptSequenceMetric (G := G)).toUniformSpace :=
  congrArg (@UniformFun.uniformSpace ι (ManuscriptSequenceGroup G))
    (manuscriptExponentialMetric_uniformity (G := G))

local instance manuscriptExponentialDiscretePolish : PolishSpace G where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
  toIsCompletelyMetrizableSpace :=
    ⟨⟨nonarchDiscreteGroupMetric, nonarchDiscreteGroupMetric_topology inferInstance,
      nonarchDiscreteGroupMetric_complete⟩⟩

/-- The auxiliary closed graph on the literal product uses the exponential coefficient metric.
The ambient product topology is the original topology and the coordinate equivalence is the
identity. -/
noncomputable def nonarchStageOnManuscriptExponentialPower
    (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0) :
    PolishSubgroup (s.Ambient α (ManuscriptSequenceGroup G)) := by
  letI : NormedCommGroup (ManuscriptSequenceGroup G) := manuscriptExponentialNormedCommGroup (G := G)
  letI : CompleteSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric_complete (G := G)
  letI : SecondCountableTopology (ManuscriptSequenceGroup G) :=
    manuscriptSequenceMetric_secondCountable (G := G)
  let e := manuscriptSequenceCoordinateEquiv (G := G)
  have he : Continuous e.symm := continuous_id
  exact nonarchStage s hα e he

end ProductTopology

section RowMaximum

/-- Every family of these distances indexed by a nonempty type has a largest value.
When the family is positive somewhere, the least exponent gives a maximum. -/
theorem manuscriptUltradistance_attains_maximum {ι : Type*} [Nonempty ι]
    (f g : ι → ManuscriptSequenceGroup G) :
    ∃ i : ι, ∀ j, manuscriptUltradistance (f j) (g j) ≤ manuscriptUltradistance (f i) (g i) := by
  classical
  by_cases heq : ∀ i, f i = g i
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun j ↦ by simp only [heq j, heq i, manuscriptUltradistance_self, le_refl]⟩
  · obtain ⟨i, hi⟩ := not_forall.mp heq
    obtain ⟨n, hn⟩ := manuscriptUltradistance_exists_exp (f i) (g i) hi
    have hexp : ∃ n : ℕ, ∃ i : ι,
        manuscriptUltradistance (f i) (g i) = Real.exp (-((n + 1 : ℕ) : ℝ)) := ⟨n, i, hn⟩
    obtain ⟨i, hi⟩ := Nat.find_spec hexp
    refine ⟨i, fun j ↦ ?_⟩
    rcases eq_or_ne (f j) (g j) with hj | hj
    · rw [hj, manuscriptUltradistance_self]
      exact manuscriptUltradistance_nonneg _ _
    · obtain ⟨m, hm⟩ := manuscriptUltradistance_exists_exp (f j) (g j) hj
      have hnm : Nat.find hexp ≤ m := Nat.find_min' hexp ⟨j, hm⟩
      have hcast : ((Nat.find hexp + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hnm 1
      rw [hm, hi]
      exact Real.exp_le_exp.mpr (neg_le_neg hcast)

theorem manuscriptUltradistance_iSup_eq_max {ι : Type*} [Nonempty ι]
    (f g : ι → ManuscriptSequenceGroup G) :
    ∃ i : ι, (⨆ j, manuscriptUltradistance (f j) (g j)) = manuscriptUltradistance (f i) (g i) := by
  obtain ⟨i, hi⟩ := manuscriptUltradistance_attains_maximum f g
  refine ⟨i, IsGreatest.csSup_eq ⟨mem_range_self i, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  exact hi j

/-- The sup metric of convergent rows takes its maximum at an ordinary row coordinate.
The limit point contributes no additional distance. -/
theorem manuscriptExponentialConvergentRow_dist_eq_max :
    letI : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
    ∀ f g : C(OnePoint ℕ, ManuscriptSequenceGroup G),
      ∃ n : ℕ, dist f g = manuscriptUltradistance (f n) (g n) ∧
        (⨆ j : ℕ, manuscriptUltradistance (f j) (g j)) = dist f g := by
  let : MetricSpace (ManuscriptSequenceGroup G) := manuscriptExponentialMetric (G := G)
  intro f g
  obtain ⟨n, hn⟩ := manuscriptUltradistance_attains_maximum
    (fun k : ℕ ↦ f k) (fun k : ℕ ↦ g k)
  have hdist : dist f g = manuscriptUltradistance (f n) (g n) := by
    refine le_antisymm ((convergentRow_dist_le_iff f g _).2 hn) ?_
    change dist (f (n : OnePoint ℕ)) (g (n : OnePoint ℕ)) ≤ dist f g
    exact ContinuousMap.dist_apply_le_dist (n : OnePoint ℕ)
  refine ⟨n, hdist, ?_⟩
  rw [hdist]
  apply IsGreatest.csSup_eq
  refine ⟨mem_range_self n, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hn j

end RowMaximum

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
