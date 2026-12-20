module

public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Papers.PedersenFellMooreRanks.Helpers.CitedCompactGroups
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.PaperBridge
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.SetTheory.Ordinal.Family
public import Papers.PedersenFellMooreRanks.T2
public import Papers.PedersenFellMooreRanks.T7
public import Mathlib.Topology.Order
public import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Elementary ranks on discrete duals

On a discrete space the local-constancy derivative is empty after one step, so the point rank
is the natural weight and the space rank is its supremum. Applied to the actual SU(2) family
constructed in PaperBridge, this proves Pedersen rank omega under the explicit hypothesis that
the paper's full-C*-kernel dual topology is discrete. The source-backed compact-dual theorem
supplying that hypothesis is a separate dependency.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Ordinal

section DiscreteWeights

variable {X : Type u} [TopologicalSpace X] [DiscreteTopology X]

/-- For natural-number weights on a discrete space, [every point belongs to the zeroth
weight stratum](goal). -/
lemma discrete_mem_weightStratum_zero (w : X → ℕ) (x : X) :
    x ∈ weightStratum w 0 := by
  rw [weightStratum_eq_localConstancyLocus]
  refine ⟨?_, {x}, isOpen_discrete _, by simp, ?_⟩
  · simp [weightDerivative, OrdinalApprox.gfpApprox_zero]
  · intro y hy
    simp only [Set.mem_singleton_iff.mp hy.1]

/-- For natural-number weights on a discrete space, [every point has derivative order
zero](goal). -/
lemma discrete_pointOrder_eq_zero (w : X → ℕ) (x : X) :
    pointOrder w x = 0 := by
  apply le_antisymm _ bot_le
  exact csInf_le' (discrete_mem_weightStratum_zero w x)

/-- On a discrete space with natural-number weights, [each point's rank equals its
weight, viewed as an ordinal](goal). -/
lemma discrete_pointRank_eq_weight (w : X → ℕ) (x : X) :
    pointRank w x = (w x : Ordinal.{u}) := by
  simp [pointRank, discrete_pointOrder_eq_zero]

/-- For natural-number weights on a discrete space, [the space rank equals the supremum
of the point weights, viewed as ordinals](goal). -/
lemma discrete_spaceRank_eq_iSup_weight (w : X → ℕ) :
    spaceRank w = ⨆ x, (w x : Ordinal.{u}) := by
  simp only [spaceRank, discrete_pointRank_eq_weight]

/-- For natural-number weights on a discrete space, [the space rank is at most omega,
the first infinite ordinal](goal). -/
lemma discrete_spaceRank_le_omega (w : X → ℕ) : spaceRank w ≤ omega0 := by
  rw [discrete_spaceRank_eq_iSup_weight]
  exact Ordinal.iSup_le fun x ↦ (Ordinal.natCast_lt_omega0 (w x)).le

/-- If natural-number weights on a discrete space [exceed every natural-number bound
at some point](hyp:hunbounded), then [the space rank equals omega, the first infinite
ordinal](goal). -/
lemma discrete_spaceRank_eq_omega_of_unbounded (w : X → ℕ)
    (hunbounded : ∀ n : ℕ, ∃ x, n < w x) : spaceRank w = omega0 := by
  apply le_antisymm (discrete_spaceRank_le_omega w)
  rw [← Ordinal.iSup_natCast]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨x, hx⟩ := hunbounded n
  calc
    (n : Ordinal.{u}) ≤ (w x : Ordinal.{u}) := by exact_mod_cast hx.le
    _ = pointRank w x := (discrete_pointRank_eq_weight w x).symm
    _ ≤ spaceRank w := Ordinal.le_iSup (fun x ↦ pointRank w x) x

end DiscreteWeights

section FellLowerBounds

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- For any local positive-element section around a point of a C-star algebra's
representation dual, [the space rank of the section's weight is at least one](goal). -/
lemma one_le_positiveLocalSection_spaceRank {t : AlgebraDual.{u, u} A}
    (s : PositiveLocalSection A t) : 1 ≤ spaceRank s.weight := by
  let x : s.U := ⟨t, s.data.2.2.1⟩
  have hpos : 0 < s.weight x := by
    dsimp [PositiveLocalSection.weight, x]
    exact ENat.toNat_pos
      (ne_of_gt (s.data.2.2.2.1 t s.data.2.2.1).1)
      (ne_of_lt (s.data.2.2.2.1 t s.data.2.2.1).2)
  calc
    (1 : Ordinal.{u + 1}) ≤ (s.weight x : Ordinal.{u + 1}) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hpos)
    _ ≤ pointRank s.weight x := by
      exact le_add_left le_rfl
    _ ≤ spaceRank s.weight := Ordinal.le_iSup (pointRank s.weight) x

/-- If a C-star algebra [is separable and Type I](hyp:hA), then [its Fell rank at every
point of its representation dual is at least one](goal), including when there are no local
positive-element sections at that point. -/
lemma one_le_pointFellRank (hA : Assumptions.pin_26 A) (t : AlgebraDual.{u, u} A) :
    1 ≤ pointFellRank A hA t := by
  classical
  by_cases hs : Nonempty (PositiveLocalSection A t)
  · have := hs
    rw [pointFellRank, ordinalInfimum, if_pos hs]
    apply WithTop.coe_le_coe.mpr
    apply le_csInf (Set.range_nonempty (fun s : PositiveLocalSection A t ↦ spaceRank s.weight))
    rintro _ ⟨s, rfl⟩
    exact one_le_positiveLocalSection_spaceRank A s
  · rw [pointFellRank, ordinalInfimum, if_neg hs]
    exact le_top

-- keep: Preserve one_le_algebraFellRank as an independent law or endpoint of the draft's concrete CompactRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If a C-star algebra [is separable and Type I](hyp:hA) and its representation dual is
nonempty, then [its global Fell rank is at least one](goal). -/
lemma one_le_algebraFellRank (hA : Assumptions.pin_26 A)
    [Nonempty (AlgebraDual.{u, u} A)] : 1 ≤ algebraFellRank A hA := by
  classical
  unfold algebraFellRank
  split_ifs with htop
  · exact le_top
  · apply WithTop.coe_le_coe.mpr
    obtain ⟨t⟩ := ‹Nonempty (AlgebraDual.{u, u} A)›
    cases hp : pointFellRank A hA t with
    | top => exact (htop ⟨t, hp⟩).elim
    | coe r =>
        have hge : (1 : Ordinal.{u + 1}) ≤ r := by
          have hpoint := one_le_pointFellRank A hA t
          rw [hp] at hpoint
          exact WithTop.coe_le_coe.mp (by simpa only [WithTop.coe_one] using hpoint)
        exact hge.trans (by
          simpa only [hp, WithTop.untopD_coe] using
            Ordinal.le_iSup
              (fun q : AlgebraDual.{u, u} A ↦ (pointFellRank A hA q).untopD 0) t)

end FellLowerBounds

section GroupDimensions

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- For an irreducible unitary representation of a topological group, [the dimension
assigned to its class in the unitary dual equals the dimension of its Hilbert space](goal). -/
lemma groupDimension_mk (π : GroupIrreducibleRepresentation G) :
    groupDimension G (Quotient.mk _ π) =
      HilbertRepresentation.hilbertDimension π.1.H := by
  have hrel := @Quotient.exact _ (irreducibleGroupRepresentationSetoid G)
    (Quotient.out (Quotient.mk _ π)) π (Quotient.out_eq (Quotient.mk _ π))
  change GroupRepresentationUnitaryEquivalent G
    (Quotient.out (Quotient.mk _ π)).1 π.1 at hrel
  obtain ⟨U, _⟩ := hrel
  exact hilbertDimension_eq_of_linearEquiv U.toLinearEquiv

/-- For a finite-dimensional irreducible unitary representation of a topological group,
[the natural weight of its class in the unitary dual equals its complex dimension](goal). -/
lemma groupNaturalWeight_mk (π : GroupIrreducibleRepresentation G)
    [FiniteDimensional ℂ π.1.H] :
    groupNaturalWeight G (Quotient.mk _ π) = Module.finrank ℂ π.1.H := by
  classical
  unfold groupNaturalWeight
  rw [groupDimension_mk G π]
  simp only [HilbertRepresentation.hilbertDimension,
    if_pos (inferInstance : FiniteDimensional ℂ π.1.H), ENat.toNat_natCast]

/-- If a locally compact Hausdorff topological group [has a discrete unitary dual](hyp:hdisc),
then [its Pedersen rank is at most omega, the first infinite ordinal](goal). -/
lemma groupPedersenRank_le_omega_of_discreteDual
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (hdisc : DiscreteTopology (UnitaryDual G)) : groupPedersenRank G ≤ omega0 := by
  have := hdisc
  exact discrete_spaceRank_le_omega (groupNaturalWeight G)

end GroupDimensions

/-- For each natural-number degree, [the natural weight of the corresponding concrete
irreducible representation class of SU(2) equals the degree plus one](goal). -/
lemma su2IrreducibleRepresentation_weight (d : ℕ) :
    groupNaturalWeight SpecialUnitaryTwo (Quotient.mk _ (su2IrreducibleRepresentation d)) =
      d + 1 := by
  have hfd : FiniteDimensional ℂ (su2IrreducibleRepresentation d).1.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin (d + 1)))
    infer_instance
  have := hfd
  rw [groupNaturalWeight_mk, su2IrreducibleRepresentation_finrank]

/-- For every natural-number bound, [there is a class in the unitary dual of SU(2) whose
natural dimension weight exceeds that bound](goal). -/
lemma su2_groupNaturalWeight_unbounded (n : ℕ) :
    ∃ t : UnitaryDual SpecialUnitaryTwo, n < groupNaturalWeight SpecialUnitaryTwo t := by
  refine ⟨Quotient.mk _ (su2IrreducibleRepresentation n), ?_⟩
  rw [su2IrreducibleRepresentation_weight]
  omega

/-- If [the unitary dual of SU(2) is discrete](hyp:hdisc), then [the Pedersen rank of SU(2)
equals omega, the first infinite ordinal](goal). -/
theorem su2_pedersenRank_of_discreteDual
    (hdisc : DiscreteTopology (UnitaryDual SpecialUnitaryTwo)) :
    groupPedersenRank SpecialUnitaryTwo = (omega0 : Ordinal.{1}) := by
  have := hdisc
  exact discrete_spaceRank_eq_omega_of_unbounded
    (groupNaturalWeight SpecialUnitaryTwo) su2_groupNaturalWeight_unbounded


section DiscreteFellRanks

variable (A : Type u) [NonUnitalCStarAlgebra A]

/-- If a C-star algebra [is separable and Type I](hyp:hA), [all its irreducible
representations are finite-dimensional](hyp:hpre), and its representation dual is discrete,
then [its Fell rank at every point of that dual equals one](goal). -/
lemma pointFellRank_eq_one_of_discreteDual (hA : Assumptions.pin_26 A)
    (hpre : IsPreliminaryAlgebra A) [DiscreteTopology (AlgebraDual.{u, u} A)]
    (t : AlgebraDual.{u, u} A) : pointFellRank A hA t = 1 := by
  classical
  let hP : Assumptions.f_le_p_algebra A := ⟨hA.1, hpre⟩
  have hUpper : pointFellRank A hA t ≤
      ((pedersenWeight A hP t : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    simpa only [discrete_pointRank_eq_weight] using
      (fellRank_le_pedersenRank A hP hA).1 t
  have hSections : Nonempty (PositiveLocalSection A t) := by
    by_contra hs
    rw [pointFellRank, ordinalInfimum, if_neg hs] at hUpper
    exact (not_le_of_gt
      (WithTop.coe_lt_top (pedersenWeight A hP t : Ordinal.{u + 1}))) hUpper
  obtain ⟨α, hα⟩ := fellRank_eq_omega_mul_add_one A hA t hSections hA
  have hαzero : α = 0 := by
    by_contra ha
    have hpos : (0 : Ordinal.{u + 1}) < α := bot_lt_iff_ne_bot.mpr ha
    have hOne : (1 : Ordinal.{u + 1}) ≤ α := by
      simpa only [zero_add] using (Order.add_one_le_iff.mpr hpos)
    have hω : omega0 ≤ omega0 * α + 1 := by
      calc
        omega0 = omega0 * 1 := (mul_one _).symm
        _ ≤ omega0 * α := mul_le_mul_right hOne omega0
        _ ≤ omega0 * α + 1 := le_add_right le_rfl
    rw [hα] at hUpper
    have hFinite : omega0 * α + 1 ≤ (pedersenWeight A hP t : Ordinal.{u + 1}) :=
      WithTop.coe_le_coe.mp hUpper
    exact (not_le_of_gt (Ordinal.natCast_lt_omega0 _)) (hω.trans hFinite)
  simpa only [hαzero, mul_zero, zero_add, WithTop.coe_one] using hα

/-- If a C-star algebra [is separable and Type I](hyp:hA), [all its irreducible
representations are finite-dimensional](hyp:hpre), and its representation dual is nonempty
and discrete, then [its global Fell rank equals one](goal). -/
lemma algebraFellRank_eq_one_of_discreteDual (hA : Assumptions.pin_26 A)
    (hpre : IsPreliminaryAlgebra A) [DiscreteTopology (AlgebraDual.{u, u} A)]
    [Nonempty (AlgebraDual.{u, u} A)] : algebraFellRank A hA = 1 := by
  classical
  have hpoint (t : AlgebraDual.{u, u} A) : pointFellRank A hA t = 1 :=
    pointFellRank_eq_one_of_discreteDual A hA hpre t
  have hNoTop : ¬ ∃ t : AlgebraDual.{u, u} A, pointFellRank A hA t = ⊤ := by
    rintro ⟨t, ht⟩
    rw [hpoint t] at ht
    exact (by simp : (1 : WithTop Ordinal.{u + 1}) ≠ ⊤) ht
  have hvalues :
      (fun t : AlgebraDual.{u, u} A ↦ (pointFellRank A hA t).untopD 0) =
        fun _ : AlgebraDual.{u, u} A ↦ (1 : Ordinal.{u + 1}) := by
    funext t
    rw [hpoint t]
    rfl
  unfold algebraFellRank
  rw [if_neg hNoTop, hvalues]
  simp only [ciSup_const, WithTop.coe_one]

end DiscreteFellRanks

section DiscreteGroupFellRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- If a locally compact Hausdorff topological group's [full group C-star algebra is
separable and Type I](hyp:hA), [every irreducible unitary representation is
finite-dimensional](hyp:hMoore), and its unitary dual [is discrete](hyp:hdisc) and
[is nonempty](hyp:hne), then [the group's Fell rank equals one](goal). -/
lemma groupFellRank_eq_one_of_discreteDual (hA : Assumptions.pin_26 (GroupAlgebra G))
    (hMoore : IsMooreGroup G) (hdisc : DiscreteTopology (UnitaryDual G))
    (hne : Nonempty (UnitaryDual G)) : groupFellRank G hA = 1 := by
  classical
  have := hdisc
  obtain ⟨e, _⟩ := groupAlgebraDualEquivalence_exists G
  have hdisA : DiscreteTopology (AlgebraDual (GroupAlgebra G)) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro t
    have hU : IsOpen ({e.symm t} : Set (UnitaryDual G)) := isOpen_discrete _
    simpa only [Set.image_singleton, e.apply_symm_apply] using e.isOpenMap _ hU
  have := hdisA
  have hneA : Nonempty (AlgebraDual (GroupAlgebra G)) := by
    obtain ⟨t⟩ := hne
    exact ⟨e t⟩
  have := hneA
  exact algebraFellRank_eq_one_of_discreteDual (GroupAlgebra G) hA
    (groupAlgebra_preliminary G hMoore)

end DiscreteGroupFellRanks

/-- [The unitary dual of SU(2) is nonempty](goal), as witnessed by its degree-zero
representation. -/
lemma su2_unitaryDual_nonempty : Nonempty (UnitaryDual SpecialUnitaryTwo) :=
  ⟨Quotient.mk _ (su2IrreducibleRepresentation 0)⟩

-- keep: Preserve su2_fellRank_of_moore_discreteDual as an independent law or endpoint of the draft's concrete CompactRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If [every irreducible unitary representation of SU(2) is finite-dimensional](hyp:hMoore),
[its unitary dual is discrete](hyp:hdisc), and [its full group C-star algebra is separable
and Type I](hyp:hA), then [the Fell rank of SU(2) equals one](goal). -/
theorem su2_fellRank_of_moore_discreteDual
    (hMoore : IsMooreGroup SpecialUnitaryTwo)
    (hdisc : DiscreteTopology (UnitaryDual SpecialUnitaryTwo))
    (hA : Assumptions.pin_26 (GroupAlgebra SpecialUnitaryTwo)) :
    groupFellRank SpecialUnitaryTwo hA = 1 :=
  groupFellRank_eq_one_of_discreteDual SpecialUnitaryTwo hA hMoore hdisc
    su2_unitaryDual_nonempty



section CompactConsequences

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- For [a topological group](hyp:G), the [trivial irreducible unitary representation](goal)
uses [a one-dimensional complex Euclidean space](step:1) and [the action in which every
group element acts as the identity](step:2). -/
noncomputable def trivialGroupIrreducible : GroupIrreducibleRepresentation G := by
  let H := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let π : GroupUnitaryRepresentation G :=
    { H := H
      op := fun _ ↦ 1
      map_one := rfl
      map_mul := by intro g h; simp
      isUnitary := by intro g; simp
      stronglyContinuous := fun _ ↦ continuous_const }
  refine ⟨π, ?_⟩
  change Nontrivial H ∧ _
  refine ⟨inferInstance, ?_⟩
  intro W _ _
  have : IsSimpleModule ℂ H := isSimpleModule_iff_finrank_eq_one.mpr (by simp [H])
  exact eq_bot_or_eq_top W

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- [Every topological group has a nonempty unitary dual](goal), as witnessed by its
trivial one-dimensional representation. -/
lemma unitaryDual_nonempty : Nonempty (UnitaryDual G) :=
  ⟨Quotient.mk _ (trivialGroupIrreducible G)⟩

-- keep: Preserve compactGroup_pedersenRank_le_omega as an independent law or endpoint of the draft's concrete CompactRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For a compact Hausdorff topological group, [the Pedersen rank is at most omega,
the first infinite ordinal](goal). -/
theorem compactGroup_pedersenRank_le_omega [CompactSpace G] :
    groupPedersenRank G ≤ omega0 :=
  groupPedersenRank_le_omega_of_discreteDual G (compactDual_discrete G)

/-- For a second-countable compact Hausdorff topological group, [the full group C-star
algebra is separable and Type I](goal). -/
lemma compactGroup_rankDomain [CompactSpace G] [SecondCountableTopology G] :
    Assumptions.pin_26 (GroupAlgebra G) :=
  groupPin26_of_moore G inferInstance (compactGroup_isMoore G)

/-- If a compact Hausdorff topological group's [full group C-star algebra is separable
and Type I](hyp:hA), then [the group's Fell rank equals one](goal). -/
theorem compactGroup_fellRank [CompactSpace G]
    (hA : Assumptions.pin_26 (GroupAlgebra G)) : groupFellRank G hA = 1 :=
  groupFellRank_eq_one_of_discreteDual G hA (compactGroup_isMoore G)
    (compactDual_discrete G) (unitaryDual_nonempty G)

end CompactConsequences

/-- The special unitary matrix group inherits second countability from four complex entries. -/
instance specialUnitaryTwoSecondCountable : SecondCountableTopology SpecialUnitaryTwo := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact TopologicalSpace.secondCountableTopology_induced SpecialUnitaryTwo
    (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val

/-- [The Pedersen rank of SU(2) equals omega, the first infinite ordinal](goal). -/
theorem su2_pedersenRank : groupPedersenRank SpecialUnitaryTwo = (omega0 : Ordinal.{1}) :=
  su2_pedersenRank_of_discreteDual (compactDual_discrete SpecialUnitaryTwo)

/-- [The Fell rank of SU(2), using the separable Type I structure of its full group
C-star algebra, equals one](goal). -/
theorem su2_fellRank :
    groupFellRank SpecialUnitaryTwo (compactGroup_rankDomain SpecialUnitaryTwo) = 1 :=
  compactGroup_fellRank SpecialUnitaryTwo (compactGroup_rankDomain SpecialUnitaryTwo)

-- keep: Preserve su2_rankPair as an independent law or endpoint of the draft's concrete CompactRanks model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [SU(2) has Fell rank one and Pedersen rank omega, the first infinite ordinal](goal). -/
theorem su2_rankPair :
    groupFellRank SpecialUnitaryTwo (compactGroup_rankDomain SpecialUnitaryTwo) = 1 ∧
      groupPedersenRank SpecialUnitaryTwo = (omega0 : Ordinal.{1}) :=
  ⟨su2_fellRank, su2_pedersenRank⟩

end Papers.PedersenFellMooreRanks

