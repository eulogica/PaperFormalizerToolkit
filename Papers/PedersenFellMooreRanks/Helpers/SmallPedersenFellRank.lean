module
public import Papers.PedersenFellMooreRanks.T2
public import Papers.PedersenFellMooreRanks.T10
public import Papers.PedersenFellMooreRanks.Helpers.ProductTrivial

/-! # Fell rank below the first Pedersen successor threshold

For a second-countable Moore group with Pedersen rank at most omega plus one,
the pointwise Fell-rank form and comparison bound allow only one or omega plus one.
If a point attained omega plus one, so would the global supremum, and the proved
M=1 Pedersen constraint would force Pedersen rank at least omega plus two.
Thus every point has Fell rank one; the group dual is nonempty by its trivial character.
-/
@[expose] public section
universe u
namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
open scoped Topology
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For a locally compact Hausdorff topological group, if [its group algebra satisfies the
assumptions for comparing Fell and Pedersen ranks](hyp:hA), then [the group's Pedersen rank
equals the Pedersen rank of its group algebra](goal). -/
lemma groupPedersenRank_eq_algebraPedersenRank
    (hA : Assumptions.f_le_p_algebra (GroupAlgebra G)) :
    groupPedersenRank G = spaceRank (pedersenWeight (GroupAlgebra G) hA) := by
  obtain ⟨e, he⟩ := groupAlgebraDualEquivalence_exists G
  have hdim (t : UnitaryDual G) :
      groupDimension G t = algebraDimension (GroupAlgebra G) (e t) := by
    let π : GroupIrreducibleRepresentation G := Quotient.out t
    obtain ⟨hπ, hclass⟩ := he π
    let πA : IrreducibleHilbertRepresentation (GroupAlgebra G) :=
      ⟨groupIntegratedRepresentation G π.1, hπ⟩
    have hclass' : e t = Quotient.mk _ πA := by
      rw [← Quotient.out_eq t]
      exact hclass
    calc
      groupDimension G t = HilbertRepresentation.hilbertDimension π.1.H := rfl
      _ = algebraDimension (GroupAlgebra G) (Quotient.mk _ πA) := by
        change HilbertRepresentation.hilbertDimension πA.1.H = _
        exact (algebraDimension_eq (GroupAlgebra G) πA).symm
      _ = algebraDimension (GroupAlgebra G) (e t) := congrArg _ hclass'.symm
  have hweight : groupNaturalWeight G =
      fun t ↦ pedersenWeight (GroupAlgebra G) hA (e t) := by
    funext t
    unfold groupNaturalWeight pedersenWeight naturalAlgebraDimension
    rw [hdim t]
  change spaceRank (groupNaturalWeight G) = _
  rw [hweight]
  exact spaceRank_homeomorph e (pedersenWeight (GroupAlgebra G) hA)

/-- For a second-countable locally compact Hausdorff group, if [every irreducible unitary
representation is finite dimensional](hyp:hMoore), [the group algebra satisfies the
Pinzari rank assumptions](hyp:hA), and [the Pedersen rank is at most omega plus one](hyp:hP),
then [the Fell rank is one](goal). -/
lemma groupFellRank_eq_one_of_pedersenRank_le_omega_add_one
    [SecondCountableTopology G] (hMoore : IsMooreGroup G)
    (hA : Assumptions.pin_26 (GroupAlgebra G))
    (hP : groupPedersenRank G ≤ omega0 + 1) : groupFellRank G hA = 1 := by
  classical
  let hPre : Assumptions.f_le_p_algebra (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G inferInstance, groupAlgebra_preliminary G hMoore⟩
  have hT7 := fellRank_le_pedersenRank (GroupAlgebra G) hPre hA
  have hPAlg : spaceRank (pedersenWeight (GroupAlgebra G) hPre) ≤ omega0 + 1 :=
    (groupPedersenRank_eq_algebraPedersenRank G hPre).symm.le.trans hP
  have hglobal : algebraFellRank (GroupAlgebra G) hA ≤
      ((omega0 + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    apply hT7.2.trans
    apply WithTop.coe_le_coe.mpr
    exact hPAlg
  have hbound (t : AlgebraDual (GroupAlgebra G)) : pointFellRank (GroupAlgebra G) hA t ≤
      ((omega0 + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    apply (hT7.1 t).trans
    apply WithTop.coe_le_coe.mpr
    exact (Ordinal.le_iSup (pointRank (pedersenWeight (GroupAlgebra G) hPre)) t).trans
      hPAlg
  have hNoTop : ¬ ∃ t : AlgebraDual (GroupAlgebra G), pointFellRank (GroupAlgebra G) hA t = ⊤ := by
    rintro ⟨t, ht⟩
    exact (not_le_of_gt (WithTop.coe_lt_top (omega0 + 1 : Ordinal.{u + 1}))) (ht ▸ hbound t)
  have hpoint (t : AlgebraDual (GroupAlgebra G)) : pointFellRank (GroupAlgebra G) hA t = 1 := by
    have hSections : Nonempty (PositiveLocalSection (GroupAlgebra G) t) := by
      by_contra hs
      have hb := hbound t
      rw [pointFellRank, ordinalInfimum, if_neg hs] at hb
      exact (not_le_of_gt (WithTop.coe_lt_top (omega0 + 1 : Ordinal.{u + 1}))) hb
    obtain ⟨α, hα⟩ := fellRank_eq_omega_mul_add_one (GroupAlgebra G) hA t hSections hA
    by_cases hαzero : α = 0
    · simpa only [hαzero, mul_zero, zero_add, WithTop.coe_one] using hα
    have hOne : (1 : Ordinal.{u + 1}) ≤ α := by
      simpa only [zero_add] using Order.add_one_le_of_lt (pos_iff_ne_zero.mpr hαzero)
    have hMul : omega0 * α ≤ omega0 := by
      apply (Ordinal.add_le_add_iff_right 1).mp
      simpa only [Nat.cast_one] using (WithTop.coe_le_coe.mp (hα.symm.le.trans (hbound t)))
    have hαle : α ≤ 1 := (mul_le_mul_iff_right₀ omega0_pos).mp (by simpa only [mul_one] using hMul)
    have hαone : α = 1 := le_antisymm hαle hOne
    have hpointBig : pointFellRank (GroupAlgebra G) hA t =
        ((omega0 + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
      simpa only [hαone, mul_one] using hα
    have hglobalBig : algebraFellRank (GroupAlgebra G) hA =
        ((omega0 + 1 : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
      apply le_antisymm hglobal
      unfold algebraFellRank
      rw [if_neg hNoTop]
      apply WithTop.coe_le_coe.mpr
      have hi := Ordinal.le_iSup (fun q : AlgebraDual (GroupAlgebra G) ↦
        (pointFellRank (GroupAlgebra G) hA q).untopD 0) t
      simpa only [hpointBig, WithTop.untopD_coe] using hi
    have hLower := pedersenRank_lower_bound_of_fellRank G 1
      ⟨inferInstance, hMoore, hA, by
        simpa only [groupFellRank, Nat.cast_one, mul_one] using hglobalBig⟩
    have hbad : (omega0 : Ordinal.{u + 1}) + 2 ≤ omega0 + 1 := by
      have hLower' : (omega0 : Ordinal.{u + 1}) + 2 ≤ groupPedersenRank G := by
        simpa using hLower
      exact hLower'.trans hP
    have hlt : (omega0 : Ordinal.{u + 1}) + 1 < omega0 + 2 := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact lt_add_one _
    exact ((not_le_of_gt hlt) hbad).elim
  have hvalues :
      (fun t : AlgebraDual (GroupAlgebra G) ↦ (pointFellRank (GroupAlgebra G) hA t).untopD 0) =
      fun _ : AlgebraDual (GroupAlgebra G) ↦ (1 : Ordinal.{u + 1}) := by
    funext t
    rw [hpoint t]
    rfl
  obtain ⟨e, _⟩ := groupAlgebraDualEquivalence_exists G
  let : Nonempty (AlgebraDual (GroupAlgebra G)) := ⟨e (Quotient.mk _ (productTrivialIrreducible G))⟩
  change algebraFellRank (GroupAlgebra G) hA = 1
  unfold algebraFellRank
  rw [if_neg hNoTop, hvalues]
  simp only [ciSup_const, WithTop.coe_one]

end Papers.PedersenFellMooreRanks
