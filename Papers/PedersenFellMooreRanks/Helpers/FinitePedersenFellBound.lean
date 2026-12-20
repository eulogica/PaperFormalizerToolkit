module
public import Papers.PedersenFellMooreRanks.Helpers.SmallPedersenFellRank

/-! # 
Finite Pedersen thresholds bound the Fell rank

These paper-owned helpers retain the concrete second-family action and introduce no axioms.
-/

@[expose] public section
noncomputable section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
variable {A : Type u} [NonUnitalCStarAlgebra A]

private lemma algebraFellRank_le_of_pointwise_bound (hA : Assumptions.pin_26 A)
    (β : Ordinal.{u + 1})
    (h : ∀ t : AlgebraDual A, pointFellRank A hA t ≤ (β : WithTop Ordinal.{u + 1})) :
    algebraFellRank A hA ≤ (β : WithTop Ordinal.{u + 1}) := by
  have hnoTop : ¬ ∃ t : AlgebraDual A, pointFellRank A hA t = ⊤ := by
    rintro ⟨t, ht⟩
    exact (not_le_of_gt (WithTop.coe_lt_top β)) (ht ▸ h t)
  unfold algebraFellRank
  rw [if_neg hnoTop]
  apply WithTop.coe_le_coe.mpr
  apply Ordinal.iSup_le
  intro t
  cases hp : pointFellRank A hA t with
  | top => exact False.elim (hnoTop ⟨t, hp⟩)
  | coe α =>
    have ht := h t
    rw [hp] at ht
    simpa only [WithTop.untopD_coe] using (WithTop.coe_le_coe.mp ht)

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- If [G is a Moore group](hyp:hMoore), [its group algebra is separable and of Type I](hyp:hA),
and [its Pedersen rank is less than ω times (M + 1)](hyp:hP), then [its Fell rank is at most
ω times M plus one](goal). -/
lemma groupFellRank_le_of_pedersenRank_lt_finite_limit
    (hMoore : IsMooreGroup G) (hA : Assumptions.pin_26 (GroupAlgebra G)) (M : ℕ)
    (hP : groupPedersenRank G < omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1})) :
    groupFellRank G hA ≤ ((omega0 * (M : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
      WithTop Ordinal.{u + 1}) := by
  classical
  let hPre : Assumptions.f_le_p_algebra (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G inferInstance, groupAlgebra_preliminary G hMoore⟩
  have hT7 := fellRank_le_pedersenRank (GroupAlgebra G) hPre hA
  have hPAlg : spaceRank (pedersenWeight (GroupAlgebra G) hPre) <
      omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) :=
    (groupPedersenRank_eq_algebraPedersenRank G hPre).symm.le.trans_lt hP
  have hbound (t : AlgebraDual (GroupAlgebra G)) : pointFellRank (GroupAlgebra G) hA t <
      ((omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) : Ordinal.{u + 1}) : WithTop Ordinal.{u + 1}) := by
    apply (hT7.1 t).trans_lt
    apply WithTop.coe_lt_coe.mpr
    exact (Ordinal.le_iSup (pointRank (pedersenWeight (GroupAlgebra G) hPre)) t).trans_lt hPAlg
  change algebraFellRank (GroupAlgebra G) hA ≤ _
  apply algebraFellRank_le_of_pointwise_bound
  intro t
  have hSections : Nonempty (PositiveLocalSection (GroupAlgebra G) t) := by
    by_contra hs
    have hb := hbound t
    rw [pointFellRank, ordinalInfimum, if_neg hs] at hb
    exact (not_lt_of_ge (le_top : (_ : WithTop Ordinal.{u + 1}) ≤ ⊤)) hb
  obtain ⟨α, hα⟩ := fellRank_eq_omega_mul_add_one (GroupAlgebra G) hA t hSections hA
  have hαlim : omega0 * α + 1 < omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) :=
    WithTop.coe_lt_coe.mp (hα ▸ hbound t)
  have hαlt : α < ((M + 1 : ℕ) : Ordinal.{u + 1}) :=
    (mul_lt_mul_iff_right₀ omega0_pos).mp (le_self_add.trans_lt hαlim)
  have hαle : α ≤ (M : Ordinal.{u + 1}) :=
    Order.lt_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hαlt)
  rw [hα]
  exact WithTop.coe_le_coe.mpr (add_le_add (mul_le_mul_right hαle omega0) le_rfl)

/-- If [G is a Moore group](hyp:hMoore), [its group algebra is separable and of Type I](hyp:hA),
and [its Pedersen rank is at most ω times (M + 1) plus one](hyp:hP), then [its Fell rank is
at most ω times M plus one](goal). -/
lemma groupFellRank_le_of_pedersenRank_le_finite_successor
    (hMoore : IsMooreGroup G) (hA : Assumptions.pin_26 (GroupAlgebra G)) (M : ℕ)
    (hP : groupPedersenRank G ≤ omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1) :
    groupFellRank G hA ≤ ((omega0 * (M : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
      WithTop Ordinal.{u + 1}) := by
  classical
  let hPre : Assumptions.f_le_p_algebra (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G inferInstance, groupAlgebra_preliminary G hMoore⟩
  have hT7 := fellRank_le_pedersenRank (GroupAlgebra G) hPre hA
  have hPAlg : spaceRank (pedersenWeight (GroupAlgebra G) hPre) ≤
      omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 :=
    (groupPedersenRank_eq_algebraPedersenRank G hPre).symm.le.trans hP
  have hglobal : algebraFellRank (GroupAlgebra G) hA ≤
      ((omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
    apply hT7.2.trans
    exact WithTop.coe_le_coe.mpr hPAlg
  have hbound (t : AlgebraDual (GroupAlgebra G)) : pointFellRank (GroupAlgebra G) hA t ≤
      ((omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
    apply (hT7.1 t).trans
    apply WithTop.coe_le_coe.mpr
    exact (Ordinal.le_iSup (pointRank (pedersenWeight (GroupAlgebra G) hPre)) t).trans hPAlg
  have hnoTop : ¬ ∃ t : AlgebraDual (GroupAlgebra G), pointFellRank (GroupAlgebra G) hA t = ⊤ := by
    rintro ⟨t, ht⟩
    exact (not_le_of_gt (WithTop.coe_lt_top _)) (ht ▸ hbound t)
  change algebraFellRank (GroupAlgebra G) hA ≤ _
  apply algebraFellRank_le_of_pointwise_bound
  intro t
  have hSections : Nonempty (PositiveLocalSection (GroupAlgebra G) t) := by
    by_contra hs
    have hb := hbound t
    rw [pointFellRank, ordinalInfimum, if_neg hs] at hb
    exact (not_le_of_gt (WithTop.coe_lt_top _)) hb
  obtain ⟨α, hα⟩ := fellRank_eq_omega_mul_add_one (GroupAlgebra G) hA t hSections hA
  by_cases hαle : α ≤ (M : Ordinal.{u + 1})
  · rw [hα]
    exact WithTop.coe_le_coe.mpr (add_le_add (mul_le_mul_right hαle omega0) le_rfl)
  have hαlower : ((M + 1 : ℕ) : Ordinal.{u + 1}) ≤ α := by
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt (lt_of_not_ge hαle)
  have hmul : omega0 * α ≤ omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) := by
    apply (Ordinal.add_le_add_iff_right 1).mp
    simpa only [Nat.cast_one] using WithTop.coe_le_coe.mp (hα ▸ hbound t)
  have hαupper : α ≤ ((M + 1 : ℕ) : Ordinal.{u + 1}) :=
    (mul_le_mul_iff_right₀ omega0_pos).mp hmul
  have hαeq : α = ((M + 1 : ℕ) : Ordinal.{u + 1}) := le_antisymm hαupper hαlower
  have hpointBig : pointFellRank (GroupAlgebra G) hA t =
      ((omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
    simpa only [hαeq] using hα
  have hglobalBig : algebraFellRank (GroupAlgebra G) hA =
      ((omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 : Ordinal.{u + 1}) :
        WithTop Ordinal.{u + 1}) := by
    apply le_antisymm hglobal
    unfold algebraFellRank
    rw [if_neg hnoTop]
    apply WithTop.coe_le_coe.mpr
    have hi := Ordinal.le_iSup (fun q : AlgebraDual (GroupAlgebra G) ↦
      (pointFellRank (GroupAlgebra G) hA q).untopD 0) t
    simpa only [hpointBig, WithTop.untopD_coe] using hi
  have hLower := pedersenRank_lower_bound_of_fellRank G (M + 1)
    ⟨inferInstance, hMoore, hA, by simpa only [groupFellRank] using hglobalBig⟩
  have htail : (1 : Ordinal.{u + 1}) < ((M + 1 + 1 : ℕ) : Ordinal.{u + 1}) := by
    exact_mod_cast (show 1 < M + 1 + 1 by omega)
  have hbad : omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + ((M + 1 + 1 : ℕ) : Ordinal.{u + 1}) ≤
      omega0 * ((M + 1 : ℕ) : Ordinal.{u + 1}) + 1 := hLower.trans hP
  exact ((not_le_of_gt ((add_lt_add_iff_left _).mpr htail)) hbad).elim

end Papers.PedersenFellMooreRanks


