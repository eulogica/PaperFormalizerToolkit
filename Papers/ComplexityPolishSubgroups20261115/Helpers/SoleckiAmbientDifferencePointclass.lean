module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The relative difference upper bound transfers to the displayed
ambient bound. Failure of both ambient additive and multiplicative
classes at that rank excludes its dual difference class. -/
theorem exactDifference_ambient_of_relative_differencePiTwo
    (H : PolishSubgroup G) (a : CountableOrdinal)
    (hD : let S := soleckiStage H a
      @IsDifferencePi S.subgroup S.topology 2 (soleckiSourceSlice H a : Set S.subgroup))
    (hPi : ¬ IsPi G (1 + a.val + 1) (H.subgroup : Set G))
    (hSi : ¬ IsSigma G (1 + a.val + 1) (H.subgroup : Set G)) :
    IsDifferencePi G (1 + a.val + 1) (H.subgroup : Set G) ∧
      ¬ IsDifferencePi G (1 + a.val + 1) (H.subgroup : Set G)ᶜ := by
  constructor
  · have hUp := (unrelativize_subgroup H a (soleckiSourceSlice H a)).2.1 hD
    rwa [soleckiSourceSlice_image H a] at hUp
  · intro hDual
    let b := (CountableOrdinal.one.add a).succ
    have hb : 1 ≤ b.val := le_self_add.trans (lt_add_one _).le
    exact (H.dualDifference_collapse b hb hDual).elim hPi hSi

/-- An exact relative second difference class inside the actual
predecessor remains exact after transferring to the ambient group. -/
theorem exactDifference_ambient_of_relative_exactDifferencePiTwo
    (H : PolishSubgroup G) (a : CountableOrdinal)
    (hD : let S := soleckiStage H a
      @IsDifferencePi S.subgroup S.topology 2 (soleckiSourceSlice H a : Set S.subgroup))
    (hPi : let S := soleckiStage H a
      ¬ @IsPi S.subgroup S.topology 2 (soleckiSourceSlice H a : Set S.subgroup))
    (hSi : let S := soleckiStage H a
      ¬ @IsSigma S.subgroup S.topology 2 (soleckiSourceSlice H a : Set S.subgroup)) :
    IsDifferencePi G (1 + a.val + 1) (H.subgroup : Set G) ∧
      ¬ IsDifferencePi G (1 + a.val + 1) (H.subgroup : Set G)ᶜ := by
  have ht := corollary_relativize H a CountableOrdinal.one H.subgroup le_rfl H.borel_carrier
  have hOne : CountableOrdinal.one.val = 1 := rfl
  apply exactDifference_ambient_of_relative_differencePiTwo H a hD
  · intro h
    apply hPi
    have hR := ht.2.1 (by simpa only [hOne] using h)
    simpa only [hOne, one_add_one_eq_two, soleckiSourceSlice, Subgroup.coe_comap] using hR
  · intro h
    apply hSi
    have hR := ht.1 (by simpa only [hOne] using h)
    simpa only [hOne, one_add_one_eq_two, soleckiSourceSlice, Subgroup.coe_comap] using hR

end Papers.ComplexityPolishSubgroups20261115
