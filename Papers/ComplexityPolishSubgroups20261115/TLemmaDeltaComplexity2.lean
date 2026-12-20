module

public import Papers.ComplexityPolishSubgroups20261115.TPropPi3Local
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Relativize both parts of the ambient Delta bound, use the precise local
difference criterion, and transfer the resulting difference bound back. -/
theorem difference_at_successor_of_delta_at_next (H : PolishSubgroup G) (a : CountableOrdinal)
    (h : IsDelta (1 + a.val + 2) (H.subgroup : Set G)) :
    IsDifferencePi G (1 + a.val + 1) (H.subgroup : Set G) := by
  let S := soleckiStage H a
  let _ : TopologicalSpace S.subgroup := S.topology
  let _ : IsTopologicalGroup S.subgroup := S.topologicalGroup
  let _ : PolishSpace S.subgroup := S.polish
  let N := H.inIntermediate S (soleckiStage_contains H a)
  let two := CountableOrdinal.one.succ
  have hTwo : two.val = 2 := one_add_one_eq_two
  have hOneTwo : (1 : Ordinal.{0}) + 2 = 3 := by norm_num
  have hRel := corollary_relativize H a two H.subgroup le_rfl H.borel_carrier
  have hRange : (N.subgroup : Set S.subgroup) = S.subgroup.subtype ⁻¹' (H.subgroup : Set G) :=
    Set.ext (H.mem_inIntermediate S (soleckiStage_contains H a))
  have hP : IsPi S.subgroup 3 (N.subgroup : Set S.subgroup) := by
    rw [hRange]
    simpa only [hTwo, hOneTwo] using hRel.2.1 (by simpa only [hTwo] using h.2)
  have hA : IsSigma S.subgroup 3 (N.subgroup : Set S.subgroup) := by
    rw [hRange]
    simpa only [hTwo, hOneTwo] using hRel.1 (by simpa only [hTwo] using h.1)
  obtain ⟨V, hV⟩ := (prop_pi3_local N hP).1
  have hD : IsDifferencePi S.subgroup 2 (N.subgroup : Set S.subgroup) :=
    ((prop_pi3_local N hP).2.1 V hV).out 0 1 |>.mp hA
  have hExact := (unrelativize_subgroup H a N.subgroup).2.1 hD
  have hImage : S.subgroup.subtype '' (N.subgroup : Set S.subgroup) =
      (H.subgroup : Set G) := by
    rw [hRange]
    exact soleckiSourceSlice_image H a
  rwa [hImage] at hExact

/-- Lemma 6.6 for a positive finite tail at a zero or limit base. -/
-- @node: lem:lemma-delta-complexity2
lemma delta_complexity2 (H : PolishSubgroup G) (a0 : CountableOrdinal)
    (_ha0 : a0.val = 0 ∨ IsSuccLimit a0.val) (n : ℕ) (hn : 1 ≤ n)
    (h : IsDelta (1 + a0.val + (n : Ordinal.{0}) + 1) (H.subgroup : Set G)) :
    IsDifferencePi G (1 + a0.val + (n : Ordinal.{0})) (H.subgroup : Set G) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let a := a0.add ⟨k, (Ordinal.natCast_lt_omega0 k).trans Ordinal.omega0_lt_omega_one⟩
  have ha : a.val = a0.val + (k : Ordinal.{0}) := rfl
  have hInput : IsDelta (1 + a.val + 2) (H.subgroup : Set G) := by
    simpa only [ha, Nat.cast_succ, add_assoc, one_add_one_eq_two] using h
  simpa only [ha, Nat.cast_succ, add_assoc] using difference_at_successor_of_delta_at_next H a hInput

end Papers.ComplexityPolishSubgroups20261115
