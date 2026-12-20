module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace Order
open scoped Ordinal

namespace BorelHierarchy

variable {X : Type*} [TopologicalSpace X]

/-- A finite intersection preserves any positive multiplicative level, including limits. -/
theorem IsPi.inter_of_pos {r : Ordinal.{0}} {A B : Set X} (hr : 0 < r)
    (hA : IsPi X r A) (hB : IsPi X r B) : IsPi X r (A ∩ B) := by
  by_cases hr1 : r = 1
  · subst r
    exact (isPi_one_iff X).mpr (((isPi_one_iff X).mp hA).inter ((isPi_one_iff X).mp hB))
  have hrGt : 1 < r := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr (ne_of_gt hr)) (Ne.symm hr1)
  obtain ⟨F, p, hp, hF⟩ := IsSigma.exists_iUnion_lowerPi hrGt hA
  obtain ⟨D, q, hq, hD⟩ := IsSigma.exists_iUnion_lowerPi hrGt hB
  change IsSigma X r (A ∩ B)ᶜ
  rw [compl_inter, hF, hD]
  have he : (⋃ n, F n) ∪ (⋃ n, D n) = ⋃ i : ℕ ⊕ ℕ, Sum.elim F D i := by
    ext x
    simp only [mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  rw [he]
  apply IsSigma.iUnion_lowerPi hr (Sum.elim F D) (Sum.elim p q)
  rintro (n | n)
  · exact hp n
  · exact hq n

end BorelHierarchy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The three relative-to-ambient bounds for subgroups of an actual Solecki stage. -/
-- @node: lem:lemma-unrelativize-subgroup
theorem unrelativize_subgroup (H : PolishSubgroup G) (a : CountableOrdinal) :
    let S := soleckiStage H a
    letI : TopologicalSpace S.subgroup := S.topology
    ∀ L : Subgroup S.subgroup,
      let B := S.subgroup.subtype '' (L : Set S.subgroup)
      (BorelHierarchy.IsPi S.subgroup 3 (L : Set S.subgroup) →
        BorelHierarchy.IsPi G (1 + a.val + 2) B) ∧
      (BorelHierarchy.IsDifferencePi S.subgroup 2 (L : Set S.subgroup) →
        BorelHierarchy.IsDifferencePi G (1 + a.val + 1) B) ∧
      (a.val = 0 ∨ IsSuccLimit a.val → BorelHierarchy.IsSigma S.subgroup 2 (L : Set S.subgroup) →
        BorelHierarchy.IsSigma G (1 + a.val + 1) B) := by
  let S := soleckiStage H a
  let : TopologicalSpace S.subgroup := S.topology
  let : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let r : Ordinal.{0} := 1 + a.val
  have hr : 0 < r := zero_lt_one.trans_le le_self_add
  have hr1 : 0 < r + 1 := hr.trans (lt_add_one _)
  have hr2 : r + 1 ≤ r + 2 := (add_le_add_iff_left r).mpr (by norm_num)
  have hStage : BorelHierarchy.IsPi G (r + 1) (S.subgroup : Set G) :=
    (soleckiStage_isLeast_cumulative_and_pi H a).2.1.2
  have hImage {A : Set S.subgroup} {B : Set G} (hEq : S.subgroup.subtype ⁻¹' B = A) :
      S.subgroup.subtype '' A = (S.subgroup : Set G) ∩ B := by
    have hRange : range (S.subgroup.subtype : S.subgroup → G) = (S.subgroup : Set G) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact z.property
      · exact fun hx ↦ ⟨⟨x, hx⟩, rfl⟩
    rw [← hEq, image_preimage_eq_inter_range, hRange, inter_comm]
  let one := CountableOrdinal.one
  let two := CountableOrdinal.succ one
  have hOne : one.val = 1 := rfl
  have hTwo : two.val = 2 := by simp [two, hOne, one_add_one_eq_two]
  have h12 : (1 : Ordinal.{0}) + 1 = 2 := one_add_one_eq_two
  have h13 : (1 : Ordinal.{0}) + 2 = 3 := by norm_num
  dsimp only
  intro L
  refine ⟨?_, ?_, ?_⟩
  · intro hL
    obtain ⟨D, hD, hEq⟩ := (unrelativize H a two).2 (L : Set S.subgroup)
      (by simpa only [hTwo, h13] using hL)
    rw [hImage hEq]
    exact (hStage.mono hr1 hr2).inter_of_pos (hr1.trans_le hr2) (by simpa only [hTwo] using hD)
  · rintro ⟨B, C, hB, hC, hEq⟩
    obtain ⟨D, hD, hDB⟩ := (unrelativize H a one).2 B (by simpa only [hOne, h12] using hB)
    obtain ⟨E, hE, hEC⟩ := (unrelativize H a one).2 C (by simpa only [hOne, h12] using hC)
    have hPre : S.subgroup.subtype ⁻¹' (D \ E) = (L : Set S.subgroup) := by
      rw [preimage_sdiff, hDB, hEC, ← hEq]
    refine ⟨(S.subgroup : Set G) ∩ D, E, ?_, ?_, ?_⟩
    · exact hStage.inter_of_pos hr1 (by simpa only [hOne] using hD)
    · simpa only [hOne] using hE
    · rw [hImage hPre]
      ext x
      change (x ∈ S.subgroup ∧ x ∈ D ∧ x ∉ E) ↔ (x ∈ S.subgroup ∧ x ∈ D) ∧ x ∉ E
      exact and_assoc.symm
  · intro ha hL
    have hSharp : BorelHierarchy.IsPi G r (S.subgroup : Set G) := by
      rcases ha with hZero | hLimit
      · let z : CountableOrdinal := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
        have he : a = z := Subtype.ext hZero
        change BorelHierarchy.IsPi G (1 + a.val) ((soleckiStage H a).subgroup : Set G)
        rw [he]
        simpa only [z, add_zero] using soleckiStage_zero_isPi_one H
      · exact soleckiStage_limit_isPi_of_earlier H a hLimit
          (fun b _ ↦ (soleckiStage_isLeast_cumulative_and_pi H b).2.1.2)
    obtain ⟨D, hD, hEq⟩ := (unrelativize H a one).1 (L : Set S.subgroup)
      (by simpa only [hOne, h12] using hL)
    have hD' : BorelHierarchy.IsPi G (r + 1) Dᶜ := by
      simpa only [BorelHierarchy.IsPi, compl_compl, hOne] using hD
    obtain ⟨F, hF, hFE⟩ := hD'.exists_iInter_isSigma hr
    have hDUnion : D = ⋃ n, (F n)ᶜ := by
      simpa only [compl_compl, compl_iInter] using congrArg (fun C : Set G ↦ Cᶜ) hFE
    rw [hImage hEq, hDUnion, inter_iUnion]
    exact BorelHierarchy.IsSigma.lowerUnion (fun _ ↦ r)
      (fun n ↦ (S.subgroup : Set G) ∩ (F n)ᶜ) (fun _ ↦ ⟨hr, lt_add_one _⟩)
      (fun n ↦ hSharp.inter_of_pos hr (by simpa only [BorelHierarchy.IsPi, compl_compl] using hF n))

end Papers.ComplexityPolishSubgroups20261115
