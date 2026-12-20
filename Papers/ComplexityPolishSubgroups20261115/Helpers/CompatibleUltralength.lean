module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Compatible ultralengths on non-Archimedean groups

A decreasing countable basis of open subgroups gives an ultralength by taking the
exponential of the negative of the first index whose subgroup omits the element.
In the reverse direction, the strict balls of an ultralength are open subgroups.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Filter Set Topology

/-- A separating ultralength whose strict balls at the identity give the original
neighborhood filter. In a topological group their left translates determine the topology. -/
structure CompatibleUltralength (G : Type*) [Group G] [TopologicalSpace G] where
  length : G → ℝ
  nonneg : ∀ x, 0 ≤ length x
  eq_zero_iff : ∀ x, length x = 0 ↔ x = 1
  inv_eq : ∀ x, length x⁻¹ = length x
  mul_le_max : ∀ x y, length (x * y) ≤ max (length x) (length y)
  nhds_one_basis : (𝓝 (1 : G)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ {x | length x < r})

namespace CompatibleUltralength

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (L : CompatibleUltralength G)

/-- The original topology has at each point the metric balls defined by the ultralength. -/
theorem nhds_basis (x : G) :
    (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ {y | L.length (x⁻¹ * y) < r}) := by
  have hmap : Filter.map (fun z : G ↦ x * z) (𝓝 (1 : G)) = 𝓝 x := by
    simpa only [Homeomorph.coe_mulLeft, mul_one] using (Homeomorph.mulLeft x).map_nhds_eq (1 : G)
  have himage (r : ℝ) : (fun z : G ↦ x * z) '' {z | L.length z < r} =
      {y | L.length (x⁻¹ * y) < r} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [mem_ofPred_eq, inv_mul_cancel_left] using hz
    · intro hy
      exact ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩
  simpa only [hmap, himage] using Filter.HasBasis.map (fun z : G ↦ x * z) L.nhds_one_basis

omit [IsTopologicalGroup G] in
theorem distance_triangle_max (x y z : G) :
    L.length (x⁻¹ * z) ≤ max (L.length (x⁻¹ * y)) (L.length (y⁻¹ * z)) := by
  simpa only [mul_assoc, mul_inv_cancel_left] using L.mul_le_max (x⁻¹ * y) (y⁻¹ * z)

/-- The ultralength defines a metric with definitionally the original group topology. -/
@[instance_reducible]
noncomputable def metricSpace : MetricSpace G :=
  MetricSpace.ofDistTopology (fun x y ↦ L.length (x⁻¹ * y))
    (fun x ↦ by rw [inv_mul_cancel, (L.eq_zero_iff 1).2 rfl])
    (fun x y ↦ by rw [← L.inv_eq (x⁻¹ * y), mul_inv_rev, inv_inv])
    (fun x y z ↦ (L.distance_triangle_max x y z).trans
      (max_le (le_add_of_nonneg_right (L.nonneg (y⁻¹ * z)))
        (le_add_of_nonneg_left (L.nonneg (x⁻¹ * y)))))
    (by
      intro s
      rw [isOpen_iff_mem_nhds]
      constructor
      · intro h x hx
        obtain ⟨ε, hε, hsub⟩ := (L.nhds_basis x).mem_iff.1 (h x hx)
        exact ⟨ε, hε, fun _ hy ↦ hsub hy⟩
      · intro h x hx
        obtain ⟨ε, hε, hsub⟩ := h x hx
        exact (L.nhds_basis x).mem_iff.2 ⟨ε, hε, fun _ hy ↦ hsub _ hy⟩)
    (fun _ _ hd ↦ inv_mul_eq_one.mp ((L.eq_zero_iff _).1 hd))

theorem metricSpace_topology : L.metricSpace.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace G) := rfl

theorem metricSpace_isUltrametric : @IsUltrametricDist G L.metricSpace.toDist := by
  let : MetricSpace G := L.metricSpace
  exact ⟨L.distance_triangle_max⟩

theorem metricSpace_left_isometry (a : G) :
    letI : MetricSpace G := L.metricSpace
    Isometry (fun x : G ↦ a * x) := by
  let : MetricSpace G := L.metricSpace
  apply Isometry.of_dist_eq
  intro x y
  change L.length ((a * x)⁻¹ * (a * y)) = L.length (x⁻¹ * y)
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

include L in
theorem nonarchimedeanGroup : NonarchimedeanGroup G where
  is_nonarchimedean s hs := by
    obtain ⟨r, hr, hsub⟩ := L.nhds_one_basis.mem_iff.1 hs
    let V : Subgroup G :=
      { carrier := {x | L.length x < r}
        one_mem' := by simpa only [mem_ofPred_eq, (L.eq_zero_iff 1).2 rfl] using hr
        mul_mem' := fun ha hb ↦ (L.mul_le_max _ _).trans_lt (max_lt_iff.2 ⟨ha, hb⟩)
        inv_mem' := fun ha ↦ by simpa only [mem_ofPred_eq, L.inv_eq] using ha }
    have hV : (V : Set G) ∈ 𝓝 (1 : G) := L.nhds_one_basis.mem_of_mem hr
    exact ⟨⟨V, V.isOpen_of_mem_nhds hV⟩, hsub⟩

end CompatibleUltralength

section

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For a separated first-countable non-Archimedean group, use the first open subgroup
in a decreasing identity basis that omits the element. -/
theorem exists_compatibleUltralength_of_nonarchimedeanGroup [FirstCountableTopology G]
    [T1Space G] [NonarchimedeanGroup G] : Nonempty (CompatibleUltralength G) := by
  classical
  have hbasis : (𝓝 (1 : G)).HasBasis (fun _ : OpenSubgroup G ↦ True) (fun V ↦ (V : Set G)) := by
    refine ⟨fun s ↦ ?_⟩
    constructor
    · intro hs
      obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean s hs
      exact ⟨V, trivial, hV⟩
    · rintro ⟨V, _, hV⟩
      exact mem_of_superset V.mem_nhds_one hV
  obtain ⟨U, _, hU⟩ := hbasis.exists_antitone_subbasis
  have hexists (x : G) (hx : x ≠ 1) : ∃ n, x ∉ U n := by
    have hnhds : ({x}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hx.symm)
    obtain ⟨n, hsub⟩ := hU.mem_iff.1 hnhds
    exact ⟨n, fun h ↦ hsub h (mem_singleton x)⟩
  let L : G → ℝ := fun x ↦ if hx : x = 1 then 0 else Real.exp (-(Nat.find (hexists x hx) : ℝ))
  have hzero : L 1 = 0 := by simp [L]
  have hexp (x : G) (hx : x ≠ 1) : L x = Real.exp (-(Nat.find (hexists x hx) : ℝ)) := by
    simp only [L, dif_neg hx]
  have hpos (x : G) (hx : x ≠ 1) : 0 < L x := by
    rw [hexp x hx]
    exact Real.exp_pos _
  have hnonneg (x : G) : 0 ≤ L x := by
    rcases eq_or_ne x 1 with rfl | hx
    · exact hzero.ge
    · exact (hpos x hx).le
  have hsep (x : G) : L x = 0 ↔ x = 1 := by
    constructor
    · intro h
      by_contra hx
      exact (hpos x hx).ne' h
    · rintro rfl
      exact hzero
  have hball (x : G) (n : ℕ) : L x < Real.exp (-(n : ℝ)) ↔ x ∈ U n := by
    rcases eq_or_ne x 1 with rfl | hx
    · rw [hzero]
      exact ⟨fun _ ↦ (U n).one_mem, fun _ ↦ Real.exp_pos _⟩
    rw [hexp x hx, Real.exp_lt_exp, neg_lt_neg_iff, Nat.cast_lt]
    constructor
    · intro hn
      by_contra hxn
      exact (not_lt_of_ge (Nat.find_min' (hexists x hx) hxn)) hn
    · intro hxn
      by_contra hn
      exact (Nat.find_spec (hexists x hx)) (hU.antitone (Nat.le_of_not_gt hn) hxn)
  have hinv (x : G) : L x⁻¹ = L x := by
    rcases eq_or_ne x 1 with rfl | hx
    · rw [inv_one]
    · have hi : x⁻¹ ≠ 1 := inv_ne_one.mpr hx
      have hinv_mem (n : ℕ) : x⁻¹ ∈ U n ↔ x ∈ U n := by
        change x⁻¹ ∈ (U n).toSubgroup ↔ x ∈ (U n).toSubgroup
        exact (U n).toSubgroup.inv_mem_iff
      have hfind : Nat.find (hexists x⁻¹ hi) = Nat.find (hexists x hx) := by
        exact le_antisymm
          (Nat.find_min' (hexists x⁻¹ hi) fun hh ↦ Nat.find_spec (hexists x hx) ((hinv_mem _).1 hh))
          (Nat.find_min' (hexists x hx) fun hh ↦ Nat.find_spec (hexists x⁻¹ hi) ((hinv_mem _).2 hh))
      rw [hexp x⁻¹ hi, hexp x hx, hfind]
  have hmul (x y : G) : L (x * y) ≤ max (L x) (L y) := by
    by_cases hxy : x * y = 1
    · rw [hxy, hzero]
      exact (hnonneg x).trans (le_max_left _ _)
    · by_contra h
      have hlt : max (L x) (L y) < L (x * y) := lt_of_not_ge h
      let n := Nat.find (hexists (x * y) hxy)
      have hn : L (x * y) = Real.exp (-(n : ℝ)) := hexp _ hxy
      rw [hn] at hlt
      have hxmem := (hball x n).1 ((le_max_left _ _).trans_lt hlt)
      have hymem := (hball y n).1 ((le_max_right _ _).trans_lt hlt)
      exact (not_lt_of_ge hn.ge) ((hball _ n).2 ((U n).mul_mem hxmem hymem))
  have hlengthBasis : (𝓝 (1 : G)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ {x | L x < r}) := by
    refine ⟨fun s ↦ ?_⟩
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := hU.mem_iff.1 hs
      exact ⟨Real.exp (-(n : ℝ)), Real.exp_pos _, fun x hx ↦ hn ((hball x n).1 hx)⟩
    · rintro ⟨r, hr, hrsub⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log r)
      have hnr : Real.exp (-(n : ℝ)) < r := by
        have hnlog : -(n : ℝ) < Real.log r := by
          simpa only [neg_neg] using (neg_lt_neg hn)
        simpa only [Real.exp_log hr] using (Real.exp_lt_exp.mpr hnlog)
      exact hU.mem_iff.2 ⟨n, fun x hx ↦ hrsub (((hball x n).2 hx).trans hnr)⟩
  exact ⟨⟨L, hnonneg, hsep, hinv, hmul, hlengthBasis⟩⟩

/-- The ultralength characterization holds already for first-countable T₁ topological groups. -/
theorem nonarchimedeanGroup_iff_nonempty_compatibleUltralength [IsTopologicalGroup G]
    [FirstCountableTopology G] [T1Space G] :
    NonarchimedeanGroup G ↔ Nonempty (CompatibleUltralength G) := by
  constructor
  · intro h
    let : NonarchimedeanGroup G := h
    exact exists_compatibleUltralength_of_nonarchimedeanGroup
  · rintro ⟨L⟩
    exact L.nonarchimedeanGroup

/-- The characterization of non-Archimedean Polish groups used in the manuscript. -/
theorem polish_nonarchimedeanGroup_iff_nonempty_compatibleUltralength [IsTopologicalGroup G]
    [PolishSpace G] : NonarchimedeanGroup G ↔ Nonempty (CompatibleUltralength G) :=
  nonarchimedeanGroup_iff_nonempty_compatibleUltralength

end

end Papers.ComplexityPolishSubgroups20261115
